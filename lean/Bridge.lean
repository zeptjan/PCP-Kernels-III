import Dynamic
import Local
namespace Deletion
open Dynamic Simulation Node
set_option maxHeartbeats 3000000
variable {X : Type}
abbrev M := Fin 128
def on (m : M) (n : Nat) := m.val.testBit n = true
def G (m : X → M) (D : X → X → Prop) : Host (Node X) Bool
  | a i, y, r => y = w i ∧ on (m i) 0 ∧ r = false
  | w i, y, r => (y = v i ∧ ((on (m i) 1 ∧ r = false) ∨ (on (m i) 2 ∧ r = true))) ∨
                   (y = s ∧ on (m i) 3 ∧ r = true)
  | v i, y, r => (y = a i ∧ on (m i) 4 ∧ r = false) ∨
                   (y = u i ∧ on (m i) 5 ∧ r = true)
  | u i, y, r => (y = w i ∧ on (m i) 6 ∧ r = true) ∨
                   (∃ j, y = v j ∧ D i j ∧ r = false)
  | s, _, _ => False

-- Incoming can be absent or a full bundle. Only positive-length hits count.
abbrev Prev := Option (Bool → Prop)
def disj (l ys : List (Node X)) := ∀ t ∈ ys, t ∉ l
def Hit (E : Host (Node X) Bool) (K : Node X → Prop) (l : List (Node X))
    (p : Prev) (x : Node X) :=
  ∃ z xs, K z ∧ DR E H3 p x xs z ∧ xs ≠ [] ∧ (xs ++ [z]).Nodup ∧ disj l (xs ++ [z])
def May (p : Prev) (B : Bool → Prop) := (∃ c, B c) ∧ Next H3 p B
variable {E : Host (Node X) Bool} {K : Node X → Prop} {l : List (Node X)}
   {p : Prev} {x : Node X}

theorem unroll : Hit E K l p x ↔ x ∉ l ∧
    ∃ y, May p (E x y) ∧ y ∉ x::l ∧ (K y ∨ Hit E K (x::l) (some (E x y)) y) := by
  constructor
  · rintro ⟨z,xs,k,r,n,h,f⟩
    cases r with
    | nil => contradiction
    | @step _ y c _ ys _ e ok t =>
      have ff : disj (x::l) (ys ++ [z]) := by
        intro b hb
        simp only [List.mem_cons,not_or]
        exact ⟨fun eq => (List.nodup_cons.mp h).1 (eq ▸ hb), f b (by simp [hb])⟩
      have hy : y ∈ ys ++ [z] := by cases t <;> simp
      refine ⟨f x (by simp),y,⟨⟨c,e⟩,ok⟩,ff y hy,?_⟩
      by_cases emp : ys = []
      · subst ys; cases t; exact .inl k
      exact .inr ⟨z,ys,k,t,emp,(List.nodup_cons.mp h).2,ff⟩
  · rintro ⟨hx,y,⟨⟨c,e⟩,ok⟩,hy,k|⟨z,ys,k,t,n,h,f⟩⟩
    · simp only [List.mem_cons,not_or] at hy
      exact ⟨y,[x],k,.step e ok .nil,by simp,by simp [Ne.symm hy.1],by simp [disj,hx,hy.2]⟩
    refine ⟨z,x::ys,k,.step e ok t,by simp,List.nodup_cons.mpr ⟨?_,h⟩,?_⟩
    · intro m; exact f x m (by simp)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hh
      · exact hx
      exact fun m => f b hh (by simp [m])

theorem start : Hit E K [] none x ↔ ∃ y, K y ∧ Path E H3 x y := by
  simp only [Hit,Path,disj,List.not_mem_nil]
  grind

variable (m : X → M) (D : X → X → Prop) (K : Node X → Prop)
def tailAt (l : List (Node X)) (x y : Node X) :=
  y ∉ x::l ∧ (K y ∨ Hit (G m D) K (x::l) (some (G m D x y)) y)

theorem ma (i : X) : Hit (G m D) K l p (a i) ↔ a i ∉ l ∧
    May p (G m D (a i) (w i)) ∧ tailAt m D K l (a i) (w i) := by
  rw [unroll]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,h,t⟩
    obtain ⟨r,e⟩ := h.1
    obtain rfl := e.1
    exact ⟨h,t⟩
  · exact fun h => ⟨_,h⟩

theorem mw (i : X) : Hit (G m D) K l p (w i) ↔ w i ∉ l ∧
    ((May p (G m D (w i) (v i)) ∧ tailAt m D K l (w i) (v i)) ∨
     (May p (G m D (w i) s) ∧ tailAt m D K l (w i) s)) := by
  rw [unroll]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,h,t⟩
    obtain ⟨r,e⟩ := h.1
    simp only [G] at e
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl ⟨h,t⟩
    · exact .inr ⟨h,t⟩
  · rintro (h|h) <;> exact ⟨_,h⟩

theorem mv (i : X) : Hit (G m D) K l p (v i) ↔ v i ∉ l ∧
    ((May p (G m D (v i) (a i)) ∧ tailAt m D K l (v i) (a i)) ∨
     (May p (G m D (v i) (u i)) ∧ tailAt m D K l (v i) (u i))) := by
  rw [unroll]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,h,t⟩
    obtain ⟨r,e⟩ := h.1
    simp only [G] at e
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl ⟨h,t⟩
    · exact .inr ⟨h,t⟩
  · rintro (h|h) <;> exact ⟨_,h⟩

theorem mu (i : X) : Hit (G m D) K l p (u i) ↔ u i ∉ l ∧
    ((May p (G m D (u i) (w i)) ∧ tailAt m D K l (u i) (w i)) ∨
     (∃ j, D i j ∧ May p (G m D (u i) (v j)) ∧ tailAt m D K l (u i) (v j))) := by
  rw [unroll]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨y,h,t⟩
    obtain ⟨r,e⟩ := h.1
    simp only [G] at e
    rcases e with ⟨rfl,_⟩|⟨j,rfl,d,_⟩
    · exact .inl ⟨h,t⟩
    · exact .inr ⟨j,d,h,t⟩
  · rintro (h|⟨j,_,h⟩) <;> exact ⟨_,h⟩

theorem ms : ¬ Hit (G m D) K l p s := by
  rw [unroll]
  rintro ⟨_,_,⟨⟨_,e⟩,_⟩,_⟩
  exact e

def emit (i : X) := K (v i) ∨ (on (m i) 4 ∧ (K (a i) ∨ (on (m i) 0 ∧ K (w i))))
def signal (i : X) := ∃ j, D i j ∧ emit m K j

theorem exitTerm (i j : X) (d : D i j)
    (L : List (Node X)) (va : a j ∉ L) (vw : w j ∉ L) (vv : v j ∉ L) :
    tailAt m D K L (u i) (v j) ↔ emit m K j := by
  unfold tailAt
  simp [vv]
  rw [mv]
  simp [tailAt,May,G,Next,Compat,H3,Bool.exists_bool,d,vv,va]
  rw [ma]
  simp [tailAt,May,G,Next,Compat,H3,Bool.exists_bool,vw,va]
  rw [mw]
  simp [tailAt,May,G,Next,Compat,H3,Bool.exists_bool,vw,emit]
  <;> grind

def safe (i : X) (L : List (Node X)) := ∀ j, i ≠ j → a j ∉ L ∧ w j ∉ L ∧ v j ∉ L
theorem outU (hd : Loopless D) (i : X) (L : List (Node X)) (ok : safe i L)
    (pp : p = none ∨ ∃ r, p = some r ∧ r true) :
    Hit (G m D) K L p (u i) ↔ u i ∉ L ∧
      ((May p (G m D (u i) (w i)) ∧ tailAt m D K L (u i) (w i)) ∨ signal m D K i) := by
  rw [mu]
  apply and_congr_right; intro _
  apply or_congr Iff.rfl
  unfold signal
  apply exists_congr
  intro j
  apply and_congr_right; intro d
  obtain ⟨ha,hw,hv⟩ := ok j (fun e => hd i (e ▸ d))
  rw [exitTerm m D K i j d L ha hw hv]
  have h : May p (G m D (u i) (v j)) := by
    have e : G m D (u i) (v j) false := .inr ⟨j,rfl,d,rfl⟩
    refine ⟨⟨_,e⟩,?_⟩
    rcases pp with rfl|⟨_,rfl,g⟩
    · trivial
    · exact ⟨true,false,g,e,by simp [H3]⟩
  simp [h]

-- The only other incoming position at u is the green step from v.
theorem outUG (hd : Loopless D) (i : X) (L : List (Node X)) (ok : safe i L) :
    Hit (G m D) K L (some (G m D (v i) (u i))) (u i) ↔ u i ∉ L ∧
      ((May (some (G m D (v i) (u i))) (G m D (u i) (w i)) ∧
        tailAt m D K L (u i) (w i)) ∨ (on (m i) 5 ∧ signal m D K i)) := by
  rw [mu]
  apply and_congr_right; intro _
  apply or_congr Iff.rfl
  unfold signal
  have rearr (P : Prop) (Q : X → Prop) : (P ∧ ∃ j, Q j) ↔ ∃ j, P ∧ Q j := by grind
  rw [rearr]
  apply exists_congr
  intro j
  by_cases d : D i j
  · obtain ⟨ha,hw,hv⟩ := ok j (fun e => hd i (e ▸ d))
    rw [exitTerm m D K i j d L ha hw hv]
    simp [May,Next,Compat,H3,G,d]
  · simp [d]

theorem hitA (hd : Loopless D) (i : X) :
    Hit (G m D) K [] none (a i) ↔ on (m i) 0 ∧ (K (w i) ∨ (on (m i) 1 ∧ (K (v i) ∨ (on (m i) 2 ∧ on (m i) 5 ∧ (K (u i) ∨ signal m D K i))))) := by
  rw [ma]
  simp [May,G,Next,tailAt]
  rw [mw]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt]
  rw [mv]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt]
  rw [outUG m D K hd _ _ (by intro j ne; simp [Ne.symm ne])]
  simp [tailAt]
  <;> grind

set_option linter.unusedSimpArgs false
theorem hitW (hd : Loopless D) (hz : K s) (i : X) :
    Hit (G m D) K [] none (w i) ↔ on (m i) 3 ∨ ((on (m i) 1 ∨ on (m i) 2) ∧ (K (v i) ∨ (on (m i) 4 ∧ K (a i)) ∨ (on (m i) 2 ∧ on (m i) 5 ∧ (K (u i) ∨ signal m D K i)))) := by
  rw [mw]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [mv]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [ma]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [outUG m D K hd _ _ (by intro j ne; simp [Ne.symm ne])]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  <;> grind

theorem hitV (hd : Loopless D) (hz : K s) (i : X) :
    Hit (G m D) K [] none (v i) ↔ (on (m i) 4 ∧ (K (a i) ∨ (on (m i) 0 ∧ K (w i)))) ∨ (on (m i) 5 ∧ (K (u i) ∨ signal m D K i ∨ (on (m i) 6 ∧ (K (w i) ∨ on (m i) 3)))) := by
  rw [mv]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [ma]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [mw]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [outUG m D K hd _ _ (by intro j ne; simp [Ne.symm ne])]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [mw]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  <;> grind

theorem hitU (hd : Loopless D) (hz : K s) (i : X) :
    Hit (G m D) K [] none (u i) ↔ signal m D K i ∨ (on (m i) 6 ∧ (K (w i) ∨ on (m i) 3 ∨ ((on (m i) 1 ∨ on (m i) 2) ∧ (K (v i) ∨ (on (m i) 4 ∧ K (a i)))))) := by
  rw [outU m D K hd i [] (by simp [safe]) (.inl rfl)]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [mw]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [mv]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  rw [ma]
  simp [May,G,Next,Compat,H3,Bool.exists_bool,tailAt,hz]
  <;> grind

abbrev Pick := Fin 16
abbrev bit (k : Pick) (n : Nat) := k.val.testBit n = true
def selectK (k : X → Pick) : Node X → Prop
  | a i => bit (k i) 0
  | w i => bit (k i) 1
  | v i => bit (k i) 2
  | u i => bit (k i) 3
  | s => True

def out (b : M) (k : Pick) := bit k 2 ∨ (on b 4 ∧ (bit k 0 ∨ (on b 0 ∧ bit k 1)))
def good (b : M) (q : Prop) (k : Pick) :=
  (bit k 0 ↔ ¬ (on b 0 ∧ (bit k 1 ∨ (on b 1 ∧ (bit k 2 ∨ (on b 2 ∧ on b 5 ∧ (bit k 3 ∨ q))))))) ∧
  (bit k 1 ↔ ¬ (on b 3 ∨ ((on b 1 ∨ on b 2) ∧ (bit k 2 ∨ (on b 4 ∧ bit k 0) ∨ (on b 2 ∧ on b 5 ∧ (bit k 3 ∨ q)))))) ∧
  (bit k 2 ↔ ¬ ((on b 4 ∧ (bit k 0 ∨ (on b 0 ∧ bit k 1))) ∨ (on b 5 ∧ (bit k 3 ∨ q ∨ (on b 6 ∧ (bit k 1 ∨ on b 3)))))) ∧
  (bit k 3 ↔ ¬ (q ∨ (on b 6 ∧ (bit k 1 ∨ on b 3 ∨ ((on b 1 ∨ on b 2) ∧ (bit k 2 ∨ (on b 4 ∧ bit k 0)))))))

theorem dk_iff (hd : Loopless D) (k : X → Pick) :
    DK (G m D) H3 (selectK k) ↔ ∀ i, good (m i) (∃ j, D i j ∧ out (m j) (k j)) (k i) := by
  have eq : DK (G m D) H3 (selectK k) ↔
      ∀ x, selectK k x ↔ ¬ Hit (G m D) (selectK k) [] none x := by
    constructor
    · intro h x
      rw [start]
      exact ⟨fun a ⟨y,b,r⟩ => h.independent x y a b r,
        fun t => Classical.byContradiction (fun n => t (h.absorbs x n))⟩
    · intro h
      constructor
      · exact fun x y a b r => (h x).mp a (start.mpr ⟨y,b,r⟩)
      · exact fun x a => start.mp (Classical.byContradiction (fun b => a ((h x).mpr b)))
  rw [eq]
  have z : selectK k s := trivial
  constructor
  · intro h i
    have h1 := h (a i)
    have h2 := h (w i)
    have h3 := h (v i)
    have h4 := h (u i)
    rw [hitA m D _ hd] at h1
    rw [hitW m D _ hd z] at h2
    rw [hitV m D _ hd z] at h3
    rw [hitU m D _ hd z] at h4
    exact ⟨h1,h2,h3,h4⟩
  · intro h x
    cases x with
    | s => exact ⟨fun _ => ms m D _,fun _ => z⟩
    | a i => rw [hitA m D _ hd]; exact (h i).1
    | w i => rw [hitW m D _ hd z]; exact (h i).2.1
    | v i => rw [hitV m D _ hd z]; exact (h i).2.2.1
    | u i => rw [hitU m D _ hd z]; exact (h i).2.2.2

theorem represent (h : DK (G m D) H3 K) : ∃ k, K = selectK k := by
  classical
  have z : K s := Classical.byContradiction (fun n => ms m D K (l := []) (p := none)
    (start.mpr (h.absorbs s n)))
  have bits : ∀ a b c d : Bool, ∃ k : Pick, k.val.testBit 0 = a ∧ k.val.testBit 1 = b ∧
      k.val.testBit 2 = c ∧ k.val.testBit 3 = d := by decide
  have ex (i : X) := bits (decide (K (a i))) (decide (K (w i)))
    (decide (K (v i))) (decide (K (u i)))
  let k i := Classical.choose (ex i)
  have spec (i : X) := Classical.choose_spec (ex i)
  refine ⟨k,?_⟩
  funext x
  apply propext
  cases x with
  | s => exact ⟨fun _ => trivial, fun _ => z⟩
  | a i => simp only [selectK,bit,k]; rw [(spec i).1]; simp
  | w i => simp only [selectK,bit,k]; rw [(spec i).2.1]; simp
  | v i => simp only [selectK,bit,k]; rw [(spec i).2.2.1]; simp
  | u i => simp only [selectK,bit,k]; rw [(spec i).2.2.2]; simp

def Can (b : M) (q t : Prop) := ∃ k : Pick, good b q k ∧ (out b k ↔ t)

-- The local formula is checked independently against all 256 search evaluations.
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
instance (b : M) (q t : Bool) : Decidable (Can b (q = true) (t = true)) := by
  unfold Can good bit on out
  unfold bit on
  infer_instance
theorem compareTable : ∀ b : M, ∀ q t : Bool, Can b (q = true) (t = true) ↔
    (Response.outputs b.val q).testBit t.toNat = true := by decide

theorem global (hd : Loopless D) : (∃ K, DK (G m D) H3 K) ↔
    ∃ t : X → Prop, ∀ i, Can (m i) (∃ j, D i j ∧ t j) (t i) := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨k,rfl⟩ := represent m D K h
    exact ⟨fun i => out (m i) (k i),fun i => ⟨k i,(dk_iff m D hd k).mp h i,Iff.rfl⟩⟩
  · rintro ⟨t,h⟩
    let k i := Classical.choose (h i)
    have sk (i) : good (m i) (∃ j, D i j ∧ t j) (k i) ∧ (out (m i) (k i) ↔ t i) :=
      Classical.choose_spec (h i)
    refine ⟨selectK k,(dk_iff m D hd k).mpr ?_⟩
    intro i
    have eq : (∃ j, D i j ∧ out (m j) (k j)) = (∃ j, D i j ∧ t j) := by
      apply propext; exact exists_congr fun j => and_congr Iff.rfl (sk j).2
    rw [eq]
    exact (sk i).1

#print axioms dk_iff
#print axioms compareTable
#print axioms global
end Deletion
