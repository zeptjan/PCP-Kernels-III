import Encoding
/- Arpin–Linek witness as reproduced in arXiv:1605.09589v1, Figure 3.
   Pair opposite vertices by their index modulo three. -/
namespace Six
open Stretch Simulation ByPaths.Cert
abbrev P := Fin 3 × Bool
def colour (v : Bool) : Nat := if v then 2 else 1
inductive E : Graph P where
  | diameter (i : Fin 3) (v : Bool) : E (i,v) (i,!v) 0
  | rim (i : Fin 3) (v : Bool) : E (i,v) (i+1,!v) (colour v)
def block (i : Fin 3) (v : Bool) : List (P × P × Nat) :=
  [((i,v),(i,!v),0),((i,v),(i+1,!v),colour v)]
def both (i : Fin 3) := block i true ++ block i false

theorem template : Template E := by
  refine ⟨⟨[(0,true),(0,false),(1,true),(1,false),(2,true),(2,false)],by decide,?_⟩,
    ⟨both 0 ++ both 1 ++ both 2,by decide,?_⟩,?_,?_⟩
  · rintro ⟨i,v⟩; cases v <;> simp <;> omega
  · intro a b c e
    suffices ∃ i v, (a,b,c) ∈ block i v by
      obtain ⟨i,v,h⟩ := this
      have m : (a,b,c) ∈ both i := by
        cases v <;> simp [both,h]
      have f : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases f with rfl|rfl|rfl <;> simp [m]
    cases e with
    | diameter i v | rim i v => exact ⟨i,v,by simp [block]⟩
  · intro _ _ _ e
    cases e with
    | diameter i v | rim i v => cases v <;> simp [colour]
  · intro x y c d f g
    have det {u w : P} {j : Nat} (e : E u w j) :
        j = if u.1 = w.1 then 0 else colour u.2 := by
      cases e with
      | diameter => simp
      | rim i v => have ne : i ≠ i+1 := by omega
                   simp [ne]
    exact (det f).trans (det g).symm

structure Rules (R : Rule) : Prop where
  start : ∀ v, R 0 (colour v)
  stop : ∀ v, ¬ R (colour v) 0
  change : ∀ v, ¬ R (colour v) (colour (!v))

variable {R : Rule}
theorem afterRim (h : Rules R) {i : Fin 3} {v : Bool} {xs z q}
    (r : Run E R (some (colour v)) (i,!v) xs z q) : z = (i,!v) := by
  cases r with
  | nil => rfl
  | step e ok _ =>
    cases e with
    | diameter => exact (h.stop v ok).elim
    | rim => exact (h.change v ok).elim

theorem endpoints (h : Rules R) {i : Fin 3} {v : Bool} {z}
    (p : Reach E R (i,v) z) : z.1 = i ∨ z.1 = i+1 := by
  obtain ⟨_,_,r,n,d⟩ := p
  cases r with
  | nil => contradiction
  | step f _ t =>
    cases f with
    | rim => exact .inr (congrArg Prod.fst (afterRim h t))
    | diameter =>
      cases t with
      | nil => exact .inl rfl
      | step e _ u =>
        cases e with
        | rim => exact .inr (congrArg Prod.fst (afterRim h u))
        | diameter =>
          exfalso
          have m := (List.nodup_cons.mp d).1
          cases u <;> simp at m

theorem next (h : Rules R) (i : Fin 3) (v w : Bool) :
    Reach E R (i,v) (i+1,w) := by
  have ne : i ≠ i+1 := by omega
  by_cases eq : w = !v
  · subst w
    exact ⟨[(i,v)],_,.step (.rim i v) trivial .nil,by simp,by simp [ne]⟩
  have same : w = !(!v) := by cases v <;> cases w <;> simp_all
  rw [same]
  exact ⟨[(i,v),(i,!v)],_,.step (.diameter i v) trivial
    (.step (.rim i (!v)) (h.start _) .nil),by simp,by cases v <;> simp [ne]⟩

theorem obstruction (h : Rules R) {K} (k : Kernel E R K) : False := by
  apply noOrdinary (fun i => ∃ v, K (i,v))
  constructor
  · rintro i j ⟨v,a⟩ ⟨w,b⟩ e
    unfold triangle at e
    subst j
    exact k.independent _ _ a b (next h _ _ _)
  · intro i n
    obtain ⟨⟨j,w⟩,b,r⟩ := k.absorbs (i,false) (fun m => n ⟨_,m⟩)
    rcases endpoints h r with g|g
    · change j = i at g
      subst j
      exact (n ⟨_,b⟩).elim
    · exact ⟨j,⟨w,b⟩,g⟩

theorem fork {C : Type} {H : ByPaths.Rel C} (u : ByPaths.SmallTest H)
    (a b c : C) (ab : H a b) (ac : H a c) (ba : ¬ H b a) (ca : ¬ H c a)
    (bc : ¬ H b c) (cb : ¬ H c b) : False := by
  obtain ⟨_,k⟩ := tested u template (labels a b c)
  have r : Rules (pull H (labels a b c)) :=
    ⟨fun v => by cases v; exact ab; exact ac,
     fun v => by cases v; exact ba; exact ca,
     fun v => by cases v; exact bc; exact cb⟩
  exact obstruction r k
#print axioms fork
end Six
