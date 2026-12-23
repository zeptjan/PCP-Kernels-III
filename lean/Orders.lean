import Model
namespace ByPaths
variable {V : Type}

structure Pre (P : Rel V) : Prop where
  refl : ∀ x, P x x
  trans : ∀ ⦃x y z⦄, P x y → P y z → P x z

def Join (P Q : Rel V) : Rel V := fun x y => P x y ∨ Q x y
def SeqR (P Q : Rel V) : Rel V := fun x y => ∃ z, P x z ∧ Q z y
def Covers (R : Rel V) (K : V → Prop) (x : V) := ∃ y, K y ∧ R x y
def Indep (R : Rel V) (K : V → Prop) := ∀ ⦃x y⦄, K x → K y → R x y → x = y

structure Solution (R : Rel V) (A K : V → Prop) : Prop where
  sub : ∀ ⦃x⦄, K x → A x
  ind : Indep R K
  cov : ∀ x, A x → Covers R K x

-- Counting occurrences works even if the finite covering list repeats entries.
noncomputable def sizeOfSet (l : List V) (A : V → Prop) : Nat := by
  classical
  exact (l.filter fun x => decide (A x)).length

theorem smaller {l : List V} (allv : ∀ x, x ∈ l) {A B : V → Prop}
    (sub : ∀ x, A x → B x) (t : V) (bt : B t) (at' : ¬ A t) :
    sizeOfSet l A < sizeOfSet l B := by
  classical
  unfold sizeOfSet
  obtain ⟨s,u,rfl⟩ := List.mem_iff_append.mp (allv t)
  have le (w : List V) : (w.filter fun x => decide (A x)).length ≤
      (w.filter fun x => decide (B x)).length := by
    induction w with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      by_cases a : A x
      · simp [a, sub x a, ih]
      · by_cases b : B x <;> simp [a,b] <;> omega
  have h := le s
  have g := le u
  simp only [List.filter_append,List.filter_cons,bt,at',decide_true,decide_false,
    Bool.false_eq_true,if_false,if_true,List.length_append,List.length_cons]
  omega

theorem minimalValue (f : V → Nat) (A : V → Prop) (ex : ∃ x, A x) :
    ∃ x, A x ∧ ∀ y, A y → f x ≤ f y := by
  suffices ∀ n, (∃ x, A x ∧ f x ≤ n) → ∃ x, A x ∧ ∀ y, A y → f x ≤ f y by
    obtain ⟨x,h⟩ := ex
    exact this (f x) ⟨x,h,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨x,h,k⟩
    exact ⟨x,h,fun _ _ => Nat.le_trans k (Nat.zero_le _)⟩
  | succ n ih =>
    rintro ⟨x,h,k⟩
    by_cases small : ∃ y, A y ∧ f y ≤ n
    · exact ih small
    refine ⟨x,h,fun y a => ?_⟩
    have : ¬ f y ≤ n := fun e => small ⟨y,a,e⟩
    omega

variable {P Q : Rel V} {l : List V}
theorem terminal (p : Pre P) (allv : ∀ x, x ∈ l)
    (A : V → Prop) (ex : ∃ x, A x) :
    ∃ x, A x ∧ ∀ y, A y → P x y → P y x := by
  let F (x : V) := fun y => A y ∧ P x y
  obtain ⟨x,a,m⟩ := minimalValue (fun x => sizeOfSet l (F x)) A ex
  refine ⟨x,a,?_⟩
  intro y b xy
  apply Classical.byContradiction
  intro no
  exact Nat.not_lt_of_le (m y b) (smaller (A := F y) (B := F x) allv
    (fun _ h => ⟨h.1,p.trans xy h.2⟩) x ⟨a,p.refl x⟩ (fun h => no h.2))

theorem unionSolution (p : Pre P) (q : Pre Q) (allv : ∀ x, x ∈ l) :
    ∃ S, Solution (Join P Q) (fun _ => True) S := by
  let R := Join P Q
  let Good (S : V → Prop) := Indep R S ∧ ∀ x y, S x → P x y → Covers R S y
  let miss (S : V → Prop) := fun x => ¬ Covers Q S x
  have emp : Good (fun _ => False) := by simp [Good,Indep]
  obtain ⟨S,⟨ind,inv⟩,best⟩ := minimalValue (fun S => sizeOfSet l (miss S))
    Good ⟨_,emp⟩
  refine ⟨S,fun _ _ => trivial,ind,?_⟩
  intro x _
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,nt,last⟩ := terminal p allv (fun y => ¬ Covers R S y) ⟨x,bad⟩
  let T := fun v => v = t ∨ (S v ∧ ¬ Q v t)
  have ht : T t := .inl rfl
  have keep {v : V} (c : Covers Q S v) : Covers Q T v := by
    obtain ⟨w,s,h⟩ := c
    by_cases u : Q w t
    · exact ⟨t,ht,q.trans h u⟩
    exact ⟨w,.inr ⟨s,u⟩,h⟩
  have goodT : Good T := by
    constructor
    · intro y z hy hz yz
      rcases hy with rfl|⟨s,n⟩ <;> rcases hz with rfl|⟨a,b⟩
      · rfl
      · exact (nt ⟨z,a,yz⟩).elim
      · exact (yz.elim (fun e => nt (inv y z s e)) n).elim
      · exact ind s a yz
    · intro y z hy yz
      by_cases f : Covers Q S z
      · obtain ⟨v,w,r⟩ := keep f
        exact ⟨v,w,.inr r⟩
      rcases hy with eq|⟨s,n⟩
      · subst y
        have un : ¬ Covers R S z := by
          rintro ⟨v,a,h|h⟩
          · exact nt ⟨v,a,.inl (p.trans yz h)⟩
          · exact f ⟨v,a,h⟩
        exact ⟨t,ht,.inl (last z un yz)⟩
      · obtain ⟨v,a,h|h⟩ := inv y z s yz
        · have eq := ind s a (.inl (p.trans yz h))
          subst v
          exact ⟨y,.inr ⟨s,n⟩,.inl h⟩
        · exact (f ⟨v,a,h⟩).elim
  have lost : miss S t := by
    rintro ⟨v,a,h⟩
    exact nt ⟨v,a,.inr h⟩
  exact Nat.not_lt_of_le (best T goodT) (smaller (A := miss T) (B := miss S)
    allv (fun _ h c => h (keep c)) t lost (fun h => h ⟨t,ht,q.refl t⟩))

theorem compositionSolution (p : Pre P) (q : Pre Q) (allv : ∀ x, x ∈ l) :
    ∃ S, Solution (SeqR P Q) (fun _ => True) S := by
  let R := SeqR P Q
  have pref {x y z : V} (h : P x y) (r : R y z) : R x z := by
    obtain ⟨w,f,g⟩ := r
    exact ⟨w,p.trans h f,g⟩
  have rev : Pre (fun x y => Q y x) := ⟨q.refl,fun _ _ _ h k => q.trans k h⟩
  suffices ∀ n : Nat, ∀ A : V → Prop, sizeOfSet l A ≤ n →
      (∀ x y, A x → P x y → A y) → ∃ S, Solution R A S from
    this _ _ (Nat.le_refl _) (fun _ _ _ _ => trivial)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A sz closed
    by_cases ex : ∃ x, A x
    · obtain ⟨b,ab,first⟩ := terminal rev allv A ex
      let W := fun x => A x ∧ ¬ R x b
      have wb : ¬ W b := fun h => h.2 ⟨b,p.refl b,q.refl b⟩
      have lt := smaller (A := W) allv (fun _ h => h.1) b ab wb
      obtain ⟨S,K⟩ := ih _ (Nat.lt_of_lt_of_le lt sz) W (Nat.le_refl _)
        (fun x y a xy => ⟨closed x y a.1 xy,fun r => a.2 (pref xy r)⟩)
      have sub : ∀ ⦃x⦄, S x → A x := fun _ h => (K.sub h).1
      by_cases e : ∃ z, A z ∧ Q z b ∧ ¬ Covers R S z
      · obtain ⟨z,az,zb,miss⟩ := e
        refine ⟨fun x => x = z ∨ S x,?_,?_,?_⟩
        · rintro x (rfl|a)
          · exact az
          · exact sub a
        · intro x y hx hy r
          rcases hx with rfl|a <;> rcases hy with rfl|d
          · rfl
          · exact (miss ⟨y,d,r⟩).elim
          · obtain ⟨w,f,g⟩ := r
            exact ((K.sub a).2 ⟨w,f,q.trans g zb⟩).elim
          · exact K.ind a d r
        · intro x a
          by_cases r : R x b
          · obtain ⟨w,f,g⟩ := r
            exact ⟨z,.inl rfl,w,f,q.trans g (first z az zb)⟩
          obtain ⟨y,h,u⟩ := K.cov x ⟨a,r⟩
          exact ⟨y,.inr h,u⟩
      · refine ⟨S,sub,K.ind,?_⟩
        intro x a
        by_cases r : R x b
        · obtain ⟨w,f,g⟩ := r
          have c : Covers R S w := Classical.byContradiction
            (fun no => e ⟨w,closed x w a f,g,no⟩)
          obtain ⟨y,h,u⟩ := c
          exact ⟨y,h,pref f u⟩
        exact K.cov x ⟨a,r⟩
    · exact ⟨fun _ => False,fun _ h => h.elim,fun _ _ h => h.elim,
        fun x hx => (ex ⟨x,hx⟩).elim⟩

#print axioms unionSolution
#print axioms compositionSolution
end ByPaths
