import Bridge
import Classification
namespace Deletion
open Dynamic Simulation
variable {X : Type} {D R : X → X → Prop} {A : X → Prop}

-- Even walks, including the empty one. A return arc makes the length odd.
inductive Even (D : X → X → Prop) : X → X → Prop
  | nil : Even D x x
  | pair : D x y → D y z → Even D z w → Even D x w
def NoOdd (D : X → X → Prop) := ∀ x y, Even D x y → ¬ D y x

theorem evenTrans {x y z : X} (h : Even D x y) (g : Even D y z) : Even D x z := by
  induction h with
  | nil => exact g
  | pair e f _ ih => exact .pair e f (ih g)

theorem inheritOdd (no : NoOdd D) (sub : ∀ x y, R x y → D x y) : NoOdd R := by
  have up : ∀ {i j}, Even R i j → Even D i j := by
    intro i j h
    induction h with
    | nil => exact .nil
    | pair e f _ ih => exact .pair (sub _ _ e) (sub _ _ f) ih
  exact fun x y h e => no _ _ (up h) (sub _ _ e)

-- A nonempty independent set whose outgoing neighbours all return in one step.
theorem seed (l : List X) (cover : ∀ x, A x → x ∈ l) (ex : ∃ x, A x)
    (no : NoOdd D) :
    ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → A x) ∧
      (∀ x y, S x → S y → ¬ D x y) ∧
      ∀ x y, S x → A y → D x y → ∃ z, S z ∧ D y z := by
  by_cases sink : ∃ x, A x ∧ ∀ y, A y → ¬ D x y
  · obtain ⟨x,a,h⟩ := sink
    refine ⟨fun y => y = x, ⟨x,rfl⟩,?_,?_,?_⟩
    · rintro _ rfl; exact a
    · rintro _ _ rfl rfl; exact h _ a
    · rintro _ y rfl b e; exact (h _ b e).elim
  let F := fun x y => A x ∧ A y ∧ D x y
  have liftE {x y} (h : Even F x y) (a : A x) : Even D x y ∧ A y := by
    induction h with
    | nil => exact ⟨.nil,a⟩
    | pair e f _ ih =>
      obtain ⟨p,q⟩ := ih f.2.1
      exact ⟨.pair e.2.2 f.2.2 p,q⟩
  obtain ⟨K,ind,cov⟩ := representatives (Even F) (fun _ => .nil) (fun {_ _ _} => evenTrans) l
  obtain ⟨x,a⟩ := ex
  obtain ⟨r,kr,path⟩ := cov x (cover x a)
  have ar := (liftE path a).2
  have back {y} (h : Even F r y) : Even F y r := by
    obtain ⟨z,kz,g⟩ := cov y (cover y (liftE h ar).2)
    have eq := ind r z kr kz (evenTrans h g)
    exact eq.symm ▸ g
  refine ⟨Even F r,⟨r,.nil⟩,fun _ h => (liftE h ar).2,?_,?_⟩
  · intro i j u v
    exact no j i (liftE (evenTrans (back v) u) (liftE v ar).2).1
  · intro i j u b e
    have out : ∃ z, A z ∧ D j z := by
      apply Classical.byContradiction
      exact fun f => sink ⟨j,b,fun z c d => f ⟨z,c,d⟩⟩
    obtain ⟨z,c,d⟩ := out
    exact ⟨z,evenTrans u (.pair ⟨(liftE u ar).2,b,e⟩ ⟨b,c,d⟩ .nil),d⟩

-- Richardson's implication with the no-odd-closed-walk hypothesis.
theorem richardson (no : NoOdd D) (l : List X) (cover : ∀ x, A x → x ∈ l) :
    ∃ K : X → Prop, (∀ x, K x → A x) ∧
      ∀ x, A x → (K x ↔ ¬ ∃ y, D x y ∧ K y) := by
  classical
  suffices ∀ n, ∀ (l : List X) (A : X → Prop), l.length ≤ n → (∀ x, A x → x ∈ l) →
      ∃ K : X → Prop, (∀ x, K x → A x) ∧
        ∀ x, A x → (K x ↔ ¬ ∃ y, D x y ∧ K y) from this _ l A (Nat.le_refl _) cover
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l A len allA
    by_cases ex : ∃ x, A x
    · obtain ⟨S,⟨s,hs⟩,sub,ind,ret⟩ := seed l allA ex no
      let W := fun i => A i ∧ ¬ S i ∧ ¬ ∃ j, D i j ∧ S j
      have sl := allA s (sub s hs)
      have less : (l.erase s).length < n := by
        have pos := List.length_pos_of_mem sl
        rw [List.length_erase_of_mem sl]; omega
      have allW : ∀ x, W x → x ∈ l.erase s := by
        intro x w
        exact (List.mem_erase_of_ne (fun (e : x = s) => w.2.1 (e.symm ▸ hs))).mpr (allA x w.1)
      obtain ⟨T,st,good⟩ := ih _ less _ W (Nat.le_refl _) allW
      refine ⟨fun i => S i ∨ T i,fun i k => k.elim (sub i) (fun h => (st i h).1),?_⟩
      intro i a
      constructor
      · rintro (si|ti) ⟨j,e,sj|tj⟩
        · exact ind _ _ si sj e
        · obtain ⟨z,hz,f⟩ := ret _ _ si (st j tj).1 e
          exact (st j tj).2.2 ⟨z,f,hz⟩
        · exact (st i ti).2.2 ⟨j,e,sj⟩
        · exact (good i (st i ti)).mp ti ⟨j,e,tj⟩
      · intro miss
        by_cases h : S i
        · exact .inl h
        have w : W i := ⟨a,h,by rintro ⟨j,e,f⟩; exact miss ⟨j,e,.inl f⟩⟩
        exact .inr ((good i w).mpr (by rintro ⟨j,e,f⟩; exact miss ⟨j,e,.inr f⟩))
    · exact ⟨fun _ => False,fun _ h => h.elim,fun x a => (ex ⟨x,a⟩).elim⟩
#print axioms richardson
end Deletion
