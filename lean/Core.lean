import Criterion
namespace Deletion
open Dynamic Simulation Node
variable {X : Type} {R D : X → X → Prop} {m b : X → M}

theorem below (b : X → M) (sub : ∀ i j, D i j → R i j) : Sub (G b D) (full R) := by
  intro x y c e
  cases x with
  | s => exact e
  | a i | w i | v i | u i =>
    simp only [full,G] at *
    have h : ∀ j : Fin 7, on 127 j.val := by unfold on; decide
    have h0 : on 127 0 := h 0
    have h1 : on 127 1 := h 1
    have h2 : on 127 2 := h 2
    have h3 : on 127 3 := h 3
    have h4 : on 127 4 := h 4
    have h5 : on 127 5 := h 5
    have h6 : on 127 6 := h 6
    grind

theorem intactMono (sub : Sub (G b D) (G m R)) (i : X) (eq : b i = 127) :
    m i = 127 := by
  have mask : ∀ r : M, on r 0 → on r 1 → on r 2 → on r 3 → on r 4 →
      on r 5 → on r 6 → r = 127 := by unfold on; decide
  apply mask
  · have e := sub (a i) (w i) false (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (w i) (v i) false (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (w i) (v i) true (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (w i) (s) true (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (v i) (a i) false (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (v i) (u i) true (by simp [G,eq,on] <;> decide)
    simpa [G] using e
  · have e := sub (u i) (w i) true (by simp [G,eq,on] <;> decide)
    simpa [G] using e

theorem damagedCriterion (m : X → M) (hd : Loopless R) (l : List X) (cov : ∀ x, x ∈ l) :
    (∀ E, Sub E (G m R) → ∃ K, DK E H3 K) ↔ NoOdd (core m R) := by
  classical
  have free : Loopless (core m R) := fun i h => hd i h.2.2
  constructor
  · intro good
    apply (exactCriterion free l cov).mp
    intro E sub
    obtain ⟨b,D,p,rfl⟩ := unpack sub
    have none : Loopless D := fun i h => free i (p i i h)
    let r := fun i => if m i = 127 then b i else 0
    have sub' : Sub (G r D) (G m R) := by
      intro x y c e
      cases x with
      | s => exact e
      | a i | w i | v i | u i =>
        by_cases h : m i = 127
        · have g := below b (R := R) (D := D) (fun k j d => (p k j d).2.2)
          simp only [G,r,h,if_true] at e
          simp only [G,h]
          first | exact g (a i) y c e | exact g (w i) y c e | exact g (v i) y c e | exact g (u i) y c e
        · simp [G,r,h,on] at e
          <;> grind [core]
    obtain ⟨t,g⟩ := (global r D none).mp (good _ sub')
    have opt (i : X) : ∃ v : Prop, Can (b i) False v := by
      by_cases hi : b i = 127
      · exact ⟨True, by rw [hi,intactIff]; simp⟩
      obtain ⟨v,hv⟩ := pin _ hi
      exact ⟨v,hv _⟩
    let z := fun i => if m i = 127 then t i else Classical.choose (opt i)
    apply (global b D none).mpr
    refine ⟨z,?_⟩
    intro i
    have eq : (∃ j, D i j ∧ z j) = (∃ j, D i j ∧ t j) := by
      apply propext; apply exists_congr; intro j; apply and_congr_right
      intro d; simp [z,(p i j d).2.1]
    rw [eq]
    by_cases h : m i = 127
    · simpa [r,z,h] using g i
    · have no : ¬ ∃ j, D i j ∧ t j := by
        rintro ⟨j,d,_⟩; exact h (p i j d).1
      simp only [z,h,if_false,no]
      exact Classical.choose_spec (opt i)
  · intro no E sub
    have top := below m (D := R) (R := R) (fun _ _ h => h)
    obtain ⟨b,D,p,rfl⟩ := unpack (E := E) (R := R) (fun x y c e => top x y c (sub x y c e))
    apply survives b (fun i h => hd _ (p i i h)) l cov
    exact inheritOdd no (fun i j e =>
      ⟨intactMono sub i e.1,intactMono sub j e.2.1,p i j e.2.2⟩)
theorem expansion (D : X → X → Prop) :
    full D = Paint (Edge D) (palette false true) := by
  funext x y c
  apply propext
  constructor
  · intro e
    cases x with
    | s => exact False.elim e
    | a i =>
      rcases e with ⟨rfl,_,rfl⟩
      exact ⟨_,.aw i,by simp [palette]⟩
    | w i =>
      rcases e with ⟨rfl,h⟩|⟨rfl,_,rfl⟩
      · exact ⟨_,.wv i,by cases c <;> simp [palette]⟩
      · exact ⟨_,.ws i,by simp [palette]⟩
    | v i =>
      rcases e with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
      · exact ⟨_,.va i,by simp [palette]⟩
      · exact ⟨_,.vu i,by simp [palette]⟩
    | u i =>
      rcases e with ⟨rfl,_,rfl⟩|⟨j,rfl,d,rfl⟩
      · exact ⟨_,.uw i,by simp [palette]⟩
      · exact ⟨_,.cross d,by simp [palette]⟩
  · rintro ⟨i,e,h⟩
    cases e <;> cases c <;> simp [palette,full,G,on] at * <;> first | assumption | decide
#print axioms expansion
#print axioms damagedCriterion
end Deletion
