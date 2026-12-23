import Cycles
namespace Deletion
open Simulation Node Dynamic
variable {X : Type}
abbrev full (D : X → X → Prop) := G (fun _ => 127) D
def Sub (E F : Host (Node X) Bool) := ∀ x y c, E x y c → F x y c

theorem pack (b0 b1 b2 b3 b4 b5 b6 : Prop) : ∃ r : M,
    (on r 0 ↔ b0) ∧ (on r 1 ↔ b1) ∧ (on r 2 ↔ b2) ∧ (on r 3 ↔ b3) ∧
    (on r 4 ↔ b4) ∧ (on r 5 ↔ b5) ∧ (on r 6 ↔ b6) := by
  classical
  let n (b : Prop) := if b then 1 else 0
  have h (b : Prop) : (n b = 1 ↔ b) ∧ n b ≤ 1 := by unfold n; split <;> simp_all
  have h0 := h b0
  have h1 := h b1
  have h2 := h b2
  have h3 := h b3
  have h4 := h b4
  have h5 := h b5
  have h6 := h b6
  let v := n b0 + 2*n b1 + 4*n b2 + 8*n b3 + 16*n b4 + 32*n b5 + 64*n b6
  refine ⟨⟨v,by unfold v; omega⟩,?_⟩
  simp only [on,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq, v]
  repeat' apply And.intro
  all_goals first | apply Iff.trans _ h0.1; omega | apply Iff.trans _ h1.1; omega | apply Iff.trans _ h2.1; omega | apply Iff.trans _ h3.1; omega | apply Iff.trans _ h4.1; omega | apply Iff.trans _ h5.1; omega | apply Iff.trans _ h6.1; omega

theorem unpack {R : X → X → Prop} {E : Host (Node X) Bool} (sub : Sub E (full R)) :
    ∃ (m : X → M) (D : X → X → Prop), (∀ i j, D i j → R i j) ∧ E = G m D := by
  have ex (i : X) := pack (E (a i) (w i) false) (E (w i) (v i) false)
    (E (w i) (v i) true) (E (w i) s true) (E (v i) (a i) false)
    (E (v i) (u i) true) (E (u i) (w i) true)
  let m i := Classical.choose (ex i)
  let D := fun i j => E (u i) (v j) false
  refine ⟨m,D,?_,?_⟩
  · intro i j e
    have g := sub _ _ _ e
    simpa [full,G] using g
  funext x y b
  apply propext
  have ok := sub x y b
  cases x with
  | s => exact ⟨ok,fun h => False.elim h⟩
  | a i | w i | v i | u i =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := Classical.choose_spec (ex i)
    simp only [full,G] at ok
    simp only [G,m,h0,h1,h2,h3,h4,h5,h6,D]
    grind (splits := 30)

theorem hereditary {R : X → X → Prop} (no : NoOdd R) (l : List X) (cov : ∀ x, x ∈ l)
    {E : Host (Node X) Bool} (sub : Sub E (full R)) : ∃ K, DK E H3 K := by
  obtain ⟨m,D,p,rfl⟩ := unpack sub
  exact allDeletions no l cov m D p

theorem critical {n : Nat} (hn : 3 ≤ n) (odd : n % 2 = 1)
    (E : Host (Node (Fin n)) Bool) (sub : Sub E (full (@ring n))) :
    (∃ K, DK E H3 K) ↔ E ≠ full (@ring n) := by
  constructor
  · rintro h rfl
    exact oddRing hn odd h
  · intro h
    obtain ⟨m,D,p,rfl⟩ := unpack sub
    apply properRing hn m D p
    apply Classical.byContradiction
    intro bad
    have same (i) : m i = 127 ∧ D i (nxt i) := by
      apply Classical.byContradiction
      intro no
      exact bad ⟨i,by grind⟩
    have eq : D = ring := by
      funext i j
      apply propext
      exact ⟨p _ _,fun e => (show j = nxt i from e).symm ▸ (same i).2⟩
    exact h (by rw [eq,show m = fun _ => 127 from funext fun i => (same i).1])
#print axioms unpack
#print axioms hereditary
#print axioms critical
end Deletion
