import Positive
import Gap
import Subdivision
import Six
/- Ordinary paths. The corrected classification includes reflexivity
   and allows a single block. No classification by walks is used. -/
namespace ByPaths
open StructureAudit
variable {C : Type} {H : Rel C}

theorem pairFromEdge (u : SmallTest H) (a b c : C) (ab : H a b) :
    Twin H a b ∨ Twin H a c ∨ Twin H b c := by
  apply Classical.byContradiction
  intro bad
  have ba : ¬ H b a := fun h => bad (.inl ⟨ab,h⟩)
  have ac := Subdiv.strictBottom u a b c ab ba
  have ca : ¬ H c a := fun h => bad (.inr (.inl ⟨ac,h⟩))
  have bc : ¬ H b c := by
    intro e
    have cb : ¬ H c b := fun f => bad (.inr (.inr ⟨e,f⟩))
    exact ba (Subdiv.strictBottom u b c a e cb)
  have cb : ¬ H c b := fun e => ca (Subdiv.strictBottom u c b a e bc)
  exact Six.fork u a b c ab ac ba ca bc cb

theorem smallLocal (u : SmallTest H) : Local H := by
  refine ⟨Cert.loops u, NoReturn.transitive u, ?_⟩
  intro a b c
  rcases Cert.cycleTurn u a b c with ab|bc|ca
  · exact pairFromEdge u a b c ab
  · have := pairFromEdge u b c a bc
    unfold Twin at *
    grind
  · have := pairFromEdge u c a b ca
    unfold Twin at *
    grind

theorem classification (H : Rel C) : Universal H ↔ Blocks H :=
  ⟨fun u => blocksOfLocal (smallLocal (restrictTest u)), sufficient⟩

theorem preorderCriterion (H : Rel C) : Universal H ↔ Local H :=
  (classification H).trans (criterion H)

theorem repairedStatement (H : Rel C) :
    Universal H ↔ (∀ x, H x x) ∧ OffDiagonal H :=
  (classification H).trans (correction H)

theorem literalFailure :
    OffDiagonal (fun _ _ : Bool => False) ∧ ¬ Universal (fun _ _ : Bool => False) :=
  ⟨missingLoops.1,fun u => missingLoops.2 ((classification _).mp u)⟩

theorem finiteTest (H : Rel C) : Universal H ↔ SmallTest H :=
  ⟨restrictTest,fun u => sufficient (blocksOfLocal (smallLocal u))⟩

theorem boundedWitness (bad : ¬ Universal H) :
    ∃ (V : Type) (E : Host V C), Small E ∧ ¬ ∃ K, Kernel E H K := by
  apply Classical.byContradiction
  intro n
  apply bad
  apply (finiteTest H).mpr
  intro V E h
  exact Classical.byContradiction (fun no => n ⟨V,E,h,no⟩)

theorem threePositions (H : Rel C) :
    Universal H ↔ ∀ t : Fin 3 → C, Universal (fun i j => H (t i) (t j)) := by
  rw [classification, tripleTest]
  exact forall_congr' fun _ => (classification _).symm

#print axioms classification
#print axioms literalFailure
#print axioms boundedWitness
#print axioms threePositions
end ByPaths
