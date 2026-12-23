import Theorem15
namespace ByPaths
open StructureAudit

/-- Check the pattern itself. Vertices are colours. No host enumeration. -/
def recognize {C : Type} (l : List C) (h : C → C → Bool) : Bool :=
  let twin := fun a b => h a b && h b a
  l.all fun x => h x x && l.all fun y => l.all fun z =>
    (!(h x y && h y z) || h x z) &&
    (twin x y || (twin x z || twin y z))

theorem recognize_iff {C : Type} (l : List C) (allc : ∀ c, c ∈ l)
    (h : C → C → Bool) :
    recognize l h = true ↔ Universal (fun a b => h a b = true) := by
  rw [preorderCriterion]
  simp only [recognize,List.all_eq_true,allc,true_implies,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_iff]
  constructor
  · intro t
    constructor
    · exact fun x => (t x).1
    · intro x y z a b
      have k := ((t x).2 y z).1
      simp [a,b] at k
      exact k
    · exact fun x y z => ((t x).2 y z).2
  · intro t x
    refine ⟨t.loops x,?_⟩
    intro y z
    refine ⟨?_,t.small x y z⟩
    cases a : h x y <;> cases b : h y z <;> simp
    exact t.step x y z a b

#print axioms recognize_iff
end ByPaths
