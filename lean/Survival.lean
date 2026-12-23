import Richardson
namespace Deletion
open Dynamic Simulation
variable {X : Type} {D : X → X → Prop}
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
theorem toBits (b : M) (q t : Prop) [Decidable q] [Decidable t] :
    Can b q t ↔ (Response.outputs b.val (decide q)).testBit (decide t).toNat = true := by
  simpa using compareTable b (decide q) (decide t)

theorem intactIff (q t : Prop) : Can 127 q t ↔ (t ↔ ¬ q) := by
  classical
  rw [toBits]
  by_cases h : q <;> by_cases g : t <;>
    simp [h,g,show (127 : M).val = 127 by rfl,Response.intact.1,Response.intact.2] <;> decide

theorem pin (b : M) (h : b ≠ 127) : ∃ t : Prop, ∀ q : Prop, Can b q t := by
  classical
  have table : ∀ v : M, v ≠ 127 → ∃ r : Bool, ∀ x : Bool,
      (Response.outputs v.val x).testBit r.toNat = true := by decide
  obtain ⟨r,hr⟩ := table b h
  refine ⟨r = true,fun q => ?_⟩
  rw [toBits]
  simpa using hr (decide q)

def core (m : X → M) (D : X → X → Prop) (x y : X) :=
  m x = 127 ∧ m y = 127 ∧ D x y

theorem survives (m : X → M) (hd : Loopless D) (l : List X) (cover : ∀ x, x ∈ l)
    (no : NoOdd (core m D)) : ∃ K, DK (G m D) H3 K := by
  classical
  have supply (i : X) : ∃ t : Prop, m i ≠ 127 → ∀ q : Prop, Can (m i) q t := by
    by_cases h : m i = 127
    · exact ⟨False,fun n => (n h).elim⟩
    obtain ⟨t,g⟩ := pin (m i) h
    exact ⟨t,fun _ => g⟩
  let P := fun i => m i ≠ 127 ∧ Classical.choose (supply i)
  let A := fun i => m i = 127 ∧ ¬ ∃ j, D i j ∧ P j
  obtain ⟨T,sub,r⟩ := richardson (A := A) no l (fun i _ => cover i)
  apply (global m D hd).mpr
  refine ⟨fun i => P i ∨ T i,?_⟩
  intro i
  by_cases h : m i = 127
  · rw [h,intactIff]
    constructor
    · rintro (p|t) ⟨j,d,p'|t'⟩
      · exact p.1 h
      · exact p.1 h
      · exact (sub i t).2 ⟨j,d,p'⟩
      · exact (r i (sub i t)).mp t ⟨j,⟨h,(sub j t').1,d⟩,t'⟩
    · intro miss
      have a : A i := ⟨h,by rintro ⟨j,d,p⟩; exact miss ⟨j,d,.inl p⟩⟩
      exact .inr ((r i a).mpr (by rintro ⟨j,d,t⟩; exact miss ⟨j,d.2.2,.inr t⟩))
  · have nt : ¬ T i := fun t => h (sub i t).1
    change Can (m i) _ (P i ∨ T i)
    rw [show (P i ∨ T i) = Classical.choose (supply i) by simp [P,h,nt]]
    exact Classical.choose_spec (supply i) h _

theorem allDeletions (no : NoOdd D) (l : List X) (cover : ∀ x, x ∈ l)
    (m : X → M) (R : X → X → Prop) (sub : ∀ i j, R i j → D i j) :
    ∃ K, DK (G m R) H3 K :=
  survives m (fun i e => no i i .nil (sub i i e)) l cover
    (inheritOdd no (fun i j h => sub i j h.2.2))

#print axioms pin
#print axioms survives
#print axioms allDeletions
end Deletion
