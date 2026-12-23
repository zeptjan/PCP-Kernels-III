import Structure
import F1

namespace ByPaths
open StructureAudit
abbrev Rel (V : Type) := V → V → Prop
abbrev Host (V C : Type) := V → V → C → Prop

variable {V C : Type}
def Allowed (H : Rel C) : Option C → C → Prop
  | none, _ => True
  | some a, b => H a b

/-- The list contains the sources of the successive arcs. The fixed colour
    chosen for each arc also becomes the previous colour at the next step. -/
inductive Run (E : Host V C) (H : Rel C) :
    Option C → V → List V → V → Prop
  | nil : Run E H p x [] x
  | step : E x y c → Allowed H p c → Run E H (some c) y xs z →
           Run E H p x (x :: xs) z

def Reach (E : Host V C) (H : Rel C) (x y : V) :=
  ∃ xs, Run E H none x xs y ∧ xs ≠ [] ∧ (xs ++ [y]).Nodup

structure Kernel (E : Host V C) (H : Rel C) (K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Reach E H x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Reach E H x y

def Legal (E : Host V C) := ∀ ⦃x y c⦄, E x y c → x ≠ y

def Universal (H : Rel C) :=
  ∀ (V : Type) (E : Host V C) (l : List V), (∀ x, x ∈ l) →
    Legal E → ∃ K, Kernel E H K

structure Small (E : Host V C) : Prop where
  legal : Legal E
  vertices : ∃ l : List V, l.length ≤ 13 ∧ ∀ x, x ∈ l
  single : ∀ ⦃x y c d⦄, E x y c → E x y d → c = d
  arcs : ∃ l : List (V × V × C), l.length ≤ 21 ∧ ∀ x y c, E x y c → (x,y,c) ∈ l
  colours : ∃ l : List C, l.length ≤ 3 ∧ ∀ x y c, E x y c → c ∈ l

def SmallTest (H : Rel C) :=
  ∀ (V : Type) (E : Host V C), Small E → ∃ K, Kernel E H K

theorem restrictTest {H : Rel C} (u : Universal H) : SmallTest H := by
  intro V E h
  obtain ⟨l,_,m⟩ := h.vertices
  exact u V E l m h.legal

theorem irreflexive {E : Host V C} {H : Rel C} {x : V} : ¬ Reach E H x x := by
  rintro ⟨xs,r,n,d⟩
  cases r with
  | nil => contradiction
  | step _ _ _ => apply (List.nodup_cons.mp d).1; simp
end ByPaths
