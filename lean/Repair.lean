import Core

/- A budget-preserving reduction, also for damaged lifts. Lists are upper
   bounds on sets. Only surviving arcs may be removed, and repetitions
   never help. Vertices removed from the core are left isolated. -/
namespace Repair
open Simulation Node Deletion Dynamic
variable {X : Type} {R : X → X → Prop}
abbrev Arc (X : Type) := Node X × Node X × Bool

def Robust (E : Host (Node X) Bool) : Prop :=
  ∀ F, Sub F E → ∃ K, DK F H3 K

def dropArcs (E : Host (Node X) Bool) (L : List (Arc X)) : Host (Node X) Bool :=
  fun x y c => E x y c ∧ (x,y,c) ∉ L

def cut (D : X → X → Prop) (S : List X) (i j : X) :=
  i ∉ S ∧ j ∉ S ∧ D i j

def tailIndex (e : Arc X) : Option X :=
  match e.1 with
  | .s => none
  | .a i | .w i | .v i | .u i => some i

def ArcBudget (E : Host (Node X) Bool) (k : Nat) : Prop :=
  ∃ L : List (Arc X), L.length ≤ k ∧ Robust (dropArcs E L)

def VertexBudget (D : X → X → Prop) (k : Nat) : Prop :=
  ∃ S : List X, S.length ≤ k ∧ NoOdd (cut D S)

-- Every deleted exit may be charged to its tail. Internal or sink arcs
-- are charged to the unique block containing their tail.
theorem charge (m : X → M) (hd : Loopless R) (l : List X) (cov : ∀ x, x ∈ l)
    (L : List (Arc X)) (ok : Robust (dropArcs (G m R) L)) :
    NoOdd (cut (core m R) (L.filterMap tailIndex)) := by
  classical
  let S := L.filterMap tailIndex
  let b := fun i => if i ∈ S then (0 : M) else m i
  have free : Loopless (cut R S) := fun x h => hd x h.2.2
  have sub : Sub (G b (cut R S)) (dropArcs (G m R) L) := by
    intro x y c e
    have avoid (i : X) (h : i ∉ S) (ht : tailIndex (x,y,c) = some i) :
        (x,y,c) ∉ L :=
      fun g => h (List.mem_filterMap.mpr ⟨_,g,ht⟩)
    cases x with
    | s => exact False.elim e
    | a i | w i | v i | u i =>
      have hi : i ∉ S := by
        intro h
        simp [G,b,h,on,cut] at e
      refine ⟨?_,avoid i hi rfl⟩
      simp only [G,b,if_neg hi,cut] at e ⊢
      grind
  have small : Robust (G b (cut R S)) :=
    fun F h => ok F (fun x y c g => sub x y c (h x y c g))
  apply inheritOdd ((damagedCriterion b free l cov).mp small)
  intro i j h
  obtain ⟨hi,hj,mi,mj,d⟩ := h
  exact ⟨by simpa [b,show i ∉ S from hi] using mi,
         by simpa [b,show j ∉ S from hj] using mj,hi,hj,d⟩

-- Conversely, deleting a single blue ab arc disables an intact block.
def ab (i : X) : Arc X := (a i,w i,false)

theorem disable (m : X → M) (hd : Loopless R) (l : List X) (cov : ∀ x, x ∈ l)
    (S : List X) (ok : NoOdd (cut (core m R) S)) :
    Robust (dropArcs (G m R) (S.map ab)) := by
  have sub : Sub (dropArcs (G m R) (S.map ab)) (G m R) := fun _ _ _ e => e.1
  obtain ⟨b,D,p,eq⟩ := unpack (R := R) (E := dropArcs (G m R) (S.map ab))
    (fun x y c e => below m (D := R) (R := R) (fun _ _ h => h) x y c (sub x y c e))
  rw [eq] at sub ⊢
  have free : Loopless D := fun i h => hd i (p i i h)
  have outside (i : X) (g : b i = 127) : i ∉ S := by
    intro h
    have e : G b D (a i) (w i) false := by simp [G,g,on] <;> decide
    rw [← eq] at e
    exact e.2 (List.mem_map.mpr ⟨i,h,rfl⟩)
  apply (damagedCriterion b free l cov).mpr
  exact inheritOdd ok (fun i j h => ⟨outside i h.1,outside j h.2.1,
    intactMono sub i h.1,intactMono sub j h.2.1,p i j h.2.2⟩)

theorem budgetIff (m : X → M) (hd : Loopless R) (l : List X) (cov : ∀ x, x ∈ l)
    (k : Nat) : ArcBudget (G m R) k ↔ VertexBudget (core m R) k := by
  constructor
  · rintro ⟨L,h,g⟩
    exact ⟨L.filterMap tailIndex, Nat.le_trans (List.length_filterMap_le _ _) h, charge m hd l cov L g⟩
  · rintro ⟨S,h,g⟩
    exact ⟨S.map ab, by simpa using h, disable m hd l cov S g⟩

#print axioms budgetIff
end Repair
