import Std

/- Structural audit for Lemma 14 and Theorem 15 of DMGT 44 (2024).
   H is the relation of permitted turns. The graph-theoretic property of
   universal path kernel existence is not assumed or encoded in this file. -/
namespace StructureAudit

variable {C : Type} {H : C → C → Prop}

/-- A missing block is allowed. If d = true permit the false-to-true turn. -/
def Turn (d i j : Bool) : Prop :=
  i = j ∨ (d = true ∧ i = false ∧ j = true)

def Blocks (H : C → C → Prop) : Prop :=
  ∃ (d : Bool) (f : C → Bool), ∀ x y, H x y ↔ Turn d (f x) (f y)

def Twin (H : C → C → Prop) (a b : C) := H a b ∧ H b a

structure Local (H : C → C → Prop) : Prop where
  loops : ∀ x, H x x
  step : ∀ x y z, H x y → H y z → H x z
  small : ∀ x y z, Twin H x y ∨ Twin H x z ∨ Twin H y z

theorem localOfBlocks (h : Blocks H) : Local H := by
  obtain ⟨d,f,e⟩ := h
  constructor
  · intro x; exact (e x x).mpr (.inl rfl)
  · intro x y z xy yz
    have a := (e x y).mp xy
    have b := (e y z).mp yz
    apply (e x z).mpr
    unfold Turn at *
    grind
  · intro x y z
    have t (i j : C) (eq : f i = f j) : Twin H i j :=
      ⟨(e i j).mpr (.inl eq),(e j i).mpr (.inl eq.symm)⟩
    have s : f x = f y ∨ f x = f z ∨ f y = f z := by
      cases f x <;> cases f y <;> cases f z <;> simp
    exact s.imp (t x y) (Or.imp (t x z) (t y z))

theorem blocksOfLocal (h : Local H) : Blocks H := by
  classical
  by_cases full : ∀ x y, H x y
  · exact ⟨false,fun _ => false, fun x y => ⟨fun _ => .inl rfl,fun _ => full x y⟩⟩
  obtain ⟨b,hb⟩ := Classical.not_forall.mp full
  obtain ⟨a,ba⟩ := Classical.not_forall.mp hb
  let f (x : C) : Bool := if Twin H x a then false else true
  let rep (i : Bool) := if i then b else a
  have same (x : C) : Twin H x (rep (f x)) := by
    by_cases hx : Twin H x a
    · simp [rep,f,hx]
    have xb : Twin H x b := by
      rcases h.small x a b with l|l|l
      · exact (hx l).elim
      · exact l
      · exact (ba l.2).elim
    simpa [rep,f,hx] using xb
  have table (i j : Bool) :
      H (rep i) (rep j) ↔ Turn (decide (H a b)) i j := by
    cases i <;> cases j <;> simp [rep,Turn,ba,h.loops]
  refine ⟨decide (H a b),f,?_⟩
  intro x y
  rw [← table]
  exact ⟨fun xy => h.step _ _ _ ((same x).2) (h.step _ _ _ xy (same y).1),
    fun xy => h.step _ _ _ (same x).1 (h.step _ _ _ xy (same y).2)⟩

theorem criterion (H : C → C → Prop) : Blocks H ↔ Local H :=
  ⟨localOfBlocks,blocksOfLocal⟩

/-- Repetitions allow this version to check loops even on one or two colours. -/
theorem tripleTest (H : C → C → Prop) :
    Blocks H ↔ ∀ t : Fin 3 → C, Blocks (fun i j => H (t i) (t j)) := by
  constructor
  · rintro ⟨d,f,e⟩ t; exact ⟨d,fun i => f (t i),fun i j => e _ _⟩
  · intro test
    have q (x y z : C) := localOfBlocks (test (fun i =>
      if i = 0 then x else if i = 1 then y else z))
    apply blocksOfLocal
    constructor
    · intro x; exact (q x x x).loops 0
    · intro x y z; exact (q x y z).step 0 1 2
    · intro x y z; exact (q x y z).small 0 1 2

/-- Literal partition condition imposes no loops. -/
def OffDiagonal (H : C → C → Prop) :=
  ∃ (d : Bool) (f : C → Bool), ∀ x y, x ≠ y → (H x y ↔ Turn d (f x) (f y))

theorem correction (H : C → C → Prop) :
    Blocks H ↔ (∀ x, H x x) ∧ OffDiagonal H := by
  constructor
  · rintro ⟨d,f,e⟩
    exact ⟨fun x => (e x x).mpr (.inl rfl),d,f,fun x y _ => e x y⟩
  · rintro ⟨loops,d,f,e⟩
    refine ⟨d,f,?_⟩
    intro x y
    by_cases eq : x = y
    · subst y; exact ⟨fun _ => .inl rfl,fun _ => loops x⟩
    exact e x y eq

theorem missingLoops :
    OffDiagonal (fun _ _ : Bool => False) ∧ ¬ Blocks (fun _ _ : Bool => False) := by
  constructor
  · exact ⟨false,id, by intro x y ne; simp [Turn,ne]⟩
  · intro h; exact (localOfBlocks h).loops false

#print axioms criterion
#print axioms tripleTest
#print axioms correction
#print axioms missingLoops
end StructureAudit
