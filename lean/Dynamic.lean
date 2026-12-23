import F1
/- Dynamic paths in a finite multidigraph. E x y is the entire set of
   available arc colours. Only the local pair of witnesses is bound.
   Neither witness is passed to the next turn. -/
namespace Dynamic
open Stretch Stretch.Applications Simulation
variable {C V : Type}
abbrev Host (V C : Type) := V → V → C → Prop
def Compat (H : C → C → Prop) (A B : C → Prop) :=
  ∃ a b, A a ∧ B b ∧ H a b
def Next (H : C → C → Prop) : Option (C → Prop) → (C → Prop) → Prop
 | none, _ => True
 | some A, B => Compat H A B

inductive DR (E : Host V C) (H : C → C → Prop) :
    Option (C → Prop) → V → List V → V → Prop
 | nil : DR E H p x [] x
 | step : E x y c → Next H p (E x y) → DR E H (some (E x y)) y xs z →
          DR E H p x (x::xs) z

def Path (E : Host V C) (H : C → C → Prop) (x y : V) :=
  ∃ xs, DR E H none x xs y ∧ xs ≠ [] ∧ (xs ++ [y]).Nodup

structure DK (E : Host V C) (H : C → C → Prop) (K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Path E H x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Path E H x y

def Universal (H : C → C → Prop) :=
  ∀ (V : Type) (E : Host V C) (l : List V), (∀ x, x ∈ l) →
    (∀ x y c, E x y c → x ≠ y) → ∃ K, DK E H K

def Unique (G : Graph V) := ∀ ⦃x y a b⦄, G x y a → G x y b → a = b
def Paint (G : Graph V) (A : Nat → C → Prop) : Host V C :=
  fun x y c => ∃ i, G x y i ∧ A i c

section PaintLaw
variable {G : Graph V} {A : Nat → C → Prop} {H : C → C → Prop} {R : Rule}
theorem paintEq (u : Unique G) {x y i} (e : G x y i) :
    Paint G A x y = A i := by
  funext c
  apply propext
  constructor
  · rintro ⟨j,f,h⟩
    exact u f e ▸ h
  · exact fun h => ⟨i,e,h⟩

theorem runIff (u : Unique G) (nonempty : ∀ i, ∃ c, A i c)
    (localRule : ∀ i j, Compat H (A i) (A j) ↔ R i j)
    (xs : List V) (x z : V) (p : Option Nat) :
    DR (Paint G A) H (p.map A) x xs z ↔ ∃ q, Run G R p x xs z q := by
  have eqv (o : Option Nat) (j : Nat) :
      Next H (o.map A) (A j) ↔ OK R o j := by
    cases o with
    | none => exact Iff.rfl
    | some i => exact localRule i j
  induction xs generalizing x p with
  | nil =>
    constructor
    · intro t; cases t; exact ⟨_,.nil⟩
    · rintro ⟨_,t⟩; cases t; exact .nil
  | cons v xs ih =>
    constructor
    · intro t
      cases t with
      | step e ok tail =>
        obtain ⟨i,f,_⟩ := e
        rw [paintEq u f] at ok tail
        obtain ⟨q,r⟩ := (ih _ (some i)).mp tail
        exact ⟨q,.step f ((eqv p i).mp ok) r⟩
    · rintro ⟨_,t⟩
      cases t with
      | @step _ y i _ _ _ _ f ok tail =>
        obtain ⟨c,hc⟩ := nonempty i
        refine .step (y := y) (c := c) ⟨i,f,hc⟩ ?_ ?_
        · rw [paintEq u f]; exact (eqv p i).mpr ok
        · rw [paintEq u f]; exact (ih y (some i)).mpr ⟨_,tail⟩

theorem pathIff (u : Unique G) (ne : ∀ i, ∃ c, A i c)
    (law : ∀ i j, Compat H (A i) (A j) ↔ R i j) (x y : V) :
    Path (Paint G A) H x y ↔ Reach G R x y := by
  constructor
  · rintro ⟨xs,r,n,d⟩
    obtain ⟨q,t⟩ := (runIff u ne law xs x y none).mp r
    exact ⟨xs,q,t,n,d⟩
  · rintro ⟨xs,q,t,n,d⟩
    exact ⟨xs,(runIff u ne law xs x y none).mpr ⟨q,t⟩,n,d⟩

theorem kernelIff (u : Unique G) (ne : ∀ i, ∃ c, A i c)
    (law : ∀ i j, Compat H (A i) (A j) ↔ R i j) (K : V → Prop) :
    DK (Paint G A) H K ↔ Kernel G R K := by
  have e := pathIff u ne law
  constructor
  · intro k
    refine ⟨fun x y a b p => k.independent x y a b ((e x y).mpr p),?_⟩
    intro x hx
    obtain ⟨y,h,p⟩ := k.absorbs x hx
    exact ⟨y,h,(e x y).mp p⟩
  · intro k
    refine ⟨fun x y a b p => k.independent x y a b ((e x y).mp p),?_⟩
    intro x hx
    obtain ⟨y,h,p⟩ := k.absorbs x hx
    exact ⟨y,h,(e x y).mpr p⟩
end PaintLaw

-- 0 means blue, 1 green, and 2 (or any other label) means both.
def palette (b g : C) (i : Nat) (a : C) :=
  (i ≠ 1 ∧ a = b) ∨ (i ≠ 0 ∧ a = g)
theorem hasColour (b g : C) (i : Nat) : ∃ c, palette b g i c := by
  by_cases h : i = 1
  · exact ⟨g,.inr ⟨by omega,rfl⟩⟩
  · exact ⟨b,.inl ⟨h,rfl⟩⟩

variable {H : C → C → Prop} {b g : C}
theorem directed (bb : H b b) (gg : H g g) (gb : H g b) (bg : ¬ H b g)
    (i j : Nat) : Compat H (palette b g i) (palette b g j) ↔ F1 i j := by
  constructor
  · rintro ⟨a,c,ha,hc,h⟩ ⟨rfl,rfl⟩
    simp [palette] at ha hc
    exact bg (ha ▸ hc ▸ h)
  · intro h
    unfold F1 at h
    by_cases a : i = 0
    · exact ⟨b,b,.inl ⟨by omega,rfl⟩,.inl ⟨by omega,rfl⟩,bb⟩
    by_cases d : j = 1
    · exact ⟨g,g,.inr ⟨a,rfl⟩,.inr ⟨by omega,rfl⟩,gg⟩
    exact ⟨g,b,.inr ⟨a,rfl⟩,.inl ⟨d,rfl⟩,gb⟩

theorem transfer (bb : H b b) (gg : H g g) (gb : H g b) (bg : ¬ H b g)
    {X : Type} {D : X → X → Prop} (hd : Loopless D) (K : X → Prop) :
    DK (Paint (Edge D) (palette b g)) H (lift K) ↔ Ordinary D K :=
  (kernelIff (G := Edge D) (fun {_ _ _ _} => uniqueColour)
    (hasColour b g) (directed bb gg gb bg) _).trans (liftIff f1turns hd K)

theorem noDirected (bb : H b b) (gg : H g g) (gb : H g b) (bg : ¬ H b g) :
    ¬ Universal H := by
  intro yes
  obtain ⟨K,h⟩ := yes _ (Paint (Edge triangle) (palette b g)) vertices completeList.2.2
    (by rintro x y c ⟨i,f,_⟩; exact (shape f).1)
  exact counterexample f1turns ⟨K,(kernelIff (G := Edge triangle)
    (fun {_ _ _ _} => uniqueColour) (hasColour b g) (directed bb gg gb bg) K).mp h⟩

def H3 (i j : Bool) := ¬ (i = false ∧ j = true)
theorem negativeH3 : ¬ Universal H3 :=
  noDirected (b := false) (g := true) (by simp [H3]) (by simp [H3])
    (by simp [H3]) (by simp [H3])
#print axioms transfer
#print axioms negativeH3
end Dynamic
