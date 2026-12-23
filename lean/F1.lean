import Std
namespace Stretch
abbrev Graph (V : Type) := V → V → Nat → Prop
abbrev Rule := Nat → Nat → Prop
def PC : Rule := (· ≠ ·)
def AnyTurn : Rule := fun _ _ => True
def OK (R : Rule) : Option Nat → Nat → Prop
  | none, _ => True
  | some a, b => R a b

variable {V : Type} {G : Graph V} {R : Rule} {m : Nat}

-- The list records the source of each step, omitting the final vertex.
inductive Run (G : Graph V) (R : Rule) :
    Option Nat → V → List V → V → Option Nat → Prop
  | nil : Run G R p x [] x p
  | step : G x y c → OK R p c → Run G R (some c) y xs z q →
      Run G R p x (x::xs) z q

def Reach (G : Graph V) (R : Rule) (x y : V) :=
  ∃ xs q, Run G R none x xs y q ∧ xs ≠ [] ∧ (xs ++ [y]).Nodup

structure Kernel (G : Graph V) (R : Rule) (K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Reach G R x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Reach G R x y

end Stretch
namespace Stretch.Applications
/-- Blue = 0, green = 1, red = 2. -/
def F1 : Rule := fun a b => ¬ (a = 0 ∧ b = 1)
end Stretch.Applications

-- The common definitions above are from zeptjan/PCP-Kernels, Lean/Stretch.lean
-- and Lean/Applications.lean (MIT). Below is a standalone simulation proof.
namespace Simulation
open Stretch Stretch.Applications

structure Turns (R : Rule) : Prop where
  br : R 0 2
  rg : R 2 1
  gb : R 1 0
  bb : R 0 0
  gg : R 1 1
  bg : ¬ R 0 1

theorem f1turns : Turns F1 := by constructor <;> simp [F1]

inductive Node (X : Type) where
  | a (i : X) | w (i : X) | v (i : X) | u (i : X) | s
  deriving Repr, DecidableEq
open Node
variable {X : Type} {D : X → X → Prop} {R : Rule}

inductive Edge (D : X → X → Prop) : Graph (Node X) where
  | aw (i : X) : Edge D (a i) (w i) 0
  | wv (i : X) : Edge D (w i) (v i) 2
  | ws (i : X) : Edge D (w i) s 1
  | va (i : X) : Edge D (v i) (a i) 0
  | vu (i : X) : Edge D (v i) (u i) 1
  | uw (i : X) : Edge D (u i) (w i) 1
  | cross {i j : X} : D i j → Edge D (u i) (v j) 0

def Loopless (D : X → X → Prop) := ∀ i, ¬ D i i

theorem shape {x y : Node X} {c : Nat} (e : Edge D x y c) :
    x ≠ y ∧ c < 3 := by cases e <;> simp

theorem uniqueColour {x y : Node X} {c d : Nat}
    (e : Edge D x y c) (f : Edge D x y d) : c = d := by
  cases e <;> cases f <;> rfl

theorem oriented (hd : Loopless D) {x y : Node X} {c d : Nat}
    (e : Edge D x y c) : ¬ Edge D y x d := by
  intro f
  cases e <;> cases f <;> exact hd _ (by assumption)

theorem startMem {x y : Node X} {p q xs} (r : Run (Edge D) R p x xs y q) :
    x ∈ xs ++ [y] := by cases r <;> simp

theorem sink {y : Node X} : ¬ Reach (Edge D) R s y := by
  rintro ⟨xs,q,r,n,_⟩
  cases r with
  | nil => contradiction
  | step e _ _ => cases e

theorem wSink (i : X) : Reach (Edge D) R (w i) s :=
  ⟨[w i], some 1, .step (.ws i) trivial .nil, by simp, by simp⟩

theorem uSink (t : Turns R) (i : X) : Reach (Edge D) R (u i) s :=
  ⟨[u i,w i], some 1, .step (.uw i) trivial (.step (.ws i) t.gg .nil),
   by simp, by simp⟩

theorem vSink (t : Turns R) (i : X) : Reach (Edge D) R (v i) s :=
  ⟨[v i,u i,w i], some 1,
    .step (.vu i) trivial (.step (.uw i) t.gg (.step (.ws i) t.gg .nil)),
    by simp, by simp⟩

theorem across (t : Turns R) (hd : Loopless D) {i j : X} (d : D i j) :
    Reach (Edge D) R (a i) (a j) := by
  have ne : i ≠ j := by intro eq; subst j; exact hd i d
  exact ⟨[a i,w i,v i,u i,v j], some 0,
    .step (.aw i) trivial (.step (.wv i) t.br (.step (.vu i) t.rg
    (.step (.cross d) t.gb (.step (.va j) t.bb .nil)))), by simp, by simp [ne]⟩

-- Every nonempty simple admissible path starting at a port stops at one
-- of six positions. In particular the sink is unreachable from a port.
theorem endpoints (t : Turns R) {i : X} {y : Node X}
    (p : Reach (Edge D) R (a i) y) :
    y = w i ∨ y = v i ∨ y = u i ∨
      ∃ j, D i j ∧ (y = v j ∨ y = a j ∨ y = w j) := by
  obtain ⟨xs,q,r,n,h⟩ := p
  cases r with
  | nil => contradiction
  | step e _ r =>
    cases e
    cases r with
    | nil => exact .inl rfl
    | step e ok r =>
      cases e with
      | ws => exact (t.bg ok).elim
      | wv =>
        cases r with
        | nil => exact .inr (.inl rfl)
        | step e _ r =>
          cases e with
          | va =>
            exfalso
            apply (List.nodup_cons.mp h).1
            simp [startMem r]
          | vu =>
            cases r with
            | nil => exact .inr (.inr (.inl rfl))
            | step e _ r =>
              cases e with
              | uw =>
                exfalso
                apply (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
                simp [startMem r]
              | @cross _ j d =>
                right; right; right
                refine ⟨j,d,?_⟩
                cases r with
                | nil => exact .inl rfl
                | step e ok r =>
                  cases e with
                  | vu => exact (t.bg ok).elim
                  | va =>
                    cases r with
                    | nil => exact .inr (.inl rfl)
                    | step e _ r =>
                      cases e
                      cases r with
                      | nil => exact .inr (.inr rfl)
                      | step e ok r =>
                        cases e with
                        | ws => exact (t.bg ok).elim
                        | wv =>
                          exfalso
                          have h1 := (List.nodup_cons.mp h).2
                          have h2 := (List.nodup_cons.mp h1).2
                          have h3 := (List.nodup_cons.mp h2).2
                          have h4 := (List.nodup_cons.mp h3).2
                          apply (List.nodup_cons.mp h4).1
                          simp [startMem r]

theorem portSink (t : Turns R) (i : X) : ¬ Reach (Edge D) R (a i) s := by
  intro p
  have e := endpoints t p
  simp at e

theorem portIff (t : Turns R) (hd : Loopless D) (i j : X) :
    Reach (Edge D) R (a i) (a j) ↔ D i j := by
  refine ⟨fun p => ?_, across t hd⟩
  have e := endpoints t p
  simpa using e

structure Ordinary (D : X → X → Prop) (K : X → Prop) : Prop where
  independent : ∀ i j, K i → K j → ¬ D i j
  absorbs : ∀ i, ¬ K i → ∃ j, K j ∧ D i j

def lift (K : X → Prop) : Node X → Prop
  | s => True
  | a i => K i
  | _ => False

def trace (L : Node X → Prop) (i : X) := L (a i)

theorem forced {L : Node X → Prop} (k : Kernel (Edge D) R L) : L s := by
  apply Classical.byContradiction; intro hs
  obtain ⟨y,_,p⟩ := k.absorbs s hs
  exact sink p

theorem recover (t : Turns R) {L : Node X → Prop} (k : Kernel (Edge D) R L) :
    lift (trace L) = L := by
  have hs := forced k
  funext x
  apply propext
  cases x with
  | s => exact ⟨fun _ => hs, fun _ => trivial⟩
  | a _ => exact Iff.rfl
  | w i => exact ⟨False.elim, fun h => k.independent _ _ h hs (wSink i)⟩
  | v i => exact ⟨False.elim, fun h => k.independent _ _ h hs (vSink t i)⟩
  | u i => exact ⟨False.elim, fun h => k.independent _ _ h hs (uSink t i)⟩

theorem liftIff (t : Turns R) (hd : Loopless D) (K : X → Prop) :
    Kernel (Edge D) R (lift K) ↔ Ordinary D K := by
  constructor
  · intro k
    constructor
    · exact fun i j hi hj d => k.independent (a i) (a j) hi hj (across t hd d)
    · intro i hi
      obtain ⟨y,hy,p⟩ := k.absorbs (a i) hi
      cases y with
      | a j => exact ⟨j,hy,(portIff t hd i j).mp p⟩
      | s => exact (portSink t i p).elim
      | _ => exact False.elim hy
  · intro k
    constructor
    · intro x y hx hy p
      cases x with
      | s => exact sink p
      | a i =>
        cases y with
        | a j => exact k.independent i j hx hy ((portIff t hd i j).mp p)
        | s => exact portSink t i p
        | _ => exact False.elim hy
      | _ => exact False.elim hx
    · intro x hx
      cases x with
      | s => exact (hx trivial).elim
      | w i => exact ⟨s,trivial,wSink i⟩
      | v i => exact ⟨s,trivial,vSink t i⟩
      | u i => exact ⟨s,trivial,uSink t i⟩
      | a i =>
        obtain ⟨j,hj,d⟩ := k.absorbs i hx
        exact ⟨a j,hj,across t hd d⟩

theorem project (t : Turns R) (hd : Loopless D) {L : Node X → Prop}
    (k : Kernel (Edge D) R L) : Ordinary D (trace L) := by
  apply (liftIff t hd _).mp
  rw [recover t k]
  exact k

theorem bijection (t : Turns R) (hd : Loopless D) :
    (∀ K, Ordinary D K → Kernel (Edge D) R (lift K)) ∧
    (∀ L, Kernel (Edge D) R L → Ordinary D (trace L)) ∧
    (∀ K : X → Prop, trace (lift K) = K) ∧
    (∀ L, Kernel (Edge D) R L → lift (trace L) = L) :=
  ⟨fun K => (liftIff t hd K).mpr, fun _ => project t hd,
    fun _ => rfl, fun _ => recover t⟩

-- Contrast with walks, which may repeat w i.
def Walk (G : Graph X) (R : Rule) (x y : X) :=
  ∃ xs q, Run G R none x xs y q ∧ xs ≠ []

theorem walks (t : Turns R) (D : X → X → Prop) :
    ∀ x : Node X, x ≠ s → Walk (Edge D) R x s := by
  intro x h
  suffices x = s ∨ Walk (Edge D) R x s from this.resolve_left h
  have pathWalk {z : Node X} (p : Reach (Edge D) R z s) : Walk (Edge D) R z s := by
    obtain ⟨xs,q,r,n,_⟩ := p
    exact ⟨xs,q,r,n⟩
  cases x with
  | s => exact .inl rfl
  | w i => exact .inr (pathWalk (wSink i))
  | u i => exact .inr (pathWalk (uSink t i))
  | v i => exact .inr (pathWalk (vSink t i))
  | a i =>
    exact .inr ⟨[a i,w i,v i,u i,w i],some 1,
      .step (.aw i) trivial (.step (.wv i) t.br (.step (.vu i) t.rg
      (.step (.uw i) t.gg (.step (.ws i) t.gg .nil)))), by simp⟩

def triangle (i j : Fin 3) := j = i + 1
theorem triLoopless : Loopless triangle := by unfold Loopless triangle; decide

theorem noOrdinary (K : Fin 3 → Prop) : ¬ Ordinary triangle K := by
  intro k
  have alt (i : Fin 3) : K i ↔ ¬ K (i + 1) := by
    constructor
    · exact fun hi hj => k.independent i (i+1) hi hj rfl
    · intro h
      apply Classical.byContradiction; intro hn
      obtain ⟨j,hj,e⟩ := k.absorbs i hn
      unfold triangle at e
      exact h (e ▸ hj)
  have h0 : K 0 ↔ ¬ K 1 := alt 0
  have h1 : K 1 ↔ ¬ K 2 := alt 1
  have h2 : K 2 ↔ ¬ K 0 := alt 2
  grind

def vertices : List (Node (Fin 3)) :=
  [a 0,w 0,v 0,u 0,a 1,w 1,v 1,u 1,a 2,w 2,v 2,u 2,s]

theorem completeList : vertices.length = 13 ∧ vertices.Nodup ∧
    ∀ x : Node (Fin 3), x ∈ vertices := by
  refine ⟨rfl,by decide,?_⟩
  intro x
  cases x <;> simp [vertices] <;> omega

theorem counterexample (t : Turns R) : ¬ ∃ L, Kernel (Edge triangle) R L := by
  rintro ⟨L,k⟩
  exact noOrdinary (trace L) (project t triLoopless k)

-- A necessary test for panchromaticity, restricted even to finite oriented
-- graphs without parallel arcs, with colours in {0,1,2}.
def UniversalOriented (R : Rule) : Prop :=
  ∀ (Y : Type) (G : Graph Y) (l : List Y), (∀ y, y ∈ l) →
    (∀ x y c, G x y c → x ≠ y ∧ c < 3) →
    (∀ x y c d, G x y c → G x y d → c = d) →
    (∀ x y c d, G x y c → ¬ G y x d) →
    ∃ K, Kernel G R K

theorem negativeF1 : ¬ UniversalOriented F1 := by
  intro yes
  exact counterexample f1turns (yes _ (Edge triangle) vertices completeList.2.2
    (fun _ _ _ => shape) (fun _ _ _ _ => uniqueColour)
    (fun _ _ _ _ => oriented triLoopless))

#print axioms bijection
#print axioms walks
#print axioms negativeF1
end Simulation

namespace Simulation
open Stretch Stretch.Applications Node

-- Independence is often stated just for distinct members.
theorem irreflexive {X : Type} (G : Graph X) (R : Rule) (x : X) :
    ¬ Reach G R x x := by
  rintro ⟨xs,q,r,n,h⟩
  cases r with
  | nil => contradiction
  | step e _ r =>
    apply (List.nodup_cons.mp h).1
    simp

abbrev Triple := Node (Fin 3) × Node (Fin 3) × Nat
def block (i : Fin 3) : List Triple :=
  [(a i,w i,0),(w i,v i,2),(w i,s,1),(v i,a i,0),
   (v i,u i,1),(u i,w i,1),(u i,v (i+1),0)]

def arcs : List Triple := block 0 ++ block 1 ++ block 2

theorem arcCount : arcs.length = 21 ∧ arcs.Nodup := by
  constructor <;> decide

theorem exactArcs (x y : Node (Fin 3)) (c : Nat) :
    (x,y,c) ∈ arcs ↔ Edge triangle x y c := by
  have iffBlock : (x,y,c) ∈ arcs ↔ ∃ i, (x,y,c) ∈ block i := by
    simp only [arcs,List.mem_append]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl <;> simp [h]
  rw [iffBlock]
  constructor
  · rintro ⟨i,h⟩
    simp only [block,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .aw _
    · exact .wv _
    · exact .ws _
    · exact .va _
    · exact .vu _
    · exact .uw _
    · exact .cross rfl
  · intro e
    cases e with
    | @cross i j d => unfold triangle at d; subst j; exact ⟨i,by simp [block]⟩
    | aw i | wv i | ws i | va i | vu i | uw i => exact ⟨i,by simp [block]⟩

-- Universal existence in the three-colour relation model. Equal-colour
-- parallel copies do not affect existential path reachability.
def Panchromatic3 (R : Rule) : Prop :=
  ∀ (Y : Type) (G : Graph Y) (l : List Y), (∀ y, y ∈ l) →
    (∀ x y c, G x y c → x ≠ y ∧ c < 3) → ∃ K, Kernel G R K

theorem problem17 : ¬ Panchromatic3 F1 := by
  intro p
  exact negativeF1 (fun Y G l hl sh _ _ => p Y G l hl sh)

#print axioms problem17
#print axioms exactArcs
#print axioms arcCount
#print axioms irreflexive
end Simulation
