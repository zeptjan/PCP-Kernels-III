import Model
namespace ByPaths.Cert
open Stretch Simulation
variable {V C : Type} {H : Rel C}
-- Numerical colours on the obstruction templates are local indices only.
def paint (G : Graph V) (f : Nat → C) : Host V C :=
  fun x y c => ∃ i, G x y i ∧ f i = c
def pull (H : Rel C) (f : Nat → C) : Rule := fun i j => H (f i) (f j)
def labels (a b c : C) : Nat → C
  | 0 => a
  | 1 => b
  | _ => c

theorem runMap {G : Graph V} {f : Nat → C} {p x xs y}
    : ByPaths.Run (paint G f) H (p.map f) x xs y ↔
      ∃ q, Stretch.Run G (pull H f) p x xs y q := by
  have turn (o : Option Nat) (i : Nat) :
      Allowed H (o.map f) (f i) ↔ OK (pull H f) o i := by
    cases o <;> exact Iff.rfl
  induction xs generalizing p x with
  | nil =>
    constructor
    · intro r; cases r; exact ⟨_,.nil⟩
    · rintro ⟨_,r⟩; cases r; exact .nil
  | cons _ _ ih =>
    constructor
    · intro r
      cases r with
      | step e ok t =>
        obtain ⟨i,g,rfl⟩ := e
        obtain ⟨q,u⟩ := (ih (p := some i)).mp t
        exact ⟨q,.step g ((turn p i).mp ok) u⟩
    · rintro ⟨_,r⟩
      cases r with
      | @step _ _ i _ _ _ _ e ok t =>
        exact .step ⟨i,e,rfl⟩ ((turn p i).mpr ok) ((ih (p := some i)).mpr ⟨_,t⟩)

theorem reachMap {G : Graph V} {f : Nat → C} {x y} :
    ByPaths.Reach (paint G f) H x y ↔ Stretch.Reach G (pull H f) x y := by
  constructor
  · rintro ⟨xs,r,n,d⟩
    obtain ⟨q,s⟩ := (runMap (H := H) (p := none) (f := f)).mp r
    exact ⟨xs,q,s,n,d⟩
  · rintro ⟨xs,q,r,n,d⟩
    exact ⟨xs,(runMap (p := none) (f := f)).mpr ⟨q,r⟩,n,d⟩

theorem kernelMap {G : Graph V} {f : Nat → C} {K} :
    ByPaths.Kernel (paint G f) H K ↔ Stretch.Kernel G (pull H f) K := by
  constructor
  · intro k
    refine ⟨fun x y a b r => k.independent x y a b (reachMap.mpr r),?_⟩
    intro x n
    obtain ⟨y,h,t⟩ := k.absorbs x n
    exact ⟨y,h,reachMap.mp t⟩
  · intro k
    refine ⟨fun x y a b r => k.independent x y a b (reachMap.mp r),?_⟩
    intro x n
    obtain ⟨y,h,t⟩ := k.absorbs x n
    exact ⟨y,h,reachMap.mpr t⟩

structure Template (G : Graph V) : Prop where
  vertices : ∃ l : List V, l.length ≤ 13 ∧ ∀ x, x ∈ l
  arcs : ∃ l : List (V × V × Nat), l.length ≤ 21 ∧ ∀ x y c, G x y c → (x,y,c) ∈ l
  legal : ∀ ⦃x y c⦄, G x y c → x ≠ y ∧ c < 3
  single : ∀ ⦃x y c d⦄, G x y c → G x y d → c = d

theorem smallPaint {G : Graph V} (a : Template G) (f : Nat → C) :
    Small (paint G f) := by
  refine ⟨?_,a.vertices,?_,?_,?_⟩
  · rintro x y c ⟨_,e,_⟩; exact (a.legal e).1
  · rintro _ _ _ _ ⟨_,e,rfl⟩ ⟨_,g,rfl⟩; exact congrArg f (a.single e g)
  · obtain ⟨l,n,m⟩ := a.arcs
    refine ⟨l.map (fun (x,y,i) => (x,y,f i)), by simpa using n,?_⟩
    rintro x y _ ⟨i,e,rfl⟩
    exact List.mem_map.mpr ⟨(x,y,i),m x y i e,rfl⟩
  · refine ⟨[f 0,f 1,f 2],by simp,?_⟩
    rintro x y _ ⟨i,e,rfl⟩
    have := (a.legal e).2
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl|rfl|rfl <;> simp

theorem tested (u : SmallTest H) {G : Graph V} (a : Template G) (f : Nat → C) :
    ∃ K, Stretch.Kernel G (pull H f) K := by
  obtain ⟨K,h⟩ := u _ _ (smallPaint a f)
  exact ⟨K,kernelMap.mp h⟩

theorem returnTemplate : Template (Edge triangle) := by
  refine ⟨⟨vertices,by simp [completeList.1],completeList.2.2⟩,
    ⟨arcs,by simp [arcCount.1],fun x y c => (exactArcs x y c).mpr⟩,
    fun _ _ _ => shape,fun _ _ _ _ => uniqueColour⟩

theorem closeTurn (u : SmallTest H) (a b c : C)
    (aa : H a a) (cc : H c c) (ab : H a b) (bc : H b c) (ca : H c a) :
    H a c := by
  apply Classical.byContradiction
  intro ac
  exact counterexample (R := pull H (labels a c b)) ⟨ab,bc,ca,aa,cc,ac⟩
    (tested u returnTemplate (labels a c b))

-- A blocked directed triangle. Repetitions of its three colours are permitted.
def Tri : Graph (Fin 3) := fun i j c => j = i + 1 ∧ c = i.val

theorem triTemplate : Template Tri := by
  refine ⟨⟨[0,1,2],by decide,by intro i; simp; omega⟩,
      ⟨[(0,1,0),(1,2,1),(2,0,2)],by decide,?_⟩,?_,?_⟩
  · rintro i _ _ ⟨rfl,rfl⟩
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  · rintro i _ _ ⟨rfl,rfl⟩; exact ⟨by omega,i.isLt⟩
  · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

theorem cycleTurn (u : SmallTest H) (a b c : C) :
    H a b ∨ H b c ∨ H c a := by
  apply Classical.byContradiction
  intro bad
  let R := pull H (labels a b c)
  have fail (i : Fin 3) : ¬ R i.val (i+1 : Fin 3).val := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact fun h => bad (.inl h)
    · exact fun h => bad (.inr (.inl h))
    · exact fun h => bad (.inr (.inr h))
  obtain ⟨K,k⟩ := tested u triTemplate (labels a b c)
  apply noOrdinary K
  constructor
  · intro i j hi hj e
    exact k.independent i j hi hj ⟨[i],some i.val,.step ⟨e,rfl⟩ trivial .nil,
      by simp,by have ne : i ≠ j := fun d => triLoopless _ (d ▸ e); simp [ne]⟩
  · intro i hi
    obtain ⟨j,hj,_,_,r,n,_⟩ := k.absorbs i hi
    refine ⟨j,hj,?_⟩
    cases r with
    | nil => contradiction
    | step e _ t =>
      obtain ⟨rfl,rfl⟩ := e
      cases t with
      | nil => rfl
      | step g ok _ =>
        obtain ⟨_,rfl⟩ := g
        exact (fail i ok).elim

theorem loops (u : SmallTest H) (a : C) : H a a := by
  rcases cycleTurn u a a a with h|h|h <;> exact h
end ByPaths.Cert
