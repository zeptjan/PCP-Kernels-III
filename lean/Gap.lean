import Encoding
/- No return turn. The two-way internal pair is adapted from Figure 5
   of Benítez-Bobadilla, Galeana-Sánchez and Hernández-Cruz (2024). -/
namespace NoReturn
open Stretch Simulation ByPaths.Cert
inductive P (X : Type) where
  | y (i : X) | x (i : X) | w (i : X) | s
  deriving DecidableEq
open P
variable {X : Type} {D : X → X → Prop} {R : Rule}
inductive E (D : X → X → Prop) : Graph (P X) where
 | yx (i : X) : E D (y i) (x i) 1
 | xs (i : X) : E D (x i) s 0
 | xw (i : X) : E D (x i) (w i) 2
 | wx (i : X) : E D (w i) (x i) 2
 | wy {i j : X} : D i j → E D (w i) (y j) 0

structure Rules (R : Rule) : Prop where
  ab : R 1 2
  bc : R 2 0
  ac : ¬ R 1 0
  ca : ¬ R 0 1

theorem endpoints (h : Rules R) {i z} (p : Reach (E D) R (y i) z) :
    z = x i ∨ z = w i ∨ ∃ j, D i j ∧ z = y j := by
  obtain ⟨xs,q,r,n,d⟩ := p
  cases r with
  | nil => contradiction
  | step f _ r =>
    cases f
    cases r with
    | nil => exact .inl rfl
    | step f ok r =>
      cases f with
      | xs => exact (h.ac ok).elim
      | xw =>
        cases r with
        | nil => exact .inr (.inl rfl)
        | step f _ r =>
          cases f with
          | wx =>
            exfalso
            have m := (List.nodup_cons.mp (List.nodup_cons.mp d).2).1
            cases r <;> simp at m
          | wy base =>
            cases r with
            | nil => exact .inr (.inr ⟨_,base,rfl⟩)
            | step f ok _ =>
              cases f
              exact (h.ca ok).elim

theorem across (h : Rules R) (hd : Loopless D) {i j} (d : D i j) :
    Reach (E D) R (y i) (y j) := by
  have ne : i ≠ j := by intro eq; subst j; exact hd i d
  exact ⟨[y i,x i,w i],_,.step (.yx i) trivial
    (.step (.xw i) h.ab (.step (.wy d) h.bc .nil)), by simp,by simp [ne]⟩

def put (K : X → Prop) : P X → Prop
  | s => True
  | y i => K i
  | _ => False

def get (L : P X → Prop) := fun i => L (y i)

theorem sinkFree (z : P X) : ¬ Reach (E D) R s z := by
  rintro ⟨_,_,r,n,_⟩
  cases r with
  | nil => contradiction
  | step f _ _ => cases f

theorem xPath (i : X) : Reach (E D) R (x i) s :=
  ⟨[x i],_,.step (.xs i) trivial .nil,by simp,by simp⟩
theorem wPath (h : Rules R) (i : X) : Reach (E D) R (w i) s :=
  ⟨[w i,x i],_,.step (.wx i) trivial (.step (.xs i) h.bc .nil),by simp,by simp⟩

theorem recover (h : Rules R) {L : P X → Prop} (k : Kernel (E D) R L) :
    put (get L) = L := by
  have hs : L s := by
    apply Classical.byContradiction
    intro neg
    obtain ⟨z,_,r⟩ := k.absorbs s neg
    exact sinkFree z r
  funext v
  apply propext
  cases v with
  | s => exact ⟨fun _ => hs,fun _ => trivial⟩
  | x i => exact ⟨False.elim,fun m => k.independent _ _ m hs (xPath i)⟩
  | w i => exact ⟨False.elim,fun m => k.independent _ _ m hs (wPath h i)⟩
  | y _ => rfl

theorem liftIff (h : Rules R) (hd : Loopless D) (K : X → Prop) :
    Kernel (E D) R (put K) ↔ Ordinary D K := by
  constructor
  · intro k
    refine ⟨fun i j a b d => k.independent (y i) (y j) a b (across h hd d),?_⟩
    intro i n
    obtain ⟨z,m,r⟩ := k.absorbs (y i) n
    rcases endpoints h r with rfl|rfl|⟨j,e,rfl⟩
    · exact False.elim m
    · exact False.elim m
    · exact ⟨j,m,e⟩
  · intro k
    constructor
    · intro u z a b r
      cases u with
      | s => exact sinkFree _ r
      | y i =>
        rcases endpoints h r with rfl|rfl|⟨j,e,rfl⟩
        · exact b
        · exact b
        · exact k.independent i j a b e
      | _ => exact a
    · intro u n
      cases u with
      | s => exact (n trivial).elim
      | x i => exact ⟨s,trivial,xPath i⟩
      | w i => exact ⟨s,trivial,wPath h i⟩
      | y i =>
        obtain ⟨j,m,d⟩ := k.absorbs i n
        exact ⟨y j,m,across h hd d⟩

def block (i : Fin 3) : List (P (Fin 3) × P (Fin 3) × Nat) :=
  [(y i,x i,1),(x i,s,0),(x i,w i,2),(w i,x i,2),(w i,y (i+1),0)]

theorem template : Template (E triangle) := by
  refine ⟨⟨[s,x 0,x 1,x 2,y 0,y 1,y 2,w 0,w 1,w 2],by decide,?_⟩,
    ⟨block 0 ++ block 1 ++ block 2,by decide,?_⟩,?_,?_⟩
  · intro v; cases v <;> simp <;> omega
  · intro a b c f
    suffices ∃ i, (a,b,c) ∈ block i by
      obtain ⟨i,m⟩ := this
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl <;> simp [m]
    cases f with
    | @wy i j e => unfold triangle at e; subst j; exact ⟨i,by simp [block]⟩
    | yx i | xs i | xw i | wx i => exact ⟨i,by simp [block]⟩
  · intro _ _ _ f; cases f <;> simp
  · intro _ _ _ _ f g; cases f <;> cases g <;> rfl

theorem transitive {C : Type} {H : ByPaths.Rel C} (u : ByPaths.SmallTest H)
    (a b c : C) (ab : H a b) (bc : H b c) : H a c := by
  by_cases ca : H c a
  · exact closeTurn u a b c (loops u a) (loops u c) ab bc ca
  apply Classical.byContradiction
  intro ac
  have t : Rules (pull H (labels c a b)) := ⟨ab,bc,ac,ca⟩
  obtain ⟨K,k⟩ := tested u template (labels c a b)
  apply noOrdinary (get K)
  apply (liftIff t triLoopless _).mp
  rw [recover t k]
  exact k
#print axioms transitive
end NoReturn
