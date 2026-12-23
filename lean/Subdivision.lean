import Encoding

/- Shared-sink triangle subdivision. Labels 0,1,2 stand for a,b,c. -/
namespace Subdiv
open Stretch Simulation ByPaths.Cert
inductive P where
 | p (i : Fin 3) | x (i : Fin 3) | s
 deriving DecidableEq
open P
inductive E : Graph P where
 | first (i : Fin 3) : E (p i) (x i) 0
 | last (i : Fin 3) : E (x i) (p (i+1)) 1
 | exit (i : Fin 3) : E (x i) s 2

def block (i : Fin 3) : List (P × P × Nat) :=
  [(p i,x i,0),(x i,p (i+1),1),(x i,s,2)]

theorem template : Template E := by
  refine ⟨⟨[s,x 0,x 1,x 2,p 0,p 1,p 2],by decide,?_⟩,
    ⟨block 0 ++ block 1 ++ block 2,by decide,?_⟩,?_,?_⟩
  · intro v; cases v <;> simp <;> omega
  · intro a b c f
    suffices ∃ i, (a,b,c) ∈ block i by
      obtain ⟨i,m⟩ := this
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl <;> simp [m]
    cases f with
    | first i | last i | exit i => exact ⟨i,by simp [block]⟩
  · intro _ _ _ f; cases f <;> simp
  · intro _ _ _ _ f g; cases f <;> cases g <;> rfl

theorem obstruction {R : Rule} (ab : R 0 1) (ba : ¬ R 1 0) (ac : ¬ R 0 2)
    {K} (k : Kernel E R K) : False := by
  have hs : K s := by
    apply Classical.byContradiction
    intro n
    obtain ⟨_,_,_,_,r,h,_⟩ := k.absorbs _ n
    cases r with
    | nil => contradiction
    | step e _ _ => cases e
  apply noOrdinary (fun i => K (p i))
  constructor
  · intro i j a b t
    unfold triangle at t
    subst j
    have h : i ≠ i+1 := by omega
    exact k.independent (p i) (p (i+1)) a b
      ⟨[p i,x i],_,.step (.first i) trivial (.step (.last i) ab .nil),by simp,by simp [h]⟩
  · intro i hi
    obtain ⟨z,m,_,_,r,n,_⟩ := k.absorbs (p i) hi
    cases r with
    | nil => contradiction
    | step e _ t =>
      cases e
      cases t with
      | nil =>
        exact (k.independent (x i) s m hs
          ⟨[x i],_,.step (.exit i) trivial .nil,by simp,by simp⟩).elim
      | step f ok r =>
        cases f with
        | exit => exact (ac ok).elim
        | last =>
          cases r with
          | nil => exact ⟨_,m,rfl⟩
          | step g u _ => cases g; exact (ba u).elim

theorem strictBottom {C : Type} {H : ByPaths.Rel C} (u : ByPaths.SmallTest H)
    (a b c : C) (ab : H a b) (ba : ¬ H b a) : H a c := by
  apply Classical.byContradiction
  intro ac
  obtain ⟨_,k⟩ := tested u template (labels a b c)
  exact obstruction (R := pull H (labels a b c)) ab ba ac k
#print axioms strictBottom
end Subdiv
