import Dynamic
namespace Dynamic
open Stretch Simulation
variable {C : Type} {H : C → C → Prop} {b g : C}

-- A single missing loop permits the constant colour directed triangle.
theorem allLoops (yes : Universal H) (b : C) : H b b := by
  let E : Host (Fin 3) C := fun i j a => triangle i j ∧ a = b
  obtain ⟨K,k⟩ := yes _ E [0,1,2] (by intro i; simp; omega)
    (by intro i j _ f eq; subst j; exact triLoopless _ f.1)
  apply Classical.byContradiction
  intro bad
  apply noOrdinary K
  constructor
  · intro i j hi hj e
    exact k.independent _ _ hi hj
      ⟨[i], .step (c := b) ⟨e,rfl⟩ trivial .nil, by simp, by
        have : i ≠ j := fun h => triLoopless _ (h ▸ e)
        simp [this]⟩
  · intro i hi
    obtain ⟨j,hj,xs,r,n,_⟩ := k.absorbs i hi
    refine ⟨j,hj,?_⟩
    cases r with
    | nil => contradiction
    | step f _ tail =>
      cases tail with
      | nil => exact f.1
      | step _ ok _ =>
        obtain ⟨a,c,ha,hc,h⟩ := ok
        rw [ha.2,hc.2] at h
        exact (bad h).elim

-- A trimmed version of the Figure 5 construction in the 2024 paper.
namespace Gap
inductive P where
 | y (i : Fin 3) | x (i : Fin 3) | w (i : Fin 3) | s
 deriving DecidableEq
open P
inductive E : Graph P where
 | yx (i : Fin 3) : E (y i) (x i) 1
 | xs (i : Fin 3) : E (x i) s 0
 | xw (i : Fin 3) : E (x i) (w i) 2
 | wx (i : Fin 3) : E (w i) (x i) 2
 | wy (i : Fin 3) : E (w i) (y (i+1)) 0

def R : Rule := fun i j => ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)
theorem law (bb : H b b) (gg : H g g) (bg : ¬ H b g) (gb : ¬ H g b)
    (i j : Nat) : Compat H (palette b g i) (palette b g j) ↔ R i j := by
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    constructor <;> rintro ⟨rfl,rfl⟩ <;> simp [palette] at ha hc
    · exact bg (ha ▸ hc ▸ h)
    · exact gb (ha ▸ hc ▸ h)
  · intro h
    unfold R at h
    by_cases u : i ≠ 1 ∧ j ≠ 1
    · exact ⟨b,b,.inl ⟨u.1,rfl⟩,.inl ⟨u.2,rfl⟩,bb⟩
    exact ⟨g,g,.inr ⟨by omega,rfl⟩,.inr ⟨by omega,rfl⟩,gg⟩

theorem endpoints {i z} (p : Reach E R (y i) z) :
    z = x i ∨ z = w i ∨ z = y (i+1) := by
  obtain ⟨xs,q,r,n,d⟩ := p
  cases r with
  | nil => contradiction
  | step f _ r =>
    cases f
    cases r with
    | nil => exact .inl rfl
    | step f ok r =>
      cases f with
      | xs => exact (ok.2 ⟨rfl,rfl⟩).elim
      | xw =>
        cases r with
        | nil => exact .inr (.inl rfl)
        | step f _ r =>
          cases f with
          | wx =>
            exfalso
            have m := (List.nodup_cons.mp (List.nodup_cons.mp d).2).1
            cases r <;> simp at m
          | wy =>
            cases r with
            | nil => exact .inr (.inr rfl)
            | step f ok _ =>
              cases f
              exact (ok.1 ⟨rfl,rfl⟩).elim

theorem obstruction : ¬ ∃ K, Kernel E R K := by
  rintro ⟨K,k⟩
  have hs : K s := by
    apply Classical.byContradiction
    intro h
    obtain ⟨_,_,_,_,r,n,_⟩ := k.absorbs s h
    cases r with
    | nil => contradiction
    | step f _ _ => cases f
  have nx (i) : ¬ K (x i) := fun h => k.independent _ _ h hs
    ⟨[x i],_,.step (.xs i) trivial .nil,by simp,by simp⟩
  have nw (i) : ¬ K (w i) := fun h => k.independent _ _ h hs
    ⟨[w i,x i],_,.step (.wx i) trivial (.step (.xs i) (by simp [OK,R]) .nil),
      by simp,by simp⟩
  apply noOrdinary (fun i => K (y i))
  constructor
  · intro i j hi hj e
    unfold triangle at e
    subst j
    have h : i ≠ i+1 := by omega
    exact k.independent _ _ hi hj
      ⟨[y i,x i,w i],_,.step (.yx i) trivial
        (.step (.xw i) (by simp [OK,R]) (.step (.wy i) (by simp [OK,R]) .nil)),
        by simp,by simp [h]⟩
  · intro i hi
    obtain ⟨z,hz,p⟩ := k.absorbs (y i) hi
    rcases endpoints p with rfl|rfl|rfl
    · exact (nx i hz).elim
    · exact (nw i hz).elim
    · exact ⟨_,hz,rfl⟩

theorem noGap (bb : H b b) (gg : H g g) (bg : ¬ H b g) (gb : ¬ H g b) :
    ¬ Universal H := by
  intro yes
  obtain ⟨K,h⟩ := yes _ (Paint E (palette b g))
    [s,x 0,x 1,x 2,y 0,y 1,y 2,w 0,w 1,w 2]
    (by intro v; cases v <;> simp <;> omega)
    (by rintro _ _ _ ⟨_,f,_⟩; cases f <;> simp)
  exact obstruction ⟨K,(kernelIff (G := E) (by
    intro _ _ _ _ f l; cases f <;> cases l <;> rfl)
      (hasColour b g) (law bb gg bg gb) _).mp h⟩
end Gap

theorem necessary (u : Universal H) (b g : C) : H b g := by
  apply Classical.byContradiction
  intro bg
  have bb := allLoops u b
  have gg := allLoops u g
  by_cases gb : H g b
  · exact noDirected bb gg gb bg u
  · exact Gap.noGap bb gg bg gb u

#print axioms necessary
end Dynamic
