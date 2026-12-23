import Obstructions
namespace Dynamic
variable {C V : Type} {E : Host V C} {H : C → C → Prop}

-- Allow the zero-step path in the auxiliary preorder.
def J (E : Host V C) (H : C → C → Prop) (x z : V) :=
  ∃ xs, DR E H none x xs z ∧ (xs ++ [z]).Nodup

theorem reset {p x z xs} (t : DR E H p x xs z) : DR E H none x xs z := by
  cases t with
  | nil => exact .nil
  | step e _ r => exact .step e trivial r

theorem suffixPath {p x z xs} (r : DR E H p x xs z)
    (n : (xs ++ [z]).Nodup) (a : V) (ha : a ∈ xs ++ [z]) : J E H a z := by
  induction r with
  | nil =>
    simp at ha
    subst a
    exact ⟨[],.nil,by simp⟩
  | step f ok t ih =>
    rcases List.mem_cons.mp ha with eq|m
    · subst a; exact ⟨_,.step f trivial t,n⟩
    · exact ih (List.nodup_cons.mp n).2 m

theorem prependJ (full : ∀ i j, H i j) {x y z : V} {a : C}
    (f : E x y a) (p : J E H y z) : J E H x z := by
  obtain ⟨xs,r,n⟩ := p
  by_cases m : x ∈ xs ++ [z]
  · exact suffixPath r n _ m
  refine ⟨x :: xs, .step f trivial ?_, List.nodup_cons.mpr ⟨m,n⟩⟩
  cases r with
  | nil => exact .nil
  | @step _ _ b _ _ _ e _ t =>
    exact .step e ⟨a,b,f,e,full _ _⟩ t

theorem transJ (full : ∀ i j, H i j) {x y z : V} (p : J E H x y)
    (q : J E H y z) : J E H x z := by
  obtain ⟨xs,r,_⟩ := p
  suffices ∀ {a i l j}, DR E H a i l j → J E H j z → J E H i z from this r q
  intro a i l j t
  induction t with
  | nil => exact id
  | step f _ _ ih => exact fun p => prependJ full f (ih p)

-- Insert a new vertex only when no current representative absorbs it.
-- Discard representatives that can reach the new one.
theorem representatives (T : V → V → Prop) (refl : ∀ x, T x x)
    (trans : ∀ ⦃x y z⦄, T x y → T y z → T x z) (l : List V) :
    ∃ K : V → Prop, (∀ x y, K x → K y → T x y → x = y) ∧
     ∀ x, x ∈ l → ∃ y, K y ∧ T x y := by
  induction l with
  | nil => exact ⟨fun _ => False,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨K,ind,cov⟩ := ih
    by_cases m : ∃ y, K y ∧ T a y
    · refine ⟨K,ind,?_⟩
      intro x h
      rcases List.mem_cons.mp h with rfl|hx
      · exact m
      · exact cov x hx
    refine ⟨fun x => x = a ∨ (K x ∧ ¬ T x a),?_,?_⟩
    · intro x y hx hy t
      rcases hx with rfl|⟨kx,nx⟩ <;> rcases hy with rfl|⟨ky,ny⟩
      · rfl
      · exact (m ⟨_,ky,t⟩).elim
      · exact (nx t).elim
      · exact ind _ _ kx ky t
    · intro x h
      rcases List.mem_cons.mp h with rfl|hx
      · exact ⟨x,.inl rfl,refl x⟩
      obtain ⟨y,k,t⟩ := cov x hx
      by_cases b : T y a
      · exact ⟨a,.inl rfl,trans t b⟩
      · exact ⟨y,.inr ⟨k,b⟩,t⟩

theorem sufficient (full : ∀ i j, H i j) : Universal H := by
  intro V G l allv _
  obtain ⟨K,ind,cov⟩ := representatives (J G H) (fun x => ⟨[],.nil,by simp⟩)
    (fun {_ _ _} => transJ full) l
  refine ⟨K,?_,?_⟩
  · rintro x y hx hy ⟨xs,t,n,d⟩
    have eq := ind x y hx hy ⟨xs,t,d⟩
    subst y
    cases t with
    | nil => contradiction
    | step _ _ _ => apply (List.nodup_cons.mp d).1; simp
  · intro x hx
    obtain ⟨y,hy,xs,t,d⟩ := cov x (allv x)
    refine ⟨y,hy,xs,t,?_,d⟩
    intro e
    subst xs
    cases t
    exact hx hy

theorem classification (H : C → C → Prop) : Universal H ↔ ∀ b g, H b g :=
  ⟨necessary, sufficient⟩
#print axioms classification
end Dynamic
