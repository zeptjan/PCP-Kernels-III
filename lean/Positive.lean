import Orders
namespace ByPaths
open StructureAudit
variable {V C : Type} {E : Host V C} {H : Rel C}

def Simple (E : Host V C) (H : Rel C) (p : Option C) (x z : V) :=
  ∃ xs, Run E H p x xs z ∧ (xs ++ [z]).Nodup

theorem suffix (tr : ∀ a b c, H a b → H b c → H a c)
    {p x xs z} (r : Run E H p x xs z) (n : (xs ++ [z]).Nodup)
    {u} (hu : u ∈ xs ++ [z]) {q} (weak : ∀ c, Allowed H p c → Allowed H q c) :
    Simple E H q u z := by
  induction r with
  | nil =>
    simp at hu
    subst u
    exact ⟨[],.nil,by simp⟩
  | @step x y c p ys z e ok t ih =>
    rcases List.mem_cons.mp hu with eq|m
    · subst u
      exact ⟨_,.step e (weak _ ok) t,n⟩
    apply ih (List.nodup_cons.mp n).2 m
    intro d cd
    apply weak
    cases p with
    | none => trivial
    | some a => exact tr a c d ok cd

theorem shorten (tr : ∀ a b c, H a b → H b c → H a c)
    {p x xs z} (r : Run E H p x xs z) : Simple E H p x z := by
  induction r with
  | nil => exact ⟨[],.nil,by simp⟩
  | @step x y c p _ z e ok _ ih =>
    obtain ⟨ys,t,n⟩ := ih
    by_cases m : x ∈ ys ++ [z]
    · apply suffix tr t n m
      intro d cd
      cases p with
      | none => trivial
      | some a => exact tr a c d ok cd
    exact ⟨_,.step e ok t,List.nodup_cons.mpr ⟨m,n⟩⟩

/-- Reflexive reachability by arcs entirely in one block. -/
inductive Mono (E : Host V C) (f : C → Bool) (i : Bool) : Rel V where
 | nil : Mono E f i x x
 | step : E x y c → f c = i → Mono E f i y z → Mono E f i x z

variable {f : C → Bool} {d i : Bool}
theorem monoPre (E : Host V C) (f : C → Bool) (i : Bool) : Pre (Mono E f i) := by
  refine ⟨fun _ => .nil,?_⟩
  intro x y z r s
  induction r with
  | nil => exact s
  | step e h _ ih => exact .step e h (ih s)

def Both (E : Host V C) (f : C → Bool) (d : Bool) : Rel V :=
  if d then SeqR (Mono E f false) (Mono E f true)
  else Join (Mono E f false) (Mono E f true)

theorem pureTail {a x xs z} (r : Run E H (some a) x xs z)
    (lock : ∀ b c, f b = i → H b c → f c = i) (fa : f a = i) :
    Mono E f i x z := by
  induction xs generalizing x a with
  | nil => cases r; exact .nil
  | cons _ xs ih =>
    cases r with
    | step e ok t =>
      have eq := lock _ _ fa ok
      exact .step e eq (ih t eq)

theorem seqRun (law : ∀ a b, H a b ↔ Turn true (f a) (f b))
    {p x xs z} (r : Run E H p x xs z) :
    SeqR (Mono E f false) (Mono E f true) x z := by
  induction r with
  | nil => exact ⟨_,.nil,.nil⟩
  | @step x y c _ _ z e _ t ih =>
    cases h : f c with
    | false =>
      obtain ⟨w,u,v⟩ := ih
      exact ⟨w,.step e h u,v⟩
    | true =>
      have locked : ∀ b a, f b = true → H b a → f a = true := by
        intro b a hb ha
        have u := (law b a).mp ha
        unfold Turn at u
        grind
      exact ⟨x,.nil,.step e h (pureTail t locked h)⟩

theorem fromRun (law : ∀ a b, H a b ↔ Turn d (f a) (f b))
    {x xs z} (r : Run E H none x xs z) : Both E f d x z := by
  cases d with
  | true => exact seqRun law r
  | false =>
    cases r with
    | nil => exact Or.inl Mono.nil
    | @step _ y c _ _ _ e _ t =>
      have lock (i) : ∀ b a, f b = i → H b a → f a = i := by
        intro b a hb ha
        have eq : f b = f a := by simpa [Turn] using (law b a).mp ha
        exact eq.symm.trans hb
      cases u : f c with
      | false => exact Or.inl (Mono.step e u (pureTail t (lock false) u))
      | true => exact Or.inr (Mono.step e u (pureTail t (lock true) u))

def Ready (f : C → Bool) (d : Bool) (p : Option C) (i : Bool) :=
  ∀ c, p = some c → Turn d (f c) i

theorem prefixRun (law : ∀ a b, H a b ↔ Turn d (f a) (f b))
    {x y z : V} (t : Mono E f i x y)
    (rest : ∀ p, Ready f d p i → ∃ xs, Run E H p y xs z)
    (p : Option C) (hp : Ready f d p i) : ∃ xs, Run E H p x xs z := by
  induction t generalizing p with
  | nil => exact rest p hp
  | @step x y a _ e h _ ih =>
    obtain ⟨ys,r⟩ := ih rest (some a) (by
      intro c eq; cases eq; exact .inl h)
    refine ⟨_,.step e ?_ r⟩
    cases p with
    | none => trivial
    | some c => exact (law c a).mpr (h.symm ▸ hp c rfl)

theorem toRun (law : ∀ a b, H a b ↔ Turn d (f a) (f b))
    {x z : V} (t : Both E f d x z) : ∃ xs, Run E H none x xs z := by
  have single {j : Bool} {u : V} (m : Mono E f j u z) (p) (h : Ready f d p j) :=
    prefixRun law m (z := z) (fun _ _ => ⟨[],.nil⟩) p h
  cases d with
  | false =>
    change Join _ _ x z at t
    rcases t with h|h
    · exact single h none (by simp [Ready])
    · exact single h none (by simp [Ready])
  | true =>
    change SeqR _ _ x z at t
    obtain ⟨w,a,b⟩ := t
    refine prefixRun law a ?_ none (by simp [Ready])
    intro p _
    apply single b
    intro c _
    cases f c <;> simp [Turn]

theorem reachIff (law : ∀ a b, H a b ↔ Turn d (f a) (f b))
    (x y : V) : Reach E H x y ↔ x ≠ y ∧ Both E f d x y := by
  constructor
  · intro r
    have ne : x ≠ y := by intro eq; subst y; exact irreflexive r
    obtain ⟨_,t,_,_⟩ := r
    exact ⟨ne,fromRun law t⟩
  · rintro ⟨ne,b⟩
    obtain ⟨_,r⟩ := toRun law b
    obtain ⟨xs,t,n⟩ := shorten (localOfBlocks (H := H) ⟨d,f,law⟩).step r
    refine ⟨xs,t,?_,n⟩
    intro eq
    subst xs
    cases t
    exact ne rfl

theorem sufficient (b : Blocks H) : Universal H := by
  rintro W G l allv _
  obtain ⟨d,f,law⟩ := b
  have sol : ∃ S, Solution (Both G f d) (fun _ => True) S := by
    cases d with
    | false => exact unionSolution (monoPre G f false) (monoPre G f true) allv
    | true => exact compositionSolution (monoPre G f false) (monoPre G f true) allv
  obtain ⟨S,s⟩ := sol
  refine ⟨S,?_,?_⟩
  · intro x y hx hy r
    obtain ⟨ne,h⟩ := (reachIff law _ _).mp r
    exact ne (s.ind hx hy h)
  · intro x hx
    obtain ⟨y,h,r⟩ := s.cov x trivial
    exact ⟨y,h,(reachIff law _ _).mpr ⟨fun eq => hx (eq.symm ▸ h),r⟩⟩

#print axioms sufficient
end ByPaths
