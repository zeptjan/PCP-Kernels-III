import Subgraphs
namespace Deletion
open Dynamic Simulation
variable {X : Type} {R : X → X → Prop}
def Hered (R : X → X → Prop) := ∀ E, Sub E (full R) → ∃ K, DK E H3 K

theorem noCycle (all : Hered R) (hd : Loopless R) {n : Nat} (hn : 3 ≤ n)
    (odd : n % 2 = 1) (f : Fin n → X) (inj : ∀ i j, f i = f j → i = j)
    (edges : ∀ i, R (f i) (f (nxt i))) : False := by
  let D := fun x y => ∃ i, x = f i ∧ y = f (nxt i)
  have sub : ∀ i j, D i j → R i j := by
    rintro _ _ ⟨k,rfl,rfl⟩; exact edges k
  have h : Sub (full D) (full R) := by
    intro x y r e
    cases x with
    | u i =>
      rcases e with g|⟨j,p,d,q⟩
      · exact .inl g
      exact .inr ⟨j,p,sub _ _ d,q⟩
    | _ => exact e
  obtain ⟨t,ok⟩ := (global _ D (fun i d => hd i (sub i i d))).mp (all _ h)
  apply oddRing hn odd
  apply (global _ ring (ringFree hn)).mpr
  refine ⟨fun i => t (f i),?_⟩
  intro i
  have eq : (∃ j, ring i j ∧ t (f j)) = (∃ y, D (f i) y ∧ t y) := by
    apply propext
    constructor
    · rintro ⟨j,e,b⟩
      exact ⟨f j,⟨i,rfl,congrArg f e⟩,b⟩
    · rintro ⟨_,⟨j,e,rfl⟩,b⟩
      exact ⟨nxt j,congrArg nxt (inj i j e).symm,b⟩
  change Can 127 (∃ j, ring i j ∧ t (f j)) (t (f i))
  rw [eq]
  exact ok _

def Tour (R : X → X → Prop) (n : Nat) (f : Nat → X) :=
  n % 2 = 1 ∧ f n = f 0 ∧ ∀ i, i < n → R (f i) (f (i+1))

theorem shortenTour (all : Hered R) (hd : Loopless R) (n : Nat) (f : Nat → X)
    (tour : Tour R n f) : False := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    obtain ⟨odd,closed,edge⟩ := tour
    have hn : 3 ≤ n := by
      apply Classical.byContradiction
      intro h
      have one : n = 1 := by omega
      subst n
      have e : R (f 0) (f 1) := edge 0 (by decide)
      exact hd _ (closed ▸ e)
    have uniq (i j : Nat) (ij : i < j) (jn : j < n) (eq : f i = f j) : False := by
      by_cases par : (j-i)%2 = 1
      · apply ih (j-i) (by omega) (fun k => f (i+k))
        refine ⟨par,?_,?_⟩
        · simpa [show i+(j-i)=j by omega] using eq.symm
        · intro k hk
          exact edge (i+k) (by omega)
      · apply ih (n-(j-i)) (by omega) (fun k => if k ≤ i then f k else f (k+(j-i)))
        refine ⟨by omega,?_,?_⟩
        · simp [show ¬ n-(j-i) ≤ i by omega,show n-(j-i)+(j-i)=n by omega,closed]
        · intro k hk
          by_cases lt : k < i
          · simp [show k ≤ i by omega,show k+1 ≤ i by omega,edge k (by omega)]
          by_cases same : k = i
          · subst k
            simp [show ¬ i+1 ≤ i by omega,show i+1+(j-i) = j+1 by omega,eq,edge j jn]
          simp [show ¬ k ≤ i by omega,show ¬ k+1 ≤ i by omega,
            show k+1+(j-i) = (k+(j-i))+1 by omega,edge (k+(j-i)) (by omega)]
    apply noCycle all hd hn odd (fun i => f i.val)
    · intro i j e
      apply Fin.ext
      by_cases h : i.val < j.val
      · exact (uniq _ _ h j.isLt e).elim
      by_cases g : j.val < i.val
      · exact (uniq _ _ g i.isLt e.symm).elim
      omega
    · intro i
      have step := edge i.val i.isLt
      unfold nxt
      split
      · exact step
      · have e : i.val+1=n := by omega
        rw [e,closed] at step
        exact step

theorem evenSeq {x y} (p : Even R x y) :
    ∃ n : Nat, ∃ f : Nat → X, n%2 = 0 ∧ f 0 = x ∧ f n = y ∧
      ∀ i, i < n → R (f i) (f (i+1)) := by
  induction p with
  | nil => exact ⟨0,fun _ => _,rfl,rfl,rfl,by simp⟩
  | @pair x y z w a b _ ih =>
    obtain ⟨n,f,ev,start,last,steps⟩ := ih
    let g : Nat → X | 0 => x | 1 => y | k+2 => f k
    refine ⟨n+2,g,by omega,rfl,last,?_⟩
    intro i hi
    match i with
    | 0 => exact a
    | 1 => exact (show R y (f 0) by rw [start]; exact b)
    | k+2 => exact steps k (by omega)

theorem exactCriterion (hd : Loopless R) (l : List X) (cov : ∀ x, x ∈ l) :
    Hered R ↔ NoOdd R := by
  refine ⟨?_,fun no _ => hereditary no l cov⟩
  intro all x y p d
  obtain ⟨n,f,ev,start,last,steps⟩ := evenSeq p
  apply shortenTour all hd (n+1) (fun i => if i ≤ n then f i else x)
  refine ⟨by omega,by simp [start,show ¬ n+1 ≤ n by omega],?_⟩
  intro i h
  by_cases g : i = n
  · subst i; simp [last,d,show ¬ n+1 ≤ n by omega]
  simp [show i ≤ n by omega,show i+1 ≤ n by omega,steps i (by omega)]
#print axioms exactCriterion
end Deletion
