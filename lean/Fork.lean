import F1
/- The fork pattern. Red (0) precedes any colour. Blue (1) and green (2)
   can continue only in their own colour. No digons or multiple arcs. -/
namespace Fork
open Stretch
inductive V where
  | x | y | z | p | q | r | t
  deriving DecidableEq, Repr
open V
inductive E : Graph V where
  | xy : E x y 0
  | yz : E y z 0
  | zx : E z x 0
  | xp : E x p 1
  | yq : E y q 2
  | pr : E p r 2
  | qt : E q t 1
  | ry : E r y 1
  | rz : E r z 1
  | tx : E t x 2

def vs := [x,y,z,p,q,r,t]
def arcs : List (V × V × Nat) :=
  [(x,y,0),(y,z,0),(z,x,0),(x,p,1),(y,q,2),(p,r,2),(q,t,1),(r,y,1),(r,z,1),(t,x,2)]

theorem shape : (vs.length = 7 ∧ ∀ i, i ∈ vs) ∧
    (arcs.length = 10 ∧ ∀ i j c, E i j c ↔ (i,j,c) ∈ arcs) ∧
    (∀ i j c, E i j c → c < 3 ∧ ¬ ∃ d, E j i d) ∧
    (∀ i j c d, E i j c → E i j d → c = d) ∧
    (∀ i, ∃ l : List V, l.length ≤ 2 ∧ ∀ j c, E i j c → j ∈ l) := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,?_,?_,?_⟩
  · intro i; cases i <;> decide
  · intro i j c
    constructor
    · intro e; cases e <;> decide
    · simp only [arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
              ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> constructor
  · intro i j c e
    constructor
    · cases e <;> decide
    · rintro ⟨d,g⟩; cases e <;> cases g
  · intro i j c d e f; cases e <;> cases f <;> rfl
  · intro i
    refine ⟨match i with
      | x => [y,p] | y => [z,q] | z => [x] | p => [r]
      | q => [t] | r => [y,z] | t => [x], ?_, ?_⟩
    · cases i <;> decide
    · intro j c e; cases e <;> decide

structure Rules (H : Rule) : Prop where
  rr : H 0 0
  rb : H 0 1
  rg : H 0 2
  br : ¬ H 1 0
  bg : ¬ H 1 2
  gr : ¬ H 2 0
  gb : ¬ H 2 1

variable {H : Rule} {K : V → Prop}
theorem one {i j : V} {c} (e : E i j c) : Reach E H i j := by
  have h : i ≠ j := by cases e <;> decide
  exact ⟨[i],_,.step e trivial .nil,by simp,by simp [h]⟩

-- An arrival via a nonred arc cannot continue anywhere in this graph.
theorem stop (h : Rules H) {i j k : V} {c xs o}
    (e : E i j c) (ne : c ≠ 0) (g : Run E H (some c) j xs k o) : k = j := by
  cases g with
  | nil => rfl
  | step f ok _ =>
    cases e <;> cases f <;> simp [OK,h.br,h.bg,h.gr,h.gb] at *

def tri (i : V) := i = x ∨ i = y ∨ i = z

theorem inside (h : Rules H) {i j xs a b}
    (g : Run E H a i xs j b) (hi : tri i) : tri j ∨ j = p ∨ j = q := by
  induction g with
  | nil => exact .inl hi
  | step e _ g ih =>
    cases e with
    | xy => exact ih (by simp [tri])
    | yz => exact ih (by simp [tri])
    | zx => exact ih (by simp [tri])
    | xp => exact .inr (.inl (stop h .xp (by decide) g))
    | yq => exact .inr (.inr (stop h .yq (by decide) g))
    | _ => simp [tri] at hi

theorem outside (h : Rules H) {i j} (hi : ¬ tri i) (g : Reach E H i j) :
    ∃ c, E i j c := by
  obtain ⟨_,_,r0,n,_⟩ := g
  cases r0 with
  | nil => contradiction
  | step e _ g =>
    have ne : _ := stop h e (by cases e <;> simp [tri] at *) g
    rw [ne]; exact ⟨_,e⟩

theorem obstruction (h : Rules H) (k : Kernel E H K) : False := by
  have nx : ¬ K x := by
    intro a
    have nq : ¬ K q := fun b => k.independent x q a b
      ⟨[x,y],_,.step .xy trivial (.step .yq h.rg .nil),by decide,by decide⟩
    obtain ⟨j,g,w⟩ := k.absorbs q nq
    obtain ⟨_,e⟩ := outside h (by simp [tri]) w
    cases e
    exact k.independent t x g a (one .tx)
  have npR : ¬ K p → K r := by
    intro a
    obtain ⟨j,g,w⟩ := k.absorbs p a
    obtain ⟨_,e⟩ := outside h (by simp [tri]) w
    cases e; exact g
  have ny : ¬ K y := by
    intro a
    have np : ¬ K p := fun b => k.independent y p a b
      ⟨[y,z,x],_,.step .yz trivial (.step .zx h.rr (.step .xp h.rb .nil)),by decide,by decide⟩
    exact k.independent r y (npR np) a (one .ry)
  have nz : ¬ K z := by
    intro a
    have np : ¬ K p := fun b => k.independent z p a b
      ⟨[z,x],_,.step .zx trivial (.step .xp h.rb .nil),by decide,by decide⟩
    exact k.independent r z (npR np) a (one .rz)
  have forced (i : V) (h0 : ¬ tri i) (all : ∀ j c, E i j c → tri j) : K i := by
    apply Classical.byContradiction
    intro a
    obtain ⟨j,g,w⟩ := k.absorbs i a
    obtain ⟨c,e⟩ := outside h h0 w
    rcases all j c e with rfl|rfl|rfl
    · exact nx g
    · exact ny g
    · exact nz g
  have kr := forced r (by simp [tri]) (by intro j c e; cases e <;> simp [tri])
  have kt := forced t (by simp [tri]) (by intro j c e; cases e <;> simp [tri])
  obtain ⟨j,g,_,_,u,_,_⟩ := k.absorbs x nx
  rcases inside h u (by simp [tri]) with (rfl|rfl|rfl)|rfl|rfl
  · exact nx g
  · exact ny g
  · exact nz g
  · exact k.independent p r g kr (one .pr)
  · exact k.independent q t g kt (one .qt)

#print axioms shape
#print axioms obstruction
end Fork
