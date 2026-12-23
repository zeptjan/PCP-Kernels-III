import Std
/- Local response of one dynamic H3 block. Vertices a,b,c,d,z,target are 0,...,5.
   The seven mask bits in order are ab B, bc B, bc G, bz G, ca B, cd G, db G.
   q is true exactly when the blue exit leads to a selected external target.
   Step labels 1,2,3 represent blue, green and both. Label 0 means no arc.
   Fuel 5 suffices for any simple path in a six-vertex directed graph. -/
namespace Response

def arrows (m : Nat) (q : Bool) (v : Nat) : List (Nat × Nat) :=
  match v with
  | 0 => [(1, m % 2)]
  | 1 => [(2, m / 2 % 4), (4, 2 * (m / 8 % 2))]
  | 2 => [(0, m / 16 % 2), (3, 2 * (m / 32 % 2))]
  | 3 => [(1, 2 * (m / 64 % 2)), (5, if q then 1 else 0)]
  | _ => []

def search (m : Nat) (q : Bool) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, x, seen, prev => (arrows m q x).foldl (fun r e =>
    if e.2 == 0 || seen.testBit e.1 || (prev == 1 && e.2 == 2) then r
    else
      let bit := 1 <<< e.1
      r ||| bit ||| search m q n e.1 (seen ||| bit) e.2) 0

-- A bitset of the feasible outputs. Bit zero means false, bit one means true.
def outputs (m : Nat) (q : Bool) : Nat :=
  let vs := [0,1,2,3]
  let rs := vs.map fun v => (v,search m q 5 v (1 <<< v) 0)
  let fromC := 4 ||| search m q 5 2 4 1
  (List.range 16).foldl (fun acc k =>
    if rs.all (fun r => k.testBit r.1 != ((r.2 &&& (k ||| 48)) != 0)) then
      acc ||| (if fromC &&& k == 0 then 1 else 2)
    else acc) 0

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
theorem intact : outputs 127 false = 2 ∧ outputs 127 true = 1 := by decide
theorem damaged : (List.range 127).all (fun m =>
    (outputs m false &&& outputs m true) != 0) = true := by decide
#print axioms intact
#print axioms damaged
end Response

namespace Response
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
def shape (m : Nat) : Nat := 4 * outputs m false + outputs m true
def census := (List.range 128).map shape
-- 10 = (2,2), 5 = (1,1), 13 = (3,1), 9 = (2,1).
theorem frequencies : (census.count 10, census.count 5, census.count 13, census.count 9)
    = (92,28,7,1) := by decide

-- Each block is a relation from the successor signal to its own signal.
abbrev Rel := Bool → Bool → Prop
def follow : List Rel → Bool → Bool → Prop
  | [], x, y => x = y
  | r::rs, x, y => ∃ u, r x u ∧ follow rs u y

theorem traverse (rs : List Rel) (h : ∀ r ∈ rs, ∀ x, ∃ y, r x y)
    (x : Bool) : ∃ y, follow rs x y := by
  induction rs generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons r rs ih =>
    obtain ⟨u, hu⟩ := h r (by simp) x
    obtain ⟨y, hy⟩ := ih (fun s hs => h s (by simp [hs])) u
    exact ⟨y,u,hu,hy⟩

-- Start with the defective block, followed by predecessors in reverse cycle order.
theorem closeCycle (r : Rel) (rs : List Rel)
    (pin : ∃ b, ∀ x, r x b) (total : ∀ s ∈ rs, ∀ x, ∃ y, s x y) :
    ∃ x, follow (r::rs) x x := by
  obtain ⟨b, hb⟩ := pin
  obtain ⟨x,hx⟩ := traverse rs total b
  exact ⟨x,b,hb x,hx⟩

#print axioms frequencies
#print axioms closeCycle
end Response
