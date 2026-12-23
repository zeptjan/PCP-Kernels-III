import Survival
namespace Deletion
open Dynamic Simulation
variable {n : Nat}

def nxt (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
def ring (i j : Fin n) := j = nxt i

theorem ringFree (hn : 3 ≤ n) : Loopless (@ring n) := by
  intro i
  unfold ring nxt
  split <;> intro eq <;> have a := congrArg Fin.val eq <;> simp only at a <;> omega

theorem incNoOdd {X : Type} {R : X → X → Prop} (f : X → Nat)
    (inc : ∀ i j, R i j → f i < f j) : NoOdd R := by
  intro x y h d
  have le : f x ≤ f y := by
    clear d
    induction h with
    | nil => exact Nat.le_refl _
    | pair u v _ ih => exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (inc _ _ u) (inc _ _ v))) ih
  exact Nat.not_lt_of_le le (inc y x d)

theorem properRing (hn : 3 ≤ n) (m : Fin n → M) (D : Fin n → Fin n → Prop)
    (sub : ∀ i j, D i j → ring i j)
    (cut : ∃ i, m i ≠ 127 ∨ ¬ D i (nxt i)) :
    ∃ K, DK (G m D) H3 K := by
  obtain ⟨c,cut⟩ := cut
  apply survives m (fun i e => ringFree hn i (sub _ _ e)) (List.finRange n) (by simp)
  apply incNoOdd (fun i => if i.val ≤ c.val then n + i.val else i.val)
  intro i j e
  have s := sub _ _ e.2.2
  unfold ring at s
  have ne : i ≠ c := by
    intro h
    subst i
    exact cut.elim (fun b => b e.1) (fun b => b (s ▸ e.2.2))
  subst j
  unfold nxt
  have diff : i.val ≠ c.val := fun eq => ne (Fin.ext eq)
  by_cases p : i.val+1 < n
  · simp only [dif_pos p]; split <;> split <;> omega
  · simp only [dif_neg p]; split <;> split <;> omega

theorem oddRing (hn : 3 ≤ n) (odd : n % 2 = 1) :
    ¬ ∃ K, DK (G (fun _ => 127) (@ring n)) H3 K := by
  intro bad
  obtain ⟨t,h⟩ := (global _ _ (ringFree hn)).mp bad
  have alt (i : Fin n) : t i ↔ ¬ t (nxt i) := by
    have a := (intactIff _ _).mp (h i)
    simpa [ring] using a
  let z : Fin n := ⟨0,by omega⟩
  have par (k : Nat) (hk : k < n) : t ⟨k,hk⟩ ↔ (k%2 = 0 ↔ t z) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have lk : k < n := by omega
      have a := alt ⟨k,lk⟩
      have eq : nxt (⟨k,lk⟩ : Fin n) = ⟨k+1,hk⟩ := by simp [nxt,hk]
      rw [eq] at a
      have b := ih lk
      by_cases u : k % 2 = 0
      · have v : (k+1)%2 ≠ 0 := by omega
        simp [u,v] at b ⊢
        grind
      · have v : (k+1)%2 = 0 := by omega
        simp [u,v] at b ⊢
        grind
  have last : n-1 < n := by omega
  have eq : nxt (⟨n-1,last⟩ : Fin n) = z := by
    unfold nxt z
    simp [show ¬ n-1+1 < n by omega]
  have ev : (n-1)%2 = 0 := by omega
  have a := alt ⟨n-1,last⟩
  rw [eq] at a
  have b := par (n-1) last
  simp [ev] at b
  grind
#print axioms properRing
#print axioms oddRing
end Deletion
