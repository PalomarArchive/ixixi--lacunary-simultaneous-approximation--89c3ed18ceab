module

public import LacunaryReturn.Divisor

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real

private def cell (N : ℕ) (hN : 0 < N) (y : ℝ) : Fin N :=
  ⟨⌊Int.fract y * N⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).2
    (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one y) (show (0:ℝ) < N by positivity))⟩

private theorem same_cell {N : ℕ} {hN : 0 < N} {y z : ℝ}
    (h : cell N hN y = cell N hN z) : nearest (y - z) ≤ 1 / N := by
  have hh : ⌊Int.fract y * N⌋₊ = ⌊Int.fract z * N⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg N : (0:ℝ) ≤ N))
  have h₂ := Nat.floor_le (mul_nonneg (Int.fract_nonneg z) (Nat.cast_nonneg N : (0:ℝ) ≤ N))
  have h₃ := Nat.lt_floor_add_one (Int.fract y * N)
  have h₄ := Nat.lt_floor_add_one (Int.fract z * N)
  rw [hh] at h₁ h₃
  refine (nearest_le _ (⌊y⌋ - ⌊z⌋)).trans ?_
  rw [Int.cast_sub, show y - z - (↑⌊y⌋ - ↑⌊z⌋) = Int.fract y - Int.fract z by
    rw [Int.fract, Int.fract]; ring, le_div_iff₀ (by positivity), ← abs_of_pos
      (by positivity : (0:ℝ) < N), ← abs_mul, abs_le]
  constructor <;> linarith

theorem simultaneous {N r : ℕ} (hN : 0 < N) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ^ r ∧ ∀ i, nearest (n * y i) ≤ 1 / N := by
  let f : Fin (N ^ r + 1) → Fin r → Fin N := fun k i => cell N hN (k.val * y i)
  obtain ⟨k, l, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have go (k l : Fin (N ^ r + 1)) (hlt : k < l) (h : f l = f k) :
      ∃ n : ℕ, 0 < n ∧ n ≤ N ^ r ∧ ∀ i, nearest (n * y i) ≤ 1 / N := by
    refine ⟨l.val - k.val, Nat.sub_pos_of_lt hlt, by omega, fun i => ?_⟩
    rw [Nat.cast_sub (Fin.le_def.mp hlt.le), sub_mul]
    exact same_cell (congrFun h i)
  rcases lt_or_gt_of_ne hne with h | h
  · exact go _ _ h he.symm
  · exact go _ _ h he

/-- Reserve one unit of log precision for rounding the side count. -/
theorem simultaneous_exp {r : ℕ} {u : ℝ} (hu : 1 ≤ u) (y : Fin r → ℝ) :
    ∃ n : ℕ, 0 < n ∧ log n ≤ r * u ∧ ∀ i, nearest (n * y i) ≤ exp (-(u - 1)) := by
  let N := ⌈exp (u - 1)⌉₊
  have hN : exp (u - 1) ≤ N := Nat.le_ceil _
  have hp : 0 < N := by exact_mod_cast (exp_pos _).trans_le hN
  have hub : (N : ℝ) ≤ exp u := by
    calc
      _ ≤ exp (u - 1) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
      _ ≤ exp (u - 1) * exp 1 := by
        have h := add_one_le_exp (u - 1)
        nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (u-1)).le]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  obtain ⟨n, hn, hn', he⟩ := simultaneous hp y
  refine ⟨n, hn, ?_, fun i => (he i).trans ?_⟩
  · rw [log_le_iff_le_exp (by positivity), exp_nat_mul]
    exact (show (n : ℝ) ≤ (N : ℝ)^r by exact_mod_cast hn').trans (by gcongr)
  · rw [exp_neg]
    exact one_div_le_one_div_of_le (exp_pos _) hN |>.trans_eq (one_div _)

namespace Base
variable (p : Base)

/-- Finite upper bound. The hypothesis tests precisely the first unused coordinate. -/
theorem upper {r j : ℕ} {u : ℝ} (hu : 1 ≤ u)
    (htail : scale p.a j + (r + 1 : ℝ) * u ≤ 3 ^ (j + (r+1)) * log p.x) :
    ∃ q : ℕ, Returns p.x (u - 1) q ∧ log q ≤ scale p.a j + r * u := by
  let A := p.a ^ (3 ^ j)
  obtain ⟨n, hn, hn', he⟩ := simultaneous_exp hu
    (fun i : Fin r => coord p.x A (j + (i.val + 1)))
  have ha := p.ha
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < A * n := by positivity
  have hb : log ((A * n : ℕ) : ℝ) ≤ scale p.a j + r * u := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_power]
    exact add_le_add_right hn' _
  refine ⟨A * n, ⟨hq, fun i => ?_⟩, hb⟩
  by_cases hi : i ≤ j
  · rw [p.exact_prefix (j := j) (dvd_mul_right _ n) hi]
    exact (exp_pos _).le
  by_cases hm : i < j + (r + 1)
  · have e := he ⟨i - j - 1, by omega⟩
    change nearest (n * coord p.x A (j + (i - j - 1 + 1))) ≤ _ at e
    rw [show j + (i - j - 1 + 1) = i by omega, coord, ← mul_div_assoc, mul_comm (n : ℝ),
      ← Nat.cast_mul] at e
    exact e
  · have hx : 0 < p.x := by linarith [p.hx]
    refine (nearest_le_self (by unfold coord; positivity)).trans
      ((coord_tail p.hx hq).2 ?_)
    exact le_trans (by linarith : log ((A * n : ℕ) : ℝ) + (u-1) ≤ 3 ^ (j + (r+1)) * log p.x)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hm))
        (log_pos p.hx).le)

end Base
end LacunaryReturn
