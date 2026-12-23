module

public import LacunaryReturn.Places

@[expose] public section
noncomputable section
namespace LacunaryReturn.Base
open Real Finset

variable (p : Base) (G : Growth)

/-- The rational point used in the subspace argument. -/
def point (M q : ℕ) (i : ℕ) : ℚ :=
  if i = 0 then q else
    (round ((q:ℝ) / p.x ^ (M * G.g ^ i)) : ℚ) * ((p.a:ℚ) / p.b) ^ (M * G.g ^ i)

@[simp] theorem point_zero (M q : ℕ) : p.point G M q 0 = q := by simp [point]

variable {G} in
theorem point_nonzero {M q r : ℕ} {t : ℝ} (hq : 0 < q) (h : Live G p.x M q t r)
    (i : ℕ) (hi : i ≤ r) : p.point G M q i ≠ 0 := by
  have ha := p.ha
  have hb := p.hb
  cases i with
  | zero => simp [hq.ne']
  | succ i =>
    have hz := (h i (by omega)).1
    rw [point, ite_eq_right (by omega)]
    positivity

theorem denominator (M q r i : ℕ) (hi : i ≤ r) :
    ∃ w : ℤ, p.point G M q i * (p.b : ℚ) ^ (M * G.g ^ r) = w := by
  by_cases h : i = 0
  · exact ⟨(q:ℤ) * p.b ^ (M * G.g ^ r), by simp [h]⟩
  have hb := p.hb
  have hg := G.g_pos
  have hle : M * G.g ^ i ≤ M * G.g ^ r := by gcongr
  refine ⟨round ((q:ℝ) / p.x ^ (M * G.g ^ i)) * (p.a:ℤ) ^ (M * G.g ^ i) *
    (p.b:ℤ) ^ (M * G.g ^ r - M * G.g ^ i), ?_⟩
  rw [point, ite_eq_right h, div_pow, ← mul_div_assoc, mul_comm _ ((p.b:ℚ) ^ (M * G.g ^ r)),
    ← mul_div_assoc]
  push_cast
  rw [pow_sub₀ _ (by positivity) hle]
  ring

variable {G} in
theorem point_size {M q r : ℕ} {t : ℝ} (h : Live G p.x M q t r)
    (i : ℕ) (hi : i ≤ r) : |(p.point G M q i : ℝ)| ≤ 2 * q := by
  cases i with
  | zero => simp; linarith
  | succ i =>
    let d := M * G.g ^ (i+1)
    let y := (q:ℝ) / p.x ^ d
    have hz : (1:ℝ) ≤ round y := by
      exact_mod_cast (show (1:ℤ) ≤ round y from (h i (by omega)).1)
    have hx : 0 < p.x := by linarith [p.hx]
    have hh : (round y : ℝ) ≤ 2 * y := by linarith [(abs_le.mp (abs_sub_round y)).1]
    rw [point, ite_eq_right (by omega)]
    push_cast
    change |(round y : ℝ) * p.x ^ d| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    unfold y at hh
    rw [← mul_div_assoc] at hh
    exact (le_div_iff₀ (by positivity)).mp hh

theorem exponent_eq (M i : ℕ) :
    exp ((G.g:ℝ) ^ i * ((M:ℝ) * log p.a)) = (p.a:ℝ) ^ (M * G.g ^ i) := by
  rw [show (G.g:ℝ)^i * ((M:ℝ) * log p.a) = ((M * G.g ^ i : ℕ) : ℝ) * log p.a by
    push_cast; ring, exp_nat_mul, exp_log (by exact_mod_cast (by have := p.ha; omega : 0 < p.a))]

theorem numerator_bound {M q : ℕ} (hd : p.a ^ M ∣ q) (i : ℕ) :
    places p.a (p.point G M q i) ≤ exp (-((G.g:ℝ) ^ i * ((M:ℝ) * log p.a))) := by
  have ha : 0 < p.a := by have := p.ha; omega
  rw [exp_neg, exponent_eq]
  by_cases hi : i = 0
  · obtain ⟨n,rfl⟩ := hd
    rw [hi, point_zero, Nat.cast_mul, places_mul, Nat.cast_pow, places_pow, places_self ha,
      pow_zero, mul_one, inv_pow]
    exact mul_le_of_le_one_right (by positivity) (by simpa using places_int p.a n)
  · rw [point, ite_eq_right hi, places_mul, places_pow, places_div, places_self ha,
      places_coprime p.cop, div_one, inv_pow]
    exact mul_le_of_le_one_left (by positivity) (places_int _ _)

variable {G} in
theorem error_bound {M q r : ℕ} {t : ℝ} (h : Live G p.x M q t r)
    {i : ℕ} (hi : i ≤ r) (hi' : i ≠ 0) :
    |(p.point G M q i : ℝ) - (p.point G M q 0 : ℝ)| * places p.b (p.point G M q i) ≤
      exp ((G.g:ℝ) ^ i * ((M:ℝ) * log p.a) - t) := by
  have hb := p.hb
  have hx : 0 < p.x := by linarith [p.hx]
  let d := M * G.g ^ i
  let y := (q:ℝ) / p.x ^ d
  have he : nearest y ≤ exp (-t) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
    exact (h k (by omega)).2
  have h₁ : |(p.point G M q i : ℝ) - (p.point G M q 0 : ℝ)| ≤ exp (-t) * p.x ^ d := by
    rw [point_zero, point, ite_eq_right hi']
    push_cast
    change |(round y : ℝ) * p.x ^ d - q| ≤ _
    rw [abs_sub_comm, show (q:ℝ) - round y * p.x ^ d = (y - round y) * p.x ^ d by
      rw [sub_mul, show y * p.x ^ d = q from div_mul_cancel₀ _ (by positivity)],
      abs_mul, abs_of_pos (by positivity : 0 < p.x ^ d)]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have h₂ : places p.b (p.point G M q i) ≤ (p.b:ℝ) ^ d := by
    rw [point, ite_eq_right hi', places_mul, places_pow, places_div, places_coprime p.cop.symm,
      places_self hb, one_div, inv_inv]
    exact mul_le_of_le_one_left (by positivity) (places_int _ _)
  refine (mul_le_mul h₁ h₂ (places_nonneg _ _) (by positivity)).trans_eq ?_
  rw [mul_assoc, x, div_pow, div_mul_cancel₀ _ (by positivity), sub_eq_add_neg, exp_add,
    exponent_eq, mul_comm]
end LacunaryReturn.Base
