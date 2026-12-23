module

public import LacunaryReturn.Basic

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real

/-- A positive reduced rational greater than one, including denominator one. -/
structure Base where
  a : ℕ
  b : ℕ
  hb : 0 < b
  hba : b < a
  cop : a.Coprime b

variable (G : Growth)

namespace Base
variable (p : Base)

def x : ℝ := p.a / (p.b : ℝ)

theorem ha : 1 < p.a := lt_of_le_of_lt p.hb p.hba

theorem hx : 1 < p.x := (one_lt_div (by exact_mod_cast p.hb : (0:ℝ) < p.b)).2
  (by exact_mod_cast p.hba)

theorem formula (q i : ℕ) :
    coord G p.x q i = ((q * p.b ^ (G.g ^ i) : ℕ) : ℝ) / (p.a ^ (G.g ^ i) : ℕ) := by
  simp only [coord, x, div_pow, div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow]

theorem exact_prefix {q j i : ℕ} (hd : p.a ^ (G.g ^ j) ∣ q) (hi : i ≤ j) :
    nearest (coord G p.x q i) = 0 := by
  have h : p.a ^ (G.g ^ i) ∣ q * p.b ^ (G.g ^ i) :=
    dvd_mul_of_dvd_left ((pow_dvd_pow p.a (Nat.pow_le_pow_right G.g_pos hi)).trans hd) _
  obtain ⟨n, hn⟩ := h
  have ha := p.ha
  rw [p.formula G, hn, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  exact nearest_nat _

variable {G} in
private theorem force_step {q i k l : ℕ} {t : ℝ}
    (h : Returns G p.x t q) (hi : G.g ^ i = k + l) (hd : p.a ^ k ∣ q)
    (ht : (l : ℝ) * log p.a < t) : p.a ^ (G.g ^ i) ∣ q := by
  obtain ⟨n, rfl⟩ := hd
  have ha := p.ha
  have he := h.2 i
  rw [p.formula G, hi, pow_add p.a, mul_assoc, Nat.cast_mul, Nat.cast_mul (p.a ^ k),
    mul_div_mul_left _ _ (by positivity)] at he
  have hsmall : exp (-t) < 1 / ((p.a ^ l : ℕ) : ℝ) := by
    rw [exp_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity),
      ← log_lt_iff_lt_exp (by positivity), Nat.cast_pow, log_pow]
    exact ht
  have hdiv := dvd_of_nearest_lt (m := n * p.b ^ (k + l)) (n := p.a ^ l) (by positivity) (he.trans_lt hsmall)
  rw [hi, pow_add]
  exact Nat.mul_dvd_mul_left (p.a ^ k) ((p.cop.pow l (k+l)).dvd_of_dvd_mul_right hdiv)

/-- The first coordinate costs log a. Each subsequent step only costs the
fraction (g-1)/g of the exponent left by the preceding test. -/
theorem forcedDivisor {G : Growth} {q j : ℕ} {t : ℝ} (h : Returns G p.x t q)
    (ht : log p.a < t) (hj : G.c * scale G p.a j < (G.g:ℝ) * t) : p.a ^ (G.g ^ j) ∣ q := by
  induction j with
  | zero =>
    exact p.force_step (k := 0) (l := 1) h (by simp) (by simp) (by simpa)
  | succ j ih =>
    rw [scale_succ] at hj
    have hstep : G.c * scale G p.a j < t := by
      apply lt_of_mul_lt_mul_left _ G.pos.le
      linarith only [hj]
    have hprev := ih (hstep.trans_le (le_mul_of_one_le_left
      ((log_pos (by exact_mod_cast p.ha : 1 < (p.a:ℝ))).trans ht).le G.gt_one.le))
    refine p.force_step (k := G.g ^ j) (l := (G.g - 1) * G.g ^ j) h ?_ hprev ?_
    · rw [pow_succ, mul_comm, ← one_add_mul, Nat.add_sub_of_le (show 1 ≤ G.g from G.g_pos)]
    · rw [Nat.cast_mul, Nat.cast_sub G.g_pos, Nat.cast_one, Nat.cast_pow, mul_assoc]
      exact hstep

end Base

def integer (a : ℕ) (ha : 1 < a) : Base := ⟨a, 1, by decide, ha, Nat.coprime_one_right a⟩

@[simp] theorem integer_x (a : ℕ) (ha : 1 < a) : (integer a ha).x = a := by
  simp [Base.x, integer]

theorem integerReturnTime {a j : ℕ} {t : ℝ} (ha : 1 < a) (ht : log a < t)
    (hlo : G.c * scale G a j < (G.g:ℝ) * t) (hhi : t ≤ G.c * scale G a j) :
    returnTime G a t = a ^ (G.g ^ j) := by
  have h : Returns G a t (a ^ (G.g ^ j)) := by
    refine ⟨by positivity, fun i => ?_⟩
    rcases le_or_gt i j with hij | hij
    · have h := (integer a ha).exact_prefix G (j := j) (dvd_refl _) hij
      rw [integer_x] at h
      exact (show nearest (coord G a (a ^ (G.g ^ j)) i) = 0 from h).le.trans (exp_pos _).le
    · have hx : 1 < (a : ℝ) := by exact_mod_cast ha
      refine (nearest_le_self (by unfold coord; positivity)).trans
        ((coord_tail G hx (by positivity)).2 ?_)
      rw [log_power]
      calc
        _ ≤ scale G a (j + 1) := by rw [scale_succ]; unfold Growth.c at hhi; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ G.gt_one.le hij) (log_pos hx).le
  have hmin := returns_min h
  have hrat : Returns G (integer a ha).x t (returnTime G a t) := by simpa
  exact le_antisymm (returnTime_le h) (Nat.le_of_dvd hmin.1
    ((integer a ha).forcedDivisor (j := j) hrat ht hlo))

end LacunaryReturn
