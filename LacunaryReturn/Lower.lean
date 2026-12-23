module

public import LacunaryReturn.Threshold

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

variable (G : Growth)

/-- Only the positive part of the sequence is permitted in the finite estimate.
The first test here is at exponent gM. -/
def Live (x : ℝ) (M q : ℕ) (t : ℝ) (r : ℕ) : Prop :=
  ∀ k < r, let y := (q : ℝ) / x ^ (M * G.g ^ (k + 1))
           0 < round y ∧ nearest y ≤ exp (-t)

/-- (RT4) in epsilon form, with H = M log a. The threshold for M may
depend on the ratio, reduced base, dimension, growth bound and tolerance. -/
def FiniteEstimate (p : Base) : Prop :=
  ∀ r : ℕ, ∀ C ε : ℝ, 0 < C → 0 < ε → ∀ᶠ M : ℕ in atTop,
    ∀ (q : ℕ) (t : ℝ), let H := (M : ℝ) * log p.a
                       0 < q → p.a ^ M ∣ q → 0 < t → t ≤ G.c * H →
                       log q ≤ C * H → Live G p.x M q t r →
                       H + r * t ≤ log q + ε * H

theorem growth_gap (r : ℕ) : 1 + G.c * (r : ℝ) ≤ (G.g:ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : 1 ≤ (G.g:ℝ)^r := one_le_pow₀ G.gt_one.le
    have hx := mul_le_mul_of_nonneg_left h G.c_pos.le
    unfold Growth.c at *
    linarith

theorem integerEstimate {a : ℕ} (ha : 1 < a) : FiniteEstimate G (integer a ha) := by
  intro r C ε _ hε
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hp := log_pos ha'
  have grow : Tendsto (fun M : ℕ => ε * ((M : ℝ) * log a)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp).const_mul_atTop hε
  filter_upwards [grow.eventually (eventually_ge_atTop (log 2))] with M hM
  change log 2 ≤ ε * ((M : ℝ) * log a) at hM
  intro q t H hq hd _ ht _ live
  change a ^ M ∣ q at hd
  change (M : ℝ) * log a + r * t ≤ log q + ε * ((M : ℝ) * log a)
  change t ≤ G.c * ((M : ℝ) * log a) at ht
  cases r with
  | zero =>
    have h := log_le_log (show (0:ℝ) < ((a ^ M : ℕ) : ℝ) by positivity)
      (show ((a ^ M : ℕ) : ℝ) ≤ q by exact_mod_cast Nat.le_of_dvd hq hd)
    rw [Nat.cast_pow, log_pow] at h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact h.trans (le_add_of_nonneg_right (by positivity))
  | succ r =>
    rw [integer_x] at live
    let y := (q : ℝ) / (a : ℝ) ^ (M * G.g ^ (r + 1))
    have hz : (1:ℝ) ≤ round y := by
      exact_mod_cast (show (1:ℤ) ≤ round y from (live r (by omega)).1)
    have hy : 1 / 2 ≤ y := by linarith [(abs_le.mp (abs_sub_round y)).1]
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul] at hy
    have h := log_le_log (by positivity) hy
    rw [log_pow, log_mul (by positivity) (by positivity)] at h
    push_cast at h ⊢
    have hg := mul_le_mul_of_nonneg_right (growth_gap G (r+1)) (mul_nonneg (Nat.cast_nonneg M) hp.le)
    push_cast at hg
    nlinarith only [hg, h, hM, mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ r + 1)]

namespace Base
variable {G} {p : Base}

/-- A single threshold suffices for the finitely many prefix lengths needed below. -/
theorem prefix_estimates (he : FiniteEstimate G p) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ j : ℕ, B ≤ scale G p.a j → ∀ r ≤ L + 1, ∀ (q : ℕ) (u : ℝ),
      0 < q → p.a ^ (G.g ^ j) ∣ q → G.c * scale G p.a j ≤ (G.g:ℝ) * u → u ≤ G.c * scale G p.a j →
      Live G p.x (G.g ^ j) q u r → scale G p.a j + r * u ≤ log q + δ / 2 * u := by
  have hc := G.c_pos
  have hg := G.pos
  have all := eventually_all_finset (Finset.range (L+2)) |>.mpr
    (fun r _ => he r (1 + G.c*r) (δ * G.c / (2*G.g)) (by positivity) (by positivity))
  obtain ⟨M₀, hM⟩ := eventually_atTop.mp all
  refine ⟨M₀ * log p.a, fun j hj r hr q u hq hd hlo hhi live => ?_⟩
  have hp : 0 < log p.a := log_pos (by exact_mod_cast p.ha)
  have hu : 0 < u := G.left_pos (scale_pos G p.ha j) hlo
  have hM' : M₀ ≤ G.g ^ j := by
    have hh := le_of_mul_le_mul_right hj hp
    exact_mod_cast hh
  by_cases hs : log q ≤ (1 + G.c * r) * scale G p.a j
  · have h := hM _ hM' r (Finset.mem_range.mpr (by omega)) q u hq hd hu
    simp only [Nat.cast_pow] at h
    apply (h hhi hs live).trans
    apply add_le_add_right
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold scale at hlo
    linarith only [mul_le_mul_of_nonneg_left hlo hδ.le]
  · nlinarith only [not_le.mp hs, mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg r),
      mul_pos hδ hu]

/-- The loss in the finite estimate is paid for by the extra precision.
If a coordinate were in the zero tail, its size would contradict the preceding
prefix estimate. No uniform estimate at a discontinuity is needed. -/
theorem lower {j r : ℕ} {u δ : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (ht : log p.a < (1 + δ) * u) (hlo : G.c * scale G p.a j ≤ (G.g:ℝ) * u)
    (hprev : ∀ k < r, (G.g:ℝ) ^ (j + (k+1)) * log p.x ≤ scale G p.a j + (k + 1 : ℝ) * u)
    (est : ∀ k ≤ r, ∀ q : ℕ, 0 < q → p.a ^ (G.g ^ j) ∣ q → Live G p.x (G.g ^ j) q u k →
      scale G p.a j + k * u ≤ log q + δ / 2 * u)
    {q : ℕ} (hq : Returns G p.x ((1 + δ) * u) q) :
    scale G p.a j + r * u ≤ log q + δ / 2 * u := by
  have hdu := mul_pos hδ hu
  have hd := p.forcedDivisor (j := j) hq ht (by linarith [mul_pos G.pos hdu])
  have h : ∀ k ≤ r, Live G p.x (G.g ^ j) q u k := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      have hk' : k < r := by omega
      have prev := ih hk'.le
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact prev _ h
      let y := coord G p.x q (j + (i+1))
      have hy : exp (-((1+δ)*u)) < y := by
        apply lt_of_not_ge
        intro hb
        have htail := (coord_tail G p.hx hq.1).mp hb
        linarith [hprev i hk', est i hk'.le q hq.1 hd prev]
      have hnear : nearest y ≤ exp (-((1+δ)*u)) := hq.2 _
      have hz : (0:ℝ) < round y := by linarith [(abs_le.mp hnear).2]
      rw [← pow_add]
      exact ⟨by exact_mod_cast hz, hnear.trans (exp_le_exp.mpr (by linarith))⟩
  exact est _ le_rfl q hq.1 hd (h _ le_rfl)

end Base
end LacunaryReturn
