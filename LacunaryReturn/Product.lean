module

public import LacunaryReturn.Coordinates

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Finset

variable {G : Growth}

private theorem sum_cost {r i m : ℕ} {s : Finset ℕ} {H t : ℝ} (hs : s ⊆ range (r+1))
    (h0 : 0 ∈ s) (hi : i ∈ s) (hH : 0 ≤ H) (ht : t ≤ G.c*H)
    (hg : (G.g:ℝ)^i + G.c * (r + 1 - (s.card : ℝ)) ≤ (G.g:ℝ)^m) :
    (∑ k ∈ s.erase 0, ((G.g:ℝ)^k * H - t)) +
      (∑ k ∈ s, -((G.g:ℝ)^(if k = i then m else k) * H)) ≤ -H - r*t := by
  have hcard := card_le_card hs
  rw [card_range] at hcard
  have hmiss : (0:ℝ) ≤ r + 1 - (s.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast hcard)
  have hpos := card_pos.mpr (show s.Nonempty from ⟨0,h0⟩)
  have he : (∑ k ∈ s, (G.g:ℝ)^(if k = i then m else k) * H) =
      (∑ k ∈ s, (G.g:ℝ)^k * H) - (G.g:ℝ)^i * H + (G.g:ℝ)^m * H := by
    rw [← sum_erase_add _ _ hi, ← sum_erase_eq_sub hi, ite_eq_left rfl]
    exact congrArg (· + (G.g:ℝ)^m * H)
      (sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1])
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem h0,
    Nat.cast_sub hpos, Nat.cast_one, sum_erase_eq_sub h0, pow_zero, sum_neg_distrib, he]
  linarith only [mul_le_mul_of_nonneg_right hg hH, mul_le_mul_of_nonneg_left ht hmiss]

/-- (RT5). One exchange at the prime factors of a absorbs the losses at
infinity, even if some of the real differences vanish. -/
theorem Base.product_bound (p : Base) {M q r i m : ℕ} {s : Finset ℕ} {t : ℝ}
    {c : ℕ → ℚ} (hq : 0 < q) (hd : p.a ^ M ∣ q)
    (ht : t ≤ G.c * ((M:ℝ) * log p.a)) (live : Live G p.x M q t r)
    (hs : s ⊆ range (r+1)) (h0 : 0 ∈ s) (hi : i ∈ s)
    (he : form s c (p.point G M q) = p.point G M q m)
    (hg : (G.g:ℝ)^i + G.c * (r + 1 - (s.card : ℝ)) ≤ (G.g:ℝ)^m) :
    localProduct p.a p.b s i c (p.point G M q) ≤ exp (log q - M * log p.a - r * t) := by
  let H := (M:ℝ) * log p.a
  let z := p.point G M q
  have hH : 0 ≤ H := mul_nonneg (by positivity) (log_pos (by exact_mod_cast p.ha)).le
  have hz : |(z 0 : ℝ)| * places p.b (z 0) ≤ exp (log q) := by
    simp only [z, point_zero, Rat.cast_natCast, Nat.abs_cast, exp_log (by positivity : 0 < (q:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (by simpa using places_int p.b q)
  have hb : (∏ k ∈ s.erase 0, (|(z k : ℝ) - (z 0 : ℝ)| * places p.b (z k))) ≤
      exp (∑ k ∈ s.erase 0, ((G.g:ℝ)^k * H - t)) := by
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) (places_nonneg _ _))
      fun k hk => p.error_bound live (Nat.le_of_lt_succ (mem_range.mp (hs (mem_erase.mp hk).2)))
        (mem_erase.mp hk).1
  have ha : (∏ k ∈ s, places p.a (if k = i then form s c z else z k)) ≤
      exp (∑ k ∈ s, -((G.g:ℝ)^(if k = i then m else k) * H)) := by
    rw [exp_sum]
    refine prod_le_prod₀ (fun _ _ => places_nonneg _ _) fun k hk => ?_
    split
    · rw [show form s c z = z m from he]
      exact p.numerator_bound G hd _
    · exact p.numerator_bound G hd _
  refine (mul_le_mul (mul_le_mul hz hb (prod_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (places_nonneg _ _)) (exp_pos _).le) ha
    (prod_nonneg fun _ _ => places_nonneg _ _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  change _ ≤ log q - H - r * t
  linarith only [sum_cost hs h0 hi hH ht hg]

end LacunaryReturn
