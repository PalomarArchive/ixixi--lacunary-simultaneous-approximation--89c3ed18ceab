module

public import LacunaryReturn.Limits

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

variable (G : Growth)

theorem error_bounds {x : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    0 < error G x q ∧ error G x q ≤ 1 / 2 := by
  have hx' : 0 < x := by linarith
  have h : BddAbove (Set.range fun i => nearest (coord G x q i)) :=
    ⟨1/2, by rintro _ ⟨i,rfl⟩; exact (nearest_bounds _).2⟩
  refine ⟨?_, ciSup_le fun _ => (nearest_bounds _).2⟩
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((log q + log 3) / log x) G.gt_one
  have hy : 0 < coord G x q i := by unfold coord; positivity
  have hy' := (coord_tail G hx hq (i := i) (t := log 3)).2 ((div_lt_iff₀ (log_pos hx)).mp hi).le
  rw [exp_neg, exp_log (by norm_num)] at hy'
  have hz : round (coord G x q i) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  apply lt_of_lt_of_le _ (le_ciSup h i)
  simp [nearest, hz, hy.ne']

/-- The supremum is attained. After the first sufficiently small coordinate
all the remaining distances are bounded by its distance to zero. -/
theorem error_max {x : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    ∃ i : ℕ, 0 < error G x q ∧ error G x q = nearest (coord G x q i) := by
  have hx' : 0 < x := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((log q + log 3) / log x) G.gt_one
  have hy : 0 < coord G x q n := by unfold coord; positivity
  have hy' := (coord_tail G hx hq (i := n) (t := log 3)).2 ((div_lt_iff₀ (log_pos hx)).mp hn).le
  rw [exp_neg, exp_log (by norm_num)] at hy'
  have hz : round (coord G x q n) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i, hi, hm⟩ := (Finset.range (n+1)).exists_max_image
    (fun j => nearest (coord G x q j)) ⟨n, Finset.mem_range.mpr (by omega)⟩
  have h : BddAbove (Set.range fun j => nearest (coord G x q j)) :=
    ⟨1/2, by rintro _ ⟨j,rfl⟩; exact (nearest_bounds _).2⟩
  refine ⟨i,(error_bounds G hx hq).1,le_antisymm (ciSup_le fun j => ?_) (le_ciSup h i)⟩
  rcases le_or_gt j n with hj | hj
  · exact hm j (Finset.mem_range.mpr (by omega))
  · apply le_trans _ (hm n (Finset.mem_range.mpr (by omega)))
    rw [show nearest (coord G x q n) = coord G x q n by simp [nearest,hz,hy.le]]
    apply (nearest_le_self (by unfold coord; positivity)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hx.le (Nat.pow_le_pow_right G.g_pos hj.le))

def bestError (x : ℝ) (Q : ℕ) : ℝ := sInf (error G x '' Set.Icc 1 Q)

theorem best_spec (x : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q, 0 < q ∧ q ≤ Q ∧ bestError G x Q = error G x q ∧
      ∀ n, 0 < n → n ≤ Q → error G x q ≤ error G x n := by
  obtain ⟨q,hq,h⟩ := (Finset.Icc 1 Q).exists_min_image (error G x)
    ⟨Q, Finset.mem_Icc.mpr ⟨hQ, le_rfl⟩⟩
  have hq' := Finset.mem_Icc.mp hq
  have hm : IsLeast (error G x '' Set.Icc 1 Q) (error G x q) :=
    ⟨⟨q,hq',rfl⟩, by rintro _ ⟨n,hn,rfl⟩; exact h _ (Finset.mem_Icc.mpr hn)⟩
  exact ⟨q,hq'.1,hq'.2,hm.csInf_eq,fun n hn hn' => h n (Finset.mem_Icc.mpr ⟨hn,hn'⟩)⟩

def ordinary (x : ℝ) (q : ℕ) : ℝ := -log (error G x q) / log q

def uniformRate (x : ℝ) (Q : ℕ) : ℝ := -log (bestError G x Q) / log Q

theorem score_iff {x t : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    t ≤ -log (error G x q) ↔ Returns G x t q := by
  rw [le_neg, log_le_iff_le_exp (error_bounds G hx hq).1, returns_iff, and_iff_right hq]

namespace Base
variable (p : Base)

theorem best_iff {Q : ℕ} (hQ : 0 < Q) {t : ℝ} :
    t ≤ -log (bestError G p.x Q) ↔ returnTime G p.x t ≤ Q := by
  obtain ⟨q,hq,hq',h,hmin⟩ := best_spec G p.x hQ
  rw [h, score_iff G p.hx hq]
  constructor
  · exact fun e => (returnTime_le e).trans hq'
  · intro he
    obtain ⟨hr,hr'⟩ := returns_iff.mp (p.returns G t)
    exact returns_iff.mpr ⟨hq, (hmin _ hr he).trans hr'⟩

theorem return_tendsto : Tendsto (returnTime G p.x) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_gt_atTop (-log (bestError G p.x (N+1)))] with t ht
  have := not_le.mp (mt (p.best_iff G (Nat.succ_pos N) (t := t)).mpr (not_le.mpr ht))
  omega

theorem future_ordinary {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ t : ℝ in atTop, 1 / b < rate G p.x t) :
    ∀ᶠ q : ℕ in atTop, ordinary G p.x q ≤ b := by
  have htop : Tendsto (fun q : ℕ => b * log q) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [htop.eventually h, eventually_gt_atTop (1:ℕ)] with q he hq
  have hp : 0 < (q:ℝ) := by positivity
  have hl := log_pos (show 1 < (q:ℝ) by exact_mod_cast hq)
  apply (div_le_iff₀ hl).2
  apply le_of_not_gt
  intro hg
  have hr := returnTime_le ((score_iff G p.hx (by omega : 0 < q)).mp hg.le)
  have hle := log_le_log (show (0:ℝ) < returnTime G p.x (b*log q) by
    exact_mod_cast (p.returns G _).1) (show (returnTime G p.x (b*log q) : ℝ) ≤ q by exact_mod_cast hr)
  exact (not_le.mpr he) ((div_le_div_iff₀ (by positivity : 0 < b * log q) hb).2
    (by nlinarith [mul_le_mul_of_nonneg_right hle hb.le]))

theorem future_uniform {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ t : ℝ in atTop, rate G p.x t ≤ 1 / b) :
    ∀ᶠ Q : ℕ in atTop, b ≤ uniformRate G p.x Q := by
  have htop : Tendsto (fun q : ℕ => b * log q) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [htop.eventually h, eventually_gt_atTop (1:ℕ)] with Q he hQ
  have hl := log_pos (show 1 < (Q:ℝ) by exact_mod_cast hQ)
  rw [uniformRate, le_div_iff₀ hl, p.best_iff G (by omega : 0 < Q)]
  have hr : (0:ℝ) < returnTime G p.x (b * log Q) := by exact_mod_cast (p.returns G _).1
  have hle := (div_le_div_iff₀ (by positivity : 0 < b * log Q) hb).mp he
  have hlt : log (returnTime G p.x (b * log Q)) ≤ log Q := by
    apply le_of_mul_le_mul_right _ hb
    linarith
  exact_mod_cast (log_le_log_iff hr (by positivity)).mp hlt

theorem often_ordinary {b : ℝ} (hb : 0 < b)
    (h : ∃ᶠ t : ℝ in atTop, rate G p.x t ≤ 1 / b) :
    ∃ᶠ q : ℕ in atTop, b ≤ ordinary G p.x q := by
  apply (p.return_tendsto G).frequently
  exact ((h.and_eventually (eventually_gt_atTop 0)).and_eventually
    ((p.return_tendsto G).eventually (eventually_gt_atTop 1))).mono fun t ⟨⟨he,ht⟩,hq⟩ => by
      rw [ordinary, le_div_iff₀ (log_pos (by exact_mod_cast hq))]
      have hs := (score_iff G p.hx (p.returns G t).1).mpr (p.returns G t)
      linarith [(div_le_div_iff₀ ht hb).mp he]

theorem often_uniform {b c : ℝ} (hb : 0 < b) (hc : 1 / b < c)
    (h : ∃ᶠ t : ℝ in atTop, c ≤ rate G p.x t) :
    ∃ᶠ Q : ℕ in atTop, uniformRate G p.x Q ≤ b := by
  rw [frequently_atTop]
  intro N
  obtain ⟨t,⟨⟨he,ht⟩,hbig⟩,hR⟩ := (((h.and_eventually (eventually_gt_atTop 0)).and_eventually
    (eventually_ge_atTop (log 2 / (c - 1/b)))).and_eventually
      ((p.return_tendsto G).eventually (eventually_ge_atTop (N+3)))).exists
  let Q := returnTime G p.x t - 1
  have hQ : 1 < Q := by unfold Q; omega
  have hQ' : 0 < Q := by omega
  have hlt : Q < returnTime G p.x t := by unfold Q; omega
  have hR' : returnTime G p.x t ≤ Q * 2 := by unfold Q; omega
  have hlog := log_le_log (show (0:ℝ) < returnTime G p.x t by exact_mod_cast (p.returns G t).1)
    (show (returnTime G p.x t : ℝ) ≤ ((Q*2 : ℕ) : ℝ) by exact_mod_cast hR')
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by norm_num)] at hlog
  have hs : -log (bestError G p.x Q) < t := lt_of_not_ge fun h' =>
    hlt.not_ge ((p.best_iff G hQ').mp h')
  have hh : t / b ≤ log Q := by
    rw [div_eq_mul_one_div]
    linarith [(le_div_iff₀ ht).mp he, (div_le_iff₀ (sub_pos.mpr hc)).mp hbig]
  refine ⟨Q, by unfold Q; omega, (div_le_iff₀ (log_pos (by exact_mod_cast hQ))).2 ?_⟩
  exact hs.le.trans ((div_le_iff₀' hb).mp hh)

end Base
end LacunaryReturn
