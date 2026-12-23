module

public import LacunaryReturn.Limits

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter

theorem error_bounds {x : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    0 < error x q ∧ error x q ≤ 1 / 2 := by
  have hx' : 0 < x := by linarith
  have h : BddAbove (Set.range fun i => nearest (coord x q i)) :=
    ⟨1/2, by rintro _ ⟨i,rfl⟩; exact (nearest_bounds _).2⟩
  refine ⟨?_, ciSup_le fun _ => (nearest_bounds _).2⟩
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((log q + log 3) / log x) (by norm_num : (1:ℝ) < 3)
  have hy : 0 < coord x q i := by unfold coord; positivity
  have hy' := (coord_tail hx hq (i := i) (t := log 3)).2 ((div_lt_iff₀ (log_pos hx)).mp hi).le
  rw [exp_neg, exp_log (by norm_num)] at hy'
  have hz : round (coord x q i) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  apply lt_of_lt_of_le _ (le_ciSup h i)
  simp [nearest, hz, hy.ne']

def bestError (x : ℝ) (Q : ℕ) : ℝ := sInf (error x '' Set.Icc 1 Q)

theorem best_spec (x : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q, 0 < q ∧ q ≤ Q ∧ bestError x Q = error x q ∧
      ∀ n, 0 < n → n ≤ Q → error x q ≤ error x n := by
  obtain ⟨q,hq,h⟩ := (Finset.Icc 1 Q).exists_min_image (error x)
    ⟨Q, Finset.mem_Icc.mpr ⟨hQ, le_rfl⟩⟩
  have hq' := Finset.mem_Icc.mp hq
  have hm : IsLeast (error x '' Set.Icc 1 Q) (error x q) :=
    ⟨⟨q,hq',rfl⟩, by rintro _ ⟨n,hn,rfl⟩; exact h _ (Finset.mem_Icc.mpr hn)⟩
  exact ⟨q,hq'.1,hq'.2,hm.csInf_eq,fun n hn hn' => h n (Finset.mem_Icc.mpr ⟨hn,hn'⟩)⟩

def ordinary (x : ℝ) (q : ℕ) : ℝ := -log (error x q) / log q

def uniformRate (x : ℝ) (Q : ℕ) : ℝ := -log (bestError x Q) / log Q

theorem score_iff {x t : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    t ≤ -log (error x q) ↔ Returns x t q := by
  rw [le_neg, log_le_iff_le_exp (error_bounds hx hq).1, returns_iff, and_iff_right hq]

namespace Base
variable (p : Base)

theorem best_iff {Q : ℕ} (hQ : 0 < Q) {t : ℝ} :
    t ≤ -log (bestError p.x Q) ↔ returnTime p.x t ≤ Q := by
  obtain ⟨q,hq,hq',h,hmin⟩ := best_spec p.x hQ
  rw [h, score_iff p.hx hq]
  constructor
  · exact fun e => (returnTime_le e).trans hq'
  · intro he
    obtain ⟨hr,hr'⟩ := returns_iff.mp (p.returns t)
    exact returns_iff.mpr ⟨hq, (hmin _ hr he).trans hr'⟩

theorem return_tendsto : Tendsto (returnTime p.x) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_gt_atTop (-log (bestError p.x (N+1)))] with t ht
  have := not_le.mp (mt (p.best_iff (Nat.succ_pos N) (t := t)).mpr (not_le.mpr ht))
  omega

theorem future_ordinary {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ t : ℝ in atTop, 1 / b < rate p.x t) :
    ∀ᶠ q : ℕ in atTop, ordinary p.x q ≤ b := by
  have htop : Tendsto (fun q : ℕ => b * log q) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [htop.eventually h, eventually_gt_atTop (1:ℕ)] with q he hq
  have hp : 0 < (q:ℝ) := by positivity
  have hl := log_pos (show 1 < (q:ℝ) by exact_mod_cast hq)
  apply (div_le_iff₀ hl).2
  apply le_of_not_gt
  intro hg
  have hr := returnTime_le ((score_iff p.hx (by omega : 0 < q)).mp hg.le)
  have hle := log_le_log (show (0:ℝ) < returnTime p.x (b*log q) by
    exact_mod_cast (p.returns _).1) (show (returnTime p.x (b*log q) : ℝ) ≤ q by exact_mod_cast hr)
  exact (not_le.mpr he) ((div_le_div_iff₀ (by positivity : 0 < b * log q) hb).2
    (by nlinarith [mul_le_mul_of_nonneg_right hle hb.le]))

theorem future_uniform {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ t : ℝ in atTop, rate p.x t ≤ 1 / b) :
    ∀ᶠ Q : ℕ in atTop, b ≤ uniformRate p.x Q := by
  have htop : Tendsto (fun q : ℕ => b * log q) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [htop.eventually h, eventually_gt_atTop (1:ℕ)] with Q he hQ
  have hl := log_pos (show 1 < (Q:ℝ) by exact_mod_cast hQ)
  rw [uniformRate, le_div_iff₀ hl, p.best_iff (by omega : 0 < Q)]
  have hr : (0:ℝ) < returnTime p.x (b * log Q) := by exact_mod_cast (p.returns _).1
  have hle := (div_le_div_iff₀ (by positivity : 0 < b * log Q) hb).mp he
  have hlt : log (returnTime p.x (b * log Q)) ≤ log Q := by
    apply le_of_mul_le_mul_right _ hb
    linarith
  exact_mod_cast (log_le_log_iff hr (by positivity)).mp hlt

theorem often_ordinary {b : ℝ} (hb : 0 < b)
    (h : ∃ᶠ t : ℝ in atTop, rate p.x t ≤ 1 / b) :
    ∃ᶠ q : ℕ in atTop, b ≤ ordinary p.x q := by
  apply p.return_tendsto.frequently
  exact ((h.and_eventually (eventually_gt_atTop 0)).and_eventually
    (p.return_tendsto.eventually (eventually_gt_atTop 1))).mono fun t ⟨⟨he,ht⟩,hq⟩ => by
      rw [ordinary, le_div_iff₀ (log_pos (by exact_mod_cast hq))]
      have hs := (score_iff p.hx (p.returns t).1).mpr (p.returns t)
      linarith [(div_le_div_iff₀ ht hb).mp he]

theorem often_uniform {b c : ℝ} (hb : 0 < b) (hc : 1 / b < c)
    (h : ∃ᶠ t : ℝ in atTop, c ≤ rate p.x t) :
    ∃ᶠ Q : ℕ in atTop, uniformRate p.x Q ≤ b := by
  rw [frequently_atTop]
  intro N
  obtain ⟨t,⟨⟨he,ht⟩,hbig⟩,hR⟩ := (((h.and_eventually (eventually_gt_atTop 0)).and_eventually
    (eventually_ge_atTop (log 2 / (c - 1/b)))).and_eventually
      (p.return_tendsto.eventually (eventually_ge_atTop (N+3)))).exists
  let Q := returnTime p.x t - 1
  have hQ : 1 < Q := by unfold Q; omega
  have hQ' : 0 < Q := by omega
  have hlt : Q < returnTime p.x t := by unfold Q; omega
  have hR' : returnTime p.x t ≤ Q * 2 := by unfold Q; omega
  have hlog := log_le_log (show (0:ℝ) < returnTime p.x t by exact_mod_cast (p.returns t).1)
    (show (returnTime p.x t : ℝ) ≤ ((Q*2 : ℕ) : ℝ) by exact_mod_cast hR')
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by norm_num)] at hlog
  have hs : -log (bestError p.x Q) < t := lt_of_not_ge fun h' =>
    hlt.not_ge ((p.best_iff hQ').mp h')
  have hh : t / b ≤ log Q := by
    rw [div_eq_mul_one_div]
    linarith [(le_div_iff₀ ht).mp he, (div_le_iff₀ (sub_pos.mpr hc)).mp hbig]
  refine ⟨Q, by unfold Q; omega, (div_le_iff₀ (log_pos (by exact_mod_cast hQ))).2 ?_⟩
  exact hs.le.trans ((div_le_iff₀' hb).mp hh)

end Base
end LacunaryReturn
