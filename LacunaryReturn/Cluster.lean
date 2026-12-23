module

public import LacunaryReturn.Main

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Real Filter Topology

theorem Base.monotone_log (G : Growth) (p : Base) : Monotone (fun t => log (returnTime G p.x t)) := by
  intro s t h
  have ht := p.returns G t
  have he : Returns G p.x s (returnTime G p.x t) :=
    ⟨ht.1, fun i => (ht.2 i).trans (exp_le_exp.mpr (neg_le_neg h))⟩
  exact log_le_log (by exact_mod_cast (p.returns G s).1) (by exact_mod_cast returnTime_le he)

/-- A downward crossing cannot skip an interval at large real precision.
No continuity of the return time is assumed. -/
private theorem crossing {G : Growth} (p : Base) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hi : ∃ᶠ t : ℝ in atTop, a ≤ rate G p.x t)
    (lo : ∃ᶠ t : ℝ in atTop, rate G p.x t ≤ b) :
    ∃ᶠ t : ℝ in atTop, a ≤ rate G p.x t ∧ rate G p.x t ≤ b := by
  rw [frequently_atTop] at hi lo ⊢
  intro T
  obtain ⟨t,ht,h⟩ := hi (max T (b / (b-a)))
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  have hb := ha.trans hab
  have ht' := (div_pos hb (sub_pos.mpr hab)).trans_le ht₂
  by_cases htb : rate G p.x t ≤ b
  · exact ⟨t,ht₁,h,htb⟩
  let S := {s : ℝ | t ≤ s ∧ rate G p.x s ≤ b}
  have hn : S.Nonempty := by obtain ⟨s,hs,hs'⟩ := lo t; exact ⟨s,hs,hs'⟩
  have hd : BddBelow S := ⟨t, fun _ hs => hs.1⟩
  obtain ⟨s,hs,hclose⟩ := exists_lt_of_csInf_lt hn (lt_add_one (sInf S))
  obtain ⟨hst,hsb⟩ := hs
  let y := max t (s-1)
  have hyt : t ≤ y := le_max_left _ _
  have hys : y ≤ s := max_le hst (by linarith)
  have hy : b ≤ rate G p.x y := by
    rcases le_or_gt (s-1) t with he | he
    · rw [show y = t from max_eq_left he]; exact (lt_of_not_ge htb).le
    · apply le_of_not_gt
      intro hl
      have hle := csInf_le hd (show y ∈ S from ⟨hyt,hl.le⟩)
      rw [show y = s-1 from max_eq_right he.le] at hle
      linarith
  refine ⟨s,ht₁.trans hst, (le_div_iff₀ (ht'.trans_le hst)).2 ?_, hsb⟩
  have hy' := (le_div_iff₀ (ht'.trans_le hyt)).mp hy
  have hlog : log (returnTime G p.x y) ≤ log (returnTime G p.x s) := p.monotone_log G hys
  have hgap := (div_le_iff₀ (sub_pos.mpr hab)).mp (ht₂.trans hst)
  linarith [mul_le_mul_of_nonneg_left (show s-1 ≤ y from le_max_right _ _) hb.le]

theorem clusterInterval {G : Growth} (p : Base) {L : ℕ} (hb : Band G p.sigma L) (y : ℝ) :
    MapClusterPt y atTop (rate G p.x) ↔ y ∈ Set.Icc (kappa G p.sigma L) (kappa G p.sigma L + 1) := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h
    constructor
    · apply le_of_not_gt
      intro hlt
      obtain ⟨a,ha,ha'⟩ := exists_between hlt
      obtain ⟨_,hl,hh⟩ := ((h _ (gt_mem_nhds ha)).and_eventually
        (Base.eventually_lower (p.prefixBound G) hb ha')).exists
      exact (not_lt.mpr hh) hl
    · apply le_of_not_gt
      intro hlt
      obtain ⟨a,ha,ha'⟩ := exists_between hlt
      obtain ⟨_,hl,hh⟩ := ((h _ (lt_mem_nhds ha')).and_eventually
        (Base.eventually_upper hb ha)).exists
      exact (not_lt.mpr hh) hl
  · intro hy S hS
    obtain ⟨u,v,⟨hu,hv⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hu ((kappa_pos hb).trans_le hy.1))
    obtain ⟨b,hb₁,hb₂⟩ := exists_between hv
    have h := crossing p ((le_max_right _ _).trans_lt ha) (ha'.trans hb₁)
      (Base.frequently_lower (p.prefixBound G) hb (ha'.trans_le hy.2))
      (Base.frequently_upper hb (hy.1.trans_lt hb₁))
    exact h.mono fun _ hh => hsub ⟨((le_max_left _ _).trans_lt ha).trans_le hh.1,
      hh.2.trans_lt hb₂⟩

/-- Real precisions tending to infinity realize every point in the closed interval. -/
theorem clusterSequence {G : Growth} (p : Base) {L : ℕ} (hb : Band G p.sigma L) (y : ℝ) :
    (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (rate G p.x ∘ t) atTop (𝓝 y)) ↔
      y ∈ Set.Icc (kappa G p.sigma L) (kappa G p.sigma L + 1) := by
  rw [← clusterInterval p hb, mapClusterPt_iff_frequently]
  constructor
  · rintro ⟨t,ht,hy⟩ s hs
    rw [frequently_atTop]
    intro T
    obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (eventually_ge_atTop T)).and (hy.eventually hs)).exists
    exact ⟨t n,h₁,h₂⟩
  · intro h
    let ε (n : ℕ) := 1 / ((n:ℝ) + 1)
    have goal (n : ℕ) : ∃ t : ℝ, n ≤ t ∧ rate G p.x t ∈ Set.Ioo (y-ε n) (y+ε n) := by
      have he : 0 < ε n := by unfold ε; positivity
      exact (frequently_atTop.mp (h _ (Ioo_mem_nhds (by linarith : y-ε n < y)
        (by linarith : y < y+ε n)))) n
    choose t ht hy using goal
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using he.const_sub y : Tendsto (fun n => y - ε n) atTop (𝓝 y))
      (by simpa using he.const_add y : Tendsto (fun n => y + ε n) atTop (𝓝 y))
      (fun n => (hy n).1.le) (fun n => (hy n).2.le)

end LacunaryReturn
