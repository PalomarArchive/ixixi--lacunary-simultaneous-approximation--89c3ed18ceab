module

public import LacunaryReturn.Lower
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Filter Finset

def form (s : Finset ℕ) (c z : ℕ → ℚ) : ℚ := ∑ i ∈ s, c i * z i

/-- The projected points do not eventually lie in any fixed hyperplane. -/
def FreeOn (F : Filter ℕ) (z : ℕ → ℕ → ℚ) (s : Finset ℕ) : Prop :=
  ∀ c : ℕ → ℚ, (∀ᶠ n in F, form s c (z n) = 0) → ∀ i ∈ s, c i = 0

private theorem greedy (F : Filter ℕ) (z : ℕ → ℕ → ℚ) (r : ℕ) :
    ∃ s ⊆ range r, FreeOn F z s ∧ ∀ m < r, m ∉ s →
      ∃ c : ℕ → ℚ, (∀ i ∈ s, m ≤ i → c i = 0) ∧
        ∀ᶠ n in F, form s c (z n) = z n m := by
  classical
  induction r with
  | zero => exact ⟨∅, empty_subset _, by simp [FreeOn], by simp⟩
  | succ r ih =>
    obtain ⟨s,hs,hf,hd⟩ := ih
    have hr : r ∉ s := fun h => (lt_irrefl r) (mem_range.mp (hs h))
    by_cases hi : FreeOn F z (insert r s)
    · refine ⟨insert r s, by rw [range_add_one]; exact insert_subset_insert _ hs, hi, ?_⟩
      intro m hm hn
      rw [mem_insert, not_or] at hn
      obtain ⟨c,hc,he⟩ := hd m (by omega) hn.2
      let d := fun i => if i = r then (0:ℚ) else c i
      refine ⟨d, ?_, ?_⟩
      · intro i h him
        rcases mem_insert.mp h with rfl | h
        · simp [d]
        · simp [d, hc i h him]
      · filter_upwards [he] with n h
        rw [form, sum_insert hr, show d r = 0 by simp [d], zero_mul, zero_add, ← h]
        exact sum_congr rfl fun i h => by simp [d, ne_of_mem_of_not_mem h hr]
    · refine ⟨s, hs.trans (range_mono (by omega)), hf, ?_⟩
      intro m hm hn
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
      · exact hd _ h hn
      unfold FreeOn at hi
      push Not at hi
      obtain ⟨c,he,i,hi,hne⟩ := hi
      have hc : c m ≠ 0 := by
        intro h
        have hz : ∀ᶠ n in F, form s c (z n) = 0 := by
          simpa [form, sum_insert hr, h] using he
        rcases mem_insert.mp hi with rfl | hi
        · exact hne h
        · exact hne (hf c hz _ hi)
      refine ⟨fun i => -(c m)⁻¹ * c i, fun i h h' =>
        ((not_lt.mpr h') (mem_range.mp (hs h))).elim, ?_⟩
      filter_upwards [he] with n h
      rw [form, sum_insert hr] at h
      rw [form, show (∑ i ∈ s, -(c m)⁻¹ * c i * z n i) =
        -(c m)⁻¹ * ∑ i ∈ s, c i * z n i by simp [mul_sum, mul_assoc]]
      rw [eq_neg_of_add_eq_zero_right h]
      field_simp

/-- A single exchanged coordinate suffices. The largest omitted index m
accounts for every omission because the last gap is at least (g-1)m. -/
theorem select_exchange (G : Growth) (F : Filter ℕ) [NeBot F] (z : ℕ → ℕ → ℚ) (r : ℕ)
    (hz : ∀ n i, i ≤ r → z n i ≠ 0) :
    ∃ s ⊆ range (r+1), 0 ∈ s ∧ FreeOn F z s ∧
      ∃ (i m : ℕ) (c : ℕ → ℚ), i ∈ s ∧ m ≤ r ∧ c i ≠ 0 ∧
        (∀ᶠ n in F, form s c (z n) = z n m) ∧
        (G.g:ℝ)^i + G.c * (r + 1 - (s.card : ℝ)) ≤ (G.g:ℝ)^m := by
  classical
  obtain ⟨s,hs,hf,hd⟩ := greedy F z (r+1)
  have rel : ∀ m ≤ r, m ∉ s → ∃ i ∈ s, i < m ∧ ∃ c, c i ≠ 0 ∧
      ∀ᶠ n in F, form s c (z n) = z n m := by
    intro m hm hn
    obtain ⟨c,hc,he⟩ := hd m (by omega) hn
    obtain ⟨n,hh⟩ := he.exists
    have hnz : ∃ i ∈ s, c i ≠ 0 := by
      by_contra! h
      exact hz n m hm (hh.symm.trans (sum_eq_zero fun i hi => by rw [h i hi, zero_mul]))
    obtain ⟨i,hi,hne⟩ := hnz
    exact ⟨i,hi,lt_of_not_ge fun h => hne (hc i hi h), c,hne,he⟩
  have h0 : 0 ∈ s := by
    by_contra hn
    obtain ⟨i,_,hi,_⟩ := rel 0 (by omega) hn
    omega
  refine ⟨s,hs,h0,hf,?_⟩
  let d := range (r+1) \ s
  have hc : d.card + s.card = r+1 := (card_sdiff_add_card_eq_card hs).trans (card_range _)
  by_cases hd : d.Nonempty
  · let m := d.max' hd
    have hm := mem_sdiff.mp (d.max'_mem hd)
    have hmr : m ≤ r := Nat.le_of_lt_succ (mem_range.mp hm.1)
    obtain ⟨i,hi,him,c,hci,he⟩ := rel m hmr hm.2
    refine ⟨i,m,c,hi,hmr,hci,he,?_⟩
    have hdm : d ⊆ Icc 1 m := by
      intro k hk
      have hk0 := ne_of_mem_of_not_mem h0 (mem_sdiff.mp hk).2
      exact mem_Icc.mpr ⟨by omega, le_max' d k hk⟩
    have hb := card_le_card hdm
    rw [Nat.card_Icc] at hb
    have hcount : (r:ℝ) + 1 ≤ s.card + (m:ℝ) := by
      exact_mod_cast (show r + 1 ≤ s.card + m by omega)
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hl, pow_succ]
    rw [hl, Nat.cast_succ] at hcount
    have hpow : (l:ℝ) + 1 ≤ (G.g:ℝ)^l := by
      linarith [growth_gap G l, le_mul_of_one_le_left (Nat.cast_nonneg l : (0:ℝ) ≤ l) G.c_ge]
    have hdiff := mul_le_mul_of_nonneg_left
      (show (r:ℝ) + 1 - s.card ≤ (G.g:ℝ)^l by linarith) G.c_pos.le
    unfold Growth.c at *
    linarith [pow_le_pow_right₀ G.gt_one.le (show i ≤ l by omega)]
  · rw [not_nonempty_iff_eq_empty.mp hd, card_empty, zero_add] at hc
    refine ⟨0,0,fun i => if i = 0 then 1 else 0, h0, by omega, by simp, ?_, ?_⟩
    · exact Eventually.of_forall fun n => by simp [form, ite_mul, h0]
    · have hcard : (s.card:ℝ) = r+1 := by exact_mod_cast hc
      simp [hcard]

end LacunaryReturn
