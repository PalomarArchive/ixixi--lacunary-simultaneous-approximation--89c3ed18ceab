module

public import LacunaryReturn.Places

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Filter Real Finset

private theorem places_pos (a : ℕ) {x : ℚ} (hx : x ≠ 0) : 0 < places a x := by
  apply prod_pos
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact Rat.cast_pos.mpr (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hx).symm)

private theorem integral_product_nat {a b n : ℕ} (hab : a.Coprime b) (hn : 0 < n) :
    1 ≤ |((n:ℚ):ℝ)| * places b n * places a n := by
  rw [Rat.cast_natCast, Nat.abs_cast, mul_assoc, ← inv_le_iff_one_le_mul₀' (by positivity),
    ← places_self hn, places, places, places, ← prod_union hab.symm.disjoint_primeFactors]
  let t := b.primeFactors ∪ a.primeFactors
  let u := t ∪ n.primeFactors
  have h : (∏ p ∈ n.primeFactors, (padicNorm p n : ℝ)) =
      ∏ p ∈ u, (padicNorm p n : ℝ) := by
    apply prod_subset_one_on_sdiff (subset_union_right (s₁ := t))
    · intro p hp
      obtain ⟨hp,hpn⟩ := mem_sdiff.mp hp
      have hpt := (mem_union.mp hp).resolve_right hpn
      have hpr := (mem_union.mp hpt).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
      have : Fact p.Prime := ⟨hpr⟩
      rw [(padicNorm.nat_eq_one_iff n).mpr (fun h => hpn (Nat.mem_primeFactors.mpr
        ⟨hpr,h,hn.ne'⟩)), Rat.cast_one]
    · exact fun _ _ => rfl
  rw [h]
  apply prod_le_prod_of_subset_of_le_one₀ (subset_union_left)
    (fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
  intro p hp hpt
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left hpt)⟩
  exact_mod_cast padicNorm.of_nat (p := p) n

private theorem integral_product {a b : ℕ} (hab : a.Coprime b) {w : ℤ} (hw : w ≠ 0) :
    1 ≤ |((w:ℚ):ℝ)| * places b w * places a w := by
  have h := integral_product_nat hab (Int.natAbs_pos.mpr hw)
  rcases Int.natAbs_eq_iff.mp (rfl : w.natAbs = w.natAbs) with h' | h'
  · rw [h', Int.cast_natCast]; exact h
  · have hp (d : ℕ) (x : ℚ) : places d (-x) = places d x := by simp [places]
    rw [h', Int.cast_neg, Int.cast_natCast, Rat.cast_neg, abs_neg, hp, hp]
    exact h

theorem scale_product {a b : ℕ} (hab : a.Coprime b) (hb : 0 < b) (k : ℕ)
    (s : Finset ℕ) (i : ℕ) (c z : ℕ → ℚ) :
    localProduct a b s i c (fun j => z j * b ^ k) = localProduct a b s i c z := by
  have he (x y : ℚ) :
      |((x * b ^ k : ℚ):ℝ) - ((y * b ^ k : ℚ):ℝ)| * places b (x * b ^ k) =
      |(x:ℝ) - (y:ℝ)| * places b x := by
    rw [← Rat.cast_sub, ← sub_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast,
      abs_mul, abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^k), places_mul, places_pow,
      places_self hb, inv_pow]
    field_simp
  have hz := he (z 0) 0
  simp only [zero_mul, Rat.cast_zero, sub_zero] at hz
  rw [localProduct, localProduct, hz]
  congr 1
  · exact congrArg _ (prod_congr rfl fun j _ => he (z j) (z 0))
  · have h : form s c (fun j => z j * b ^ k) = form s c z * b ^ k := by
      simp [form, sum_mul, mul_assoc]
    apply prod_congr rfl
    intro j hj
    rw [h]
    split <;> rw [places_mul, places_pow, places_coprime hab, one_pow, mul_one]

def IntegralSubspace (a b : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (M : ℕ → ℕ) (w : ℕ → ℕ → ℤ) (s : Finset ℕ)
    (i : ℕ) (c : ℕ → ℚ) (C ε : ℝ), 0 ∈ s → s.Nontrivial → i ∈ s → c i ≠ 0 →
    0 < C → 0 < ε → Tendsto M (U : Filter ℕ) atTop →
    FreeOn U (fun n k => (w n k : ℚ)) s →
    (∀ n, ∀ k ∈ s, |(w n k : ℝ)| ≤ exp (C * M n)) →
    ∀ᶠ n in (U : Filter ℕ), exp (-(ε * M n)) ≤
      localProduct a b s i c (fun k => (w n k : ℚ))

theorem coordinate_nonzero {U : Ultrafilter ℕ} {z : ℕ → ℕ → ℚ} {s : Finset ℕ}
    (hf : FreeOn U z s) (h0 : 0 ∈ s) : ∀ᶠ n in (U : Filter ℕ), z n 0 ≠ 0 := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro h
  have h' := hf (fun i => if i = 0 then 1 else 0)
    (h.mono fun n hn => by simp [form, ite_mul, h0, not_not.mp hn]) 0 h0
  simp at h'

theorem clear_denominators {a b : ℕ} (hab : a.Coprime b) (hb : 0 < b)
    (st : IntegralSubspace a b) : CoordinateSubspace a b := by
  intro U M z s i c D C ε h0 hi hc hC hε hM hf h
  have he : ∀ n k, ∃ w : ℤ, k ∈ s → z n k * b ^ (M n * D) = w := by
    intro n k
    by_cases hk : k ∈ s
    · obtain ⟨w,hw⟩ := (h n k hk).1
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h' => (hk h').elim⟩
  choose w hw using he
  let y : ℕ → ℕ → ℚ := fun n k => w n k
  have hform (n : ℕ) (d : ℕ → ℚ) : form s d (y n) = form s d (z n) * b ^ (M n * D) := by
    rw [form, form, sum_mul]
    exact sum_congr rfl fun k hk => by rw [mul_assoc, hw n k hk]
  have hf' : FreeOn U y s := by
    intro d hd
    exact hf d (hd.mono fun n hn => by rw [hform] at hn; exact (mul_eq_zero.mp hn).resolve_right (by positivity))
  have hgoal : ∀ᶠ n in (U : Filter ℕ), exp (-(ε * M n)) ≤ localProduct a b s i c (y n) := by
    by_cases hs : s.Nontrivial
    · have hp : 0 ≤ log b := log_nonneg (by exact_mod_cast hb)
      refine st U M w s i c (C + D * log b) ε h0 hs hi hc (by positivity) hε hM hf' ?_
      intro n k hk
      rw [← Rat.cast_intCast, ← hw n k hk, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^(M n * D))]
      apply (mul_le_mul_of_nonneg_right (h n k hk).2 (by positivity)).trans_eq
      rw [show (C + D * log b) * M n = C * M n + ((M n * D : ℕ):ℝ) * log b by push_cast; ring,
        exp_add, exp_nat_mul, exp_log (by positivity)]
    · have hs' : s = {0} := eq_singleton_iff_unique_mem.mpr ⟨h0, fun j hj =>
        by_contra fun h => hs ⟨j,hj,0,h0,h⟩⟩
      subst s
      obtain rfl := mem_singleton.mp hi
      have hp := places_pos a hc
      have ht := (hM.eventually ((tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually
        (eventually_ge_atTop (-log (places a (c 0))))))
      filter_upwards [ht, coordinate_nonzero hf' h0] with n hn hn'
      have hle : exp (-(ε * M n)) ≤ places a (c 0) :=
        (le_log_iff_exp_le hp).mp (by linarith)
      have hj := integral_product hab (w := w n 0) (by intro e; exact hn' (by simp [y,e]))
      refine hle.trans ?_
      simp only [localProduct, erase_singleton, prod_empty, mul_one, prod_singleton,
        ite_true, form, sum_singleton, places_mul, y]
      linarith only [mul_le_mul_of_nonneg_right hj hp.le]
  filter_upwards [hgoal] with n hn
  rw [← scale_product hab hb (M n * D)]
  apply hn.trans_eq
  rw [localProduct, localProduct, show form s c (fun j => z n j * b ^ (M n * D)) =
    form s c (y n) from sum_congr rfl fun k hk => congrArg (c k * ·) (hw n k hk), hw n 0 h0]
  unfold y
  congr 1
  · congr 1
    apply prod_congr rfl
    intro k hk
    rw [hw n k (mem_erase.mp hk).2]
  · apply prod_congr rfl
    intro k hk
    rw [hw n k hk]

end LacunaryReturn
