module

public import LacunaryReturn.Selection
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Finset Real Filter

/-- Product over prime divisors, each prime taken just once. -/
def places (a : ℕ) (y : ℚ) : ℝ := ∏ p ∈ a.primeFactors, (padicNorm p y : ℝ)

theorem places_nonneg (a : ℕ) (y : ℚ) : 0 ≤ places a y :=
  prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _)

theorem places_int (a : ℕ) (z : ℤ) : places a z ≤ 1 := by
  apply prod_le_one₀ (fun _ _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact_mod_cast padicNorm.of_int (p := p) z

theorem places_mul (a : ℕ) (x y : ℚ) : places a (x*y) = places a x * places a y := by
  unfold places
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [padicNorm.mul, Rat.cast_mul]

theorem places_div (a : ℕ) (x y : ℚ) : places a (x/y) = places a x / places a y := by
  unfold places
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [padicNorm.div, Rat.cast_div]

theorem places_pow (a : ℕ) (x : ℚ) (k : ℕ) : places a (x^k) = places a x ^ k := by
  induction k with
  | zero => simp [places]
  | succ k ih => rw [pow_succ, places_mul, ih, pow_succ]

theorem places_self {a : ℕ} (ha : 0 < a) : places a a = (a:ℝ)⁻¹ := by
  calc
    _ = ∏ p ∈ a.primeFactors, ((p:ℝ) ^ a.factorization p)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [padicNorm, ite_eq_right (by positivity), padicValRat.of_nat,
        Nat.factorization_def a (Nat.prime_of_mem_primeFactors hp), zpow_neg, zpow_natCast]
      push_cast
      rfl
    _ = _ := by
      rw [prod_inv_distrib]
      exact congrArg Inv.inv (show (∏ p ∈ a.primeFactors, (p:ℝ) ^ a.factorization p) = a by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm)

theorem places_coprime {a b : ℕ} (h : a.Coprime b) : places a b = 1 := by
  apply prod_eq_one
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  have hn : ¬ p ∣ b := by
    intro hd
    exact hpr.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
  rw [(padicNorm.nat_eq_one_iff b).mpr hn, Rat.cast_one]

/-- The forms at infinity are the first coordinate and differences.
At b use the coordinates, at a replace one coordinate by a rational form. -/
def localProduct (a b : ℕ) (s : Finset ℕ) (i : ℕ) (c z : ℕ → ℚ) : ℝ :=
  |(z 0 : ℝ)| * places b (z 0) *
    (∏ k ∈ s.erase 0, (|(z k : ℝ) - (z 0 : ℝ)| * places b (z k))) *
    ∏ k ∈ s, places a (if k = i then form s c z else z k)

/-- Schlickewei's theorem in a restricted coordinate form. The parameters
D and C bound a common denominator and the archimedean size. Freeness
excludes the finite exceptional union along the ultrafilter. -/
def CoordinateSubspace (a b : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (M : ℕ → ℕ) (z : ℕ → ℕ → ℚ) (s : Finset ℕ)
    (i : ℕ) (c : ℕ → ℚ) (D : ℕ) (C ε : ℝ),
    0 ∈ s → i ∈ s → c i ≠ 0 → 0 < C → 0 < ε →
    Tendsto M (U : Filter ℕ) atTop → FreeOn U z s →
    (∀ n, ∀ k ∈ s, (∃ w : ℤ, z n k * b ^ (M n * D) = (w : ℚ)) ∧
      |(z n k : ℝ)| ≤ exp (C * M n)) →
    ∀ᶠ n in (U : Filter ℕ), exp (-(ε * M n)) ≤ localProduct a b s i c (z n)

end LacunaryReturn
