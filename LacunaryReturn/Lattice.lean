module

public import LacunaryReturn.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
noncomputable section
namespace LacunaryReturn
open Filter Topology

/-- Supremum distances to finitely supported integer sequences divided by q. -/
def latticeDistances (u : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  {d | ∃ z : ℕ → ℤ, (Function.support z).Finite ∧
    d = ⨆ i : ℕ, |u i - (z i : ℝ) / q|}

private theorem finite_support_iff (z : ℕ → ℤ) :
    (Function.support z).Finite ↔ ∀ᶠ i in atTop, z i = 0 := by
  rw [← Nat.cofinite_eq_atTop, Filter.Eventually, mem_cofinite]
  rfl

private theorem rounding_finite {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (Function.support fun i => round (u i)).Finite := by
  rw [finite_support_iff]
  filter_upwards [hu.eventually (Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1/2))] with i hi
  exact round_eq_zero_iff.mpr ⟨hi.1.le,hi.2⟩

private theorem distances_bdd {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (q : ℕ) {z : ℕ → ℤ} (hz : (Function.support z).Finite) :
    BddAbove (Set.range fun i => |u i - (z i : ℝ) / q|) := by
  have h : Tendsto (fun i => |u i - (z i : ℝ) / q|) atTop (𝓝 |(0:ℝ)|) := by
    apply hu.abs.congr'
    filter_upwards [(finite_support_iff z).mp hz] with i hi
    simp [hi]
  exact h.bddAbove_range

/-- Coordinatewise rounding attains the minimum in c₀. -/
theorem latticeMin {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {q : ℕ} (hq : 0 < q) :
    IsLeast (latticeDistances u q) ((⨆ i, nearest (q * u i)) / q) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h (i : ℕ) (m : ℤ) : |q * u i - (m:ℝ)| = |u i - (m:ℝ) / q| * q := by
    rw [← abs_of_pos hq', ← abs_mul, abs_of_pos hq', sub_mul, div_mul_cancel₀ _ hq'.ne', mul_comm]
  have hmin (z : ℕ → ℤ) (hz : (Function.support z).Finite) :
      (⨆ i, nearest (q * u i)) / q ≤ ⨆ i, |u i - (z i : ℝ) / q| := by
    rw [div_le_iff₀ hq']
    refine ciSup_le fun i => (nearest_le _ (z i)).trans ?_
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_ciSup (distances_bdd hu q hz) i) hq'.le
  refine ⟨?_,by rintro _ ⟨z,hz,rfl⟩; exact hmin z hz⟩
  let z := fun i => round (q * u i)
  have hz : (Function.support z).Finite := rounding_finite (by simpa using hu.const_mul (q:ℝ))
  refine ⟨z,hz,le_antisymm (hmin z hz) (ciSup_le fun i => ?_)⟩
  rw [le_div_iff₀ hq', ← h]
  have hb : BddAbove (Set.range fun i => nearest (q * u i)) :=
    ⟨1/2, by rintro _ ⟨i,rfl⟩; exact (nearest_bounds _).2⟩
  exact le_ciSup hb i

theorem latticeError (G : Growth) {x : ℝ} (hx : 1 < x) {q : ℕ} (hq : 0 < q) :
    IsLeast (latticeDistances (fun i => 1 / x ^ (G.g ^ i)) q) (error G x q / q) := by
  have hu : Tendsto (fun i => 1 / x ^ (G.g ^ i)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < G.g from G.hg)))
  simpa [error, coord, div_eq_mul_inv] using latticeMin hu hq

/-- The least uniform covering radius is 1/2, attained by the first half-coordinate. -/
theorem latticeCodiameter :
    IsLeast {d : ℝ | ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
      ∃ r ∈ latticeDistances u 1, r ≤ d} (1/2) := by
  constructor
  · intro u hu
    have h := (latticeMin hu (show 0 < 1 by decide)).1
    refine ⟨_,h,?_⟩
    rw [Nat.cast_one,div_one]
    exact ciSup_le fun _ => (nearest_bounds _).2
  · intro d hd
    let u := fun i : ℕ => if i = 0 then (1/2:ℝ) else 0
    have hu : Tendsto u atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
      simp [u, hi.ne']
    obtain ⟨r,⟨z,hz,rfl⟩,hr⟩ := hd u hu
    refine le_trans ?_ ((le_ciSup (distances_bdd hu 1 hz) 0).trans hr)
    have h := nearest_le (1/2) (z 0)
    norm_num [u, nearest, one_div] at h ⊢
    exact h

/-- The least denominator in the standard height divides any given denominator. -/
theorem leastDenominator (z : ℕ → ℤ) {q : ℕ} (hq : 0 < q) :
    let u := fun i => (z i : ℝ) / q
    let D := {n : ℕ | 0 < n ∧ ∀ i, ∃ m : ℤ, n * u i = m}
    IsLeast D (sInf D) ∧ sInf D ∣ q := by
  intro u D
  have h : q ∈ D := ⟨hq,fun i => ⟨z i,mul_div_cancel₀ _ (by positivity)⟩⟩
  have hm : sInf D ∈ D := Nat.sInf_mem ⟨q,h⟩
  refine ⟨⟨hm,fun _ hn => Nat.sInf_le hn⟩,Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra ne
  have hrem : q % sInf D ∈ D := by
    refine ⟨Nat.pos_of_ne_zero ne, fun i => ?_⟩
    obtain ⟨w,hw⟩ := hm.2 i
    obtain ⟨m,hq'⟩ := h.2 i
    refine ⟨m - ((q / sInf D : ℕ) : ℤ) * w, ?_⟩
    have he : (q:ℝ) = (q % sInf D : ℕ) + ((sInf D:ℕ):ℝ) * (q / sInf D : ℕ) := by
      exact_mod_cast (Nat.mod_add_div q (sInf D)).symm
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← hq', ← hw]
    linarith only [congrArg (· * u i) he]
  exact (Nat.mod_lt q hm.1).not_ge (Nat.sInf_le hrem)

end LacunaryReturn
