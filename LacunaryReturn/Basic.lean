module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! The zeroth coordinate has exponent one. All precisions are real. -/

@[expose] public section
noncomputable section
namespace LacunaryReturn

open Real

def nearest (y : ℝ) : ℝ := |y - round y|

theorem nearest_le (y : ℝ) (z : ℤ) : nearest y ≤ |y - z| := round_le y z

theorem nearest_bounds (y : ℝ) : 0 ≤ nearest y ∧ nearest y ≤ 1 / 2 :=
  ⟨abs_nonneg _, abs_sub_round _⟩

theorem nearest_le_self {y : ℝ} (hy : 0 ≤ y) : nearest y ≤ y := by
  simpa [abs_of_nonneg hy] using nearest_le y 0

theorem nearest_nat (n : ℕ) : nearest n = 0 := by
  exact le_antisymm (by simpa using nearest_le (n : ℝ) (n : ℤ)) (nearest_bounds _).1

theorem dvd_of_nearest_lt {m n : ℕ} (hn : 0 < n)
    (h : nearest ((m : ℝ) / n) < 1 / (n : ℝ)) : n ∣ m := by
  rw [nearest, abs_sub_round_div_natCast_eq, div_lt_div_iff_of_pos_right (by positivity)] at h
  have hh : min (m % n) (n - m % n) < 1 := by exact_mod_cast h
  have := Nat.mod_lt m hn
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Integral common ratio of the exponents, including the binary case. -/
structure Growth where
  g : ℕ
  hg : 2 ≤ g

namespace Growth
variable (G : Growth)

def c : ℝ := G.g - (1 : ℝ)

def lo : ℝ := G.c / G.g

theorem g_pos : 0 < G.g := lt_of_lt_of_le (by decide) G.hg

theorem gt_one : 1 < (G.g : ℝ) := by exact_mod_cast G.hg

theorem pos : 0 < (G.g : ℝ) := by exact_mod_cast G.g_pos

theorem c_ge : 1 ≤ G.c := by
  have h : (2:ℝ) ≤ G.g := by exact_mod_cast G.hg
  unfold c
  linarith

theorem c_pos : 0 < G.c := zero_lt_one.trans_le G.c_ge

theorem lo_pos : 0 < G.lo := div_pos G.c_pos G.pos

theorem lo_lt : G.lo < G.c := div_lt_self G.c_pos G.gt_one

theorem lo_mul : G.lo * G.g = G.c := div_mul_cancel₀ _ G.pos.ne'

theorem lo_iff {H u : ℝ} : G.lo * H ≤ u ↔ G.c * H ≤ (G.g:ℝ) * u := by
  rw [lo, div_mul_eq_mul_div, div_le_iff₀' G.pos]

theorem left_pos {H u : ℝ} (hH : 0 < H) (h : G.c * H ≤ (G.g:ℝ) * u) : 0 < u :=
  (mul_pos G.lo_pos hH).trans_le (G.lo_iff.mpr h)

theorem inv_lo : 1 / G.lo = 1 + 1 / G.c := by
  have h := G.c_pos
  rw [lo, div_div_eq_mul_div, one_mul, div_eq_iff h.ne', add_mul, one_mul,
    one_div_mul_cancel h.ne', c]
  ring

end Growth

variable (G : Growth)

def coord (x : ℝ) (q i : ℕ) : ℝ := q / x ^ (G.g ^ i)

def error (x : ℝ) (q : ℕ) : ℝ := ⨆ i : ℕ, nearest (coord G x q i)

def Returns (x t : ℝ) (q : ℕ) : Prop :=
  0 < q ∧ ∀ i : ℕ, nearest (coord G x q i) ≤ exp (-t)

variable {G} in
theorem returns_iff {x t : ℝ} {q : ℕ} :
    Returns G x t q ↔ 0 < q ∧ error G x q ≤ exp (-t) := by
  have bounded : BddAbove (Set.range fun i => nearest (coord G x q i)) :=
    ⟨1 / 2, by rintro _ ⟨i, rfl⟩; exact (nearest_bounds _).2⟩
  exact and_congr_right' ⟨fun h => ciSup_le h, fun h i => (le_ciSup bounded i).trans h⟩

/-- We prove nonemptiness on the whole domain x > 1 before using minimality. -/
def returnTime (x t : ℝ) : ℕ := sInf {q | Returns G x t q}

variable {G} in
theorem returnTime_le {x t : ℝ} {q : ℕ} (h : Returns G x t q) : returnTime G x t ≤ q :=
  Nat.sInf_le h

variable {G} in
theorem returns_min {x t : ℝ} {q : ℕ} (h : Returns G x t q) : Returns G x t (returnTime G x t) :=
  Nat.sInf_mem (s := {n | Returns G x t n}) ⟨q, h⟩

def scale (a j : ℕ) : ℝ := (G.g:ℝ) ^ j * log a

theorem scale_pos {a : ℕ} (ha : 1 < a) (j : ℕ) : 0 < scale G a j :=
  mul_pos (pow_pos G.pos _) (log_pos (by exact_mod_cast ha))

theorem log_power (a j : ℕ) : log ((a ^ (G.g ^ j) : ℕ) : ℝ) = scale G a j := by
  simp [scale, log_pow]

theorem scale_succ (a j : ℕ) : scale G a (j + 1) = (G.g:ℝ) * scale G a j := by
  unfold scale
  rw [pow_succ]
  ring

theorem coord_tail {x t : ℝ} {q i : ℕ} (hx : 1 < x) (hq : 0 < q) :
    coord G x q i ≤ exp (-t) ↔ log q + t ≤ (G.g:ℝ) ^ i * log x := by
  have hx' : 0 < x := by linarith
  rw [coord, ← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow]
  push_cast
  constructor <;> intro h <;> linarith

end LacunaryReturn
