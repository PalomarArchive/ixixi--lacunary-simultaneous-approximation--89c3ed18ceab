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

def coord (x : ℝ) (q i : ℕ) : ℝ := q / x ^ (3 ^ i)

def error (x : ℝ) (q : ℕ) : ℝ := ⨆ i : ℕ, nearest (coord x q i)

def Returns (x t : ℝ) (q : ℕ) : Prop :=
  0 < q ∧ ∀ i : ℕ, nearest (coord x q i) ≤ exp (-t)

theorem returns_iff {x t : ℝ} {q : ℕ} :
    Returns x t q ↔ 0 < q ∧ error x q ≤ exp (-t) := by
  have bounded : BddAbove (Set.range fun i => nearest (coord x q i)) :=
    ⟨1 / 2, by rintro _ ⟨i, rfl⟩; exact (nearest_bounds _).2⟩
  exact and_congr_right' ⟨fun h => ciSup_le h, fun h i => (le_ciSup bounded i).trans h⟩

/-- We prove nonemptiness on the whole domain x > 1 before using minimality. -/
def returnTime (x t : ℝ) : ℕ := sInf {q | Returns x t q}

theorem returnTime_le {x t : ℝ} {q : ℕ} (h : Returns x t q) : returnTime x t ≤ q :=
  Nat.sInf_le h

theorem returns_min {x t : ℝ} {q : ℕ} (h : Returns x t q) : Returns x t (returnTime x t) :=
  Nat.sInf_mem (s := {n | Returns x t n}) ⟨q, h⟩

def scale (a j : ℕ) : ℝ := 3 ^ j * log a

theorem scale_pos {a : ℕ} (ha : 1 < a) (j : ℕ) : 0 < scale a j :=
  mul_pos (by positivity) (log_pos (by exact_mod_cast ha))

theorem log_power (a j : ℕ) : log ((a ^ (3 ^ j) : ℕ) : ℝ) = scale a j := by
  simp [scale, log_pow]

theorem scale_succ (a j : ℕ) : scale a (j + 1) = 3 * scale a j := by
  unfold scale
  rw [pow_succ]
  ring

theorem coord_tail {x t : ℝ} {q i : ℕ} (hx : 1 < x) (hq : 0 < q) :
    coord x q i ≤ exp (-t) ↔ log q + t ≤ 3 ^ i * log x := by
  have hx' : 0 < x := by linarith
  rw [coord, ← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow]
  push_cast
  constructor <;> intro h <;> linarith

end LacunaryReturn
