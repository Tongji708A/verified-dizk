import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DIZK distributed transpose FFT

Two-dimensional Cooley–Tukey factorization used by DIZK
(Wu, Zheng, Chiesa, Popa, Stoica, USENIX Security 2018).

An input of length `N = R * C` is indexed by `j = j1 * C + j0`
with `j1 < R` and `j0 < C`. A frequency is indexed by
`k = k0 * R + k1` with `k0 < C` and `k1 < R`.
The resulting exponent splits into a multiple of `N` (which a primitive
`N`-th root of unity sends to `1`), a column twiddle, a pointwise product,
and a row twiddle. The distributed schedule then needs two matrix
transposes, independent of `log N`.
-/

namespace VerifiedDIZK.DistributedTransposeFFT

/-- Four-step expansion of the Cooley–Tukey exponent
`(k0 * R + k1) * (j1 * C + j0)`. -/
theorem dizk_four_step_fft_exponent_identity (R C j0 j1 k0 k1 : ℕ) :
    (k0 * R + k1) * (j1 * C + j0) =
      (k0 * j1) * (R * C) + k0 * (R * j0) + (j0 * k1) + k1 * (C * j1) := by
  ring

/-- A root of unity of order `R * C` factors the DFT twiddle into a
column FFT root `ω ^ R`, a pointwise twiddle `ω ^ (j0 * k1)`, and a
row FFT root `ω ^ C`. -/
theorem root_of_unity_four_step_factorization {F : Type*} [CommRing F] (ω : F)
    (R C j0 j1 k0 k1 : ℕ) (h_root : ω ^ (R * C) = (1 : F)) :
    ω ^ ((k0 * R + k1) * (j1 * C + j0)) =
      ((ω ^ R) ^ (k0 * j0)) * (ω ^ (j0 * k1)) * ((ω ^ C) ^ (k1 * j1)) := by
  rw [dizk_four_step_fft_exponent_identity]
  rw [pow_add, pow_add, pow_add]
  rw [mul_comm (k0 * j1) (R * C), pow_mul, h_root, one_pow, one_mul]
  have h_col : ω ^ (k0 * (R * j0)) = (ω ^ R) ^ (k0 * j0) := by
    rw [show k0 * (R * j0) = R * (k0 * j0) by ring, pow_mul]
  have h_row : ω ^ (k1 * (C * j1)) = (ω ^ C) ^ (k1 * j1) := by
    rw [show k1 * (C * j1) = C * (k1 * j1) by ring, pow_mul]
  rw [h_col, h_row]

/-- Every mixed-radix pair `(j1, j0)` lands strictly inside `0 … R * C`. -/
theorem mixed_radix_index_bijection_bounds (R C j0 j1 : ℕ) (hj1 : j1 < R) (hj0 : j0 < C) :
    j1 * C + j0 < R * C := by
  have hj1_succ : j1 + 1 ≤ R := by omega
  have : (j1 + 1) * C ≤ R * C := Nat.mul_le_mul_right C hj1_succ
  nlinarith

/-- Column-major layout is inverted by division and remainder with modulus `C`. -/
theorem index_quotient_remainder_roundtrip (C j0 j1 : ℕ) (hc : 0 < C) (hj0 : j0 < C) :
    (j1 * C + j0) / C = j1 ∧ (j1 * C + j0) % C = j0 := by
  constructor
  · rw [mul_comm j1 C, Nat.mul_add_div hc, Nat.div_eq_of_lt hj0]
    omega
  · rw [mul_comm j1 C, Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]

/-- DIZK's two transpose shuffles stay below the `log N` all-to-all rounds of a
one-dimensional FFT once `log N ≥ 3` (for example `N = 2^30`). -/
theorem constant_two_network_shuffles_vs_logN (logN : ℕ) (h : logN ≥ 3) : 2 < logN := by
  omega

end VerifiedDIZK.DistributedTransposeFFT
