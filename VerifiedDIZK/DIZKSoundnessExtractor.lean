import Mathlib.Data.Int.Basic

/-!
# DIZK soundness extractor: missing twiddle factor

DIZK (Wu, Zheng, Chiesa, Popa, Stoica, USENIX Security 2018) evaluates a
degree-`< N` polynomial by a two-dimensional Cooley–Tukey FFT with
`N = R * C`. For `N = 4 = 2 * 2` the field `ℤ / 5ℤ` is modeled by integer
remainder modulo `5`. The element `ω = 2` is a primitive 4th root of unity:

`2 ^ 1 = 2`, `2 ^ 2 = 4`, `2 ^ 3 = 3`, `2 ^ 4 = 16 ≡ 1 (mod 5)`.

Indexing uses `j = C * j1 + j0` and `k = R * k0 + k1`. The honest four-step
factor at a single coefficient is

`a * (ω ^ C) ^ (k0 * j0) * ω ^ (j0 * k1) * (ω ^ R) ^ (k1 * j1)`.

Replacing the cross-index twiddle `ω ^ (j0 * k1)` by `1` changes QAP
evaluations. A dropped executor MSM share and a swapped transpose layout
are recorded as separate breaks.
-/

namespace VerifiedDIZK.DIZKSoundnessExtractor

/-- `ω = 2` has order exactly `4` modulo `5`. -/
theorem omega_two_is_primitive_fourth_root_mod_five :
    ((2 : ℤ) ^ 1) % 5 = 2 ∧
    ((2 : ℤ) ^ 2) % 5 = 4 ∧
    ((2 : ℤ) ^ 3) % 5 = 3 ∧
    ((2 : ℤ) ^ 4) % 5 = 1 := by
  decide

/-- On `P(X) = X` at frequency `k = 1` (`k0 = 0`, `k1 = 1`), the honest
four-step value is `2`, while dropping `ω ^ (j0 * k1)` yields `1`. -/
theorem omitting_middle_twiddle_factor_corrupts_distributed_fft :
    ((2 : ℤ) % 5 = 2) ∧
    ((1 * ((2 : ℤ) ^ 2) ^ (0 * 1) * (2 : ℤ) ^ (1 * 1) * ((2 : ℤ) ^ 2) ^ (1 * 0)) % 5 = 2) ∧
    ((1 * ((2 : ℤ) ^ 2) ^ (0 * 1) * (1 : ℤ) * ((2 : ℤ) ^ 2) ^ (1 * 0)) % 5 = 1) ∧
    ((1 * ((2 : ℤ) ^ 2) ^ (0 * 1) * (1 : ℤ) * ((2 : ℤ) ^ 2) ^ (1 * 0)) % 5 ≠
      (1 * ((2 : ℤ) ^ 2) ^ (0 * 1) * (2 : ℤ) ^ (1 * 1) * ((2 : ℤ) ^ 2) ^ (1 * 0)) % 5) := by
  decide

/-- Honest four-step sum for `P(X) = 1 + 2 X + 3 X ^ 2 + 4 X ^ 3` agrees with
the one-dimensional DFT at every frequency `k = 2 * k0 + k1` with
`k0, k1 ∈ {0, 1}`, reduced modulo `5`. -/
theorem four_step_with_twiddle_matches_all_4_frequencies_mod_5 :
    ∀ k0 k1 : ℕ, (k0 = 0 ∨ k0 = 1) → (k1 = 0 ∨ k1 = 1) →
      ((1 * ((2 : ℤ) ^ 2) ^ (k0 * 0) * (2 : ℤ) ^ (0 * k1) * ((2 : ℤ) ^ 2) ^ (k1 * 0)
        + 2 * ((2 : ℤ) ^ 2) ^ (k0 * 1) * (2 : ℤ) ^ (1 * k1) * ((2 : ℤ) ^ 2) ^ (k1 * 0)
        + 3 * ((2 : ℤ) ^ 2) ^ (k0 * 0) * (2 : ℤ) ^ (0 * k1) * ((2 : ℤ) ^ 2) ^ (k1 * 1)
        + 4 * ((2 : ℤ) ^ 2) ^ (k0 * 1) * (2 : ℤ) ^ (1 * k1) * ((2 : ℤ) ^ 2) ^ (k1 * 1)) % 5
      =
      (1 + 2 * (2 : ℤ) ^ (2 * k0 + k1)
        + 3 * (2 : ℤ) ^ (2 * (2 * k0 + k1))
        + 4 * (2 : ℤ) ^ (3 * (2 * k0 + k1))) % 5) := by
  intro k0 k1 hk0 hk1
  rcases hk0 with rfl | rfl
  · rcases hk1 with rfl | rfl <;> decide
  · rcases hk1 with rfl | rfl <;> decide

/-- Dropping a nonzero partial MSM point from executor `P - 1` changes the sum. -/
theorem dropped_executor_msm_partition_breaks_snark_verification
    (partialSum partLast : ℤ) (h : partLast ≠ 0) :
    partialSum ≠ partialSum + partLast := by
  omega

/-- Row-major frequency `k0 * C + k1` and column-major frequency `k1 * R + k0`
disagree for `R = C = 2`, `k0 = 0`, `k1 = 1`. -/
theorem wrong_transpose_row_major_vs_col_major_swaps_frequencies :
    (0 : ℕ) * 2 + 1 ≠ 1 * 2 + (0 : ℕ) := by
  decide

end VerifiedDIZK.DIZKSoundnessExtractor
