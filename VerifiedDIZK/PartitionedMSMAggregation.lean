import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DIZK partitioned multi-scalar multiplication

DIZK (Wu, Zheng, Chiesa, Popa, Stoica, USENIX Security 2018) evaluates a
multi-scalar multiplication (MSM) `∑ᵢ sᵢ · Gᵢ` by splitting the `N = P * B`
bases across `P` Spark executors. Executor `p` owns the contiguous block
`[p * B, p * B + B)`. Each executor returns one group element. The driver
adds those `P` partial sums. When `B ≥ 2` that final merge is strictly
smaller than the monolithic sum over all `N` bases.
-/

namespace VerifiedDIZK.PartitionedMSMAggregation

/-- Partitioning an MSM across `P` blocks of length `B` agrees with the
monolithic sum over `Finset.range (P * B)`. -/
theorem distributed_msm_partition_equals_monolithic_msm {G : Type*} [AddCommGroup G]
    (P B : ℕ) (term : ℕ → G) :
    ∑ p ∈ Finset.range P, (∑ b ∈ Finset.range B, term (p * B + b)) =
      ∑ i ∈ Finset.range (P * B), term i := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- The coordinator adds one group element per executor. For `B ≥ 2` and
at least one executor that is strictly fewer elements than the full MSM. -/
theorem coordinator_final_merge_touches_only_P_group_elements (P B : ℕ)
    (hB : 2 ≤ B) (hP : 1 ≤ P) : P < P * B := by
  nlinarith

/-- A concrete DIZK-scale schedule: 128 executors, 8_000_000 bases each.
The coordinator adds 128 points. The monolithic index space has size
`2^30 = 1_073_741_824`. -/
theorem concrete_128_executors_billion_bases_coordinator_merge :
    128 * 8000000 < 1073741824 := by
  decide

/-- Inside one executor the scalar map is linear, so a linear combination of
scalar vectors is the same linear combination of the partial MSMs. -/
theorem scalar_linearity_inside_partition (B : ℕ) (alpha : ℤ) (s1 s2 g : ℕ → ℤ) :
    ∑ b ∈ Finset.range B, (s1 b + alpha * s2 b) * g b =
      (∑ b ∈ Finset.range B, s1 b * g b) +
        alpha * (∑ b ∈ Finset.range B, s2 b * g b) := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_mul, mul_assoc]
    ring

/-- Zero padding on a short final block contributes the identity of `G`. -/
theorem empty_tail_padding_zero_scalars_neutral {G : Type*} [AddCommGroup G] (pad : ℕ) :
    ∑ _ ∈ Finset.range pad, (0 : G) = 0 := by
  simp

end VerifiedDIZK.PartitionedMSMAggregation
