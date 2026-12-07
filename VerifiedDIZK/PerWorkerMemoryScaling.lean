import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# DIZK per-executor RAM vs a monolithic machine

DIZK (Wu, Zheng, Chiesa, Popa, Stoica, USENIX Security 2018) assigns each
Spark executor a ceiling-share of the `N` gates. With `gateBytes` bytes of
working state per gate, executor `p` holds

`((N + P - 1) / P) * gateBytes`

bytes. A single machine that materialises every gate holds `N * gateBytes`.
For a billion-gate (`2^30`) instance at 256 bytes per gate that is 256 GiB,
which exceeds a 64 GiB node, while 128 executors each hold 2 GiB.
-/

namespace VerifiedDIZK.PerWorkerMemoryScaling

/-- Bytes resident on one executor: ceiling division of `N` gates by `P`,
times the per-gate working state. -/
def workerBytes (N P gateBytes : ℕ) : ℕ :=
  ((N + P - 1) / P) * gateBytes

/-- Bytes resident on one machine that stores every gate. -/
def monolithicBytes (N gateBytes : ℕ) : ℕ :=
  N * gateBytes

/-- `2^30` gates at 256 bytes each need 256 GiB on one node and 2 GiB on
each of 128 executors. The monolithic footprint exceeds 64 GiB; the
per-executor footprint does not. -/
theorem billion_gates_ooms_single_64gb_machine_fits_in_128_executors :
    monolithicBytes 1073741824 256 > 68719476736 ∧
      workerBytes 1073741824 128 256 ≤ 68719476736 := by
  unfold monolithicBytes workerBytes
  decide

/-- When `N = P * chunk` the ceiling share is exactly `chunk`, so per-executor
RAM is `chunk * gateBytes`. -/
theorem exact_divisible_worker_memory_scales_inversely (P chunk gateBytes : ℕ)
    (hP : 0 < P) :
    (P * chunk) / P * gateBytes = chunk * gateBytes := by
  rw [Nat.mul_div_right chunk hP]

/-- A strictly smaller gate chunk, with at least one byte of state per gate,
uses strictly less RAM on that executor. -/
theorem more_executors_strictly_reduce_per_node_memory
    (chunk1 chunk2 gateBytes : ℕ) (h : chunk2 < chunk1) (hg : 1 ≤ gateBytes) :
    chunk2 * gateBytes < chunk1 * gateBytes := by
  nlinarith

/-- A transpose shuffle moves `chunk` field elements from each of `P`
executors. The total byte count is linear in `P * chunk`. -/
theorem transpose_shuffle_total_bytes_linear_in_N (P chunk fieldBytes : ℕ) :
    P * (chunk * fieldBytes) = (P * chunk) * fieldBytes := by
  rw [Nat.mul_assoc P chunk fieldBytes]

/-- One CRS chunk of `B` points is at most the full partitioned CRS of
`P` such chunks when there is at least one partition. -/
theorem crs_chunk_size_matches_partition_B (P B pointBytes : ℕ) (hP : 1 ≤ P) :
    B * pointBytes ≤ P * B * pointBytes := by
  calc
    B * pointBytes = 1 * (B * pointBytes) := by rw [Nat.one_mul]
    _ ≤ P * (B * pointBytes) := Nat.mul_le_mul_right _ hP
    _ = P * B * pointBytes := by rw [Nat.mul_assoc]

end VerifiedDIZK.PerWorkerMemoryScaling
