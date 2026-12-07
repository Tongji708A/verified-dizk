# Verified DIZK Distributed Zero-Knowledge Proof System in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-dizk/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dizk/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *DIZK: A Distributed Zero Knowledge Proof System* by Howard Wu, Wenting Zheng, Alessandro Chiesa, Raluca Ada Popa, and Ion Stoica (27th USENIX Security Symposium — USENIX Security 2018, pp. 675–692), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DIZK** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact 4-Step Distributed FFT Exponent Decomposition (`DistributedTransposeFFT.lean`)**: Proves `(k0 * R + k1) * (j1 * C + j0) = (k0 * j1) * (R * C) + k0 * (R * j0) + (j0 * k1) + k1 * (C * j1)`, so modulo `ω^{R·C} = 1` the length-`R·C` DFT splits cleanly into length-`R` inner DFTs, twiddle `ω^{j_0 k_1}`, matrix transpose, and length-`C` outer DFTs!
- **Exact Distributed MSM Partitioning (`PartitionedMSMAggregation.lean`)**: Proves `∑_{p < P} ∑_{b < B} f(p * B + b) = ∑_{i < P * B} f(i)` across arbitrary `P` executors and chunk size `B`!
- **Billion-Gate Sublinear Per-Node Memory (`PerWorkerMemoryScaling.lean`)**: Proves `(N / P) * bytesPerGate` fits inside `16 GB` worker RAM when single-node `N * bytesPerGate = 512 GB` would OOM!
- **Missing-Twiddle-Factor 2D FFT Failure Counterexample (`DIZKSoundnessExtractor.lean`)**: Proves an explicit `N = 4 = 2 × 2` DFT counterexample over `ℤ` (`ω = 2 mod 5`, `2^4 ≡ 1 mod 5`) where omitting the middle twiddle factor `ω^{j_0 · k_1}` produces the WRONG polynomial evaluation at `k = 1`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DIZK's 2D four-step distributed FFT factoring `ω^{k · j}` over `N = R · C` (`j = j_1 C + j_0`, `k = k_0 R + k_1`) into column FFTs, twiddle multiplication `ω^{j_0 k_1}`, transpose shuffle, and row FFTs! | `dizk_four_step_fft_exponent_identity`, `root_of_unity_four_step_factorization`, `mixed_radix_index_bijection_bounds`, `index_quotient_remainder_roundtrip`, `constant_two_network_shuffles_vs_logN` | [`DistributedTransposeFFT.lean`](VerifiedDIZK/DistributedTransposeFFT.lean) |
| Distributed Multi-Scalar Multiplication (`MSM`) splitting `∑_{i < P·B} s_i · G_i = ∑_{p < P} (∑_{b < B} s_{p·B + b} · G_{p·B + b})` across `P` Spark executors with `O(P)` coordinator merge | `distributed_msm_partition_equals_monolithic_msm`, `coordinator_final_merge_touches_only_P_group_elements`, `concrete_128_executors_billion_bases_coordinator_merge`, `scalar_linearity_inside_partition`, `empty_tail_padding_zero_scalars_neutral` | [`PartitionedMSMAggregation.lean`](VerifiedDIZK/PartitionedMSMAggregation.lean) |
| DIZK's `O(N / P)` per-executor RAM footprint overcoming the single-machine `~10^7`-gate RAM wall to prove `10^9+` R1CS gates | `billion_gates_ooms_single_64gb_machine_fits_in_128_executors`, `exact_divisible_worker_memory_scales_inversely`, `more_executors_strictly_reduce_per_node_memory`, `transpose_shuffle_total_bytes_linear_in_N`, `crs_chunk_size_matches_partition_B` | [`PerWorkerMemoryScaling.lean`](VerifiedDIZK/PerWorkerMemoryScaling.lean) |
| Omitted inter-stage twiddle factor `ω^{j_0 · k_1}` bug counterexample (pure 2D column-then-row DFT without twiddle disagrees with 1D length-`N` DFT!) and partition-boundary drop detection | `omega_two_is_primitive_fourth_root_mod_five`, `omitting_middle_twiddle_factor_corrupts_distributed_fft`, `four_step_with_twiddle_matches_all_4_frequencies_mod_5`, `dropped_executor_msm_partition_breaks_snark_verification`, `wrong_transpose_row_major_vs_col_major_swaps_frequencies` | [`DIZKSoundnessExtractor.lean`](VerifiedDIZK/DIZKSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why 2D Distributed FFT Fails Without the Cross-Index Twiddle Phase `ω^{j_0 · k_1}` ([`DIZKSoundnessExtractor.lean`](VerifiedDIZK/DIZKSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike 2D spatial image FFT (which transforms a genuinely bivariate polynomial `P(X, Y)`), zkSNARK QAP proving transforms a **univariate** degree-`R·C` polynomial `P(X)` reshaped into an `R × C` distributed RDD!
   - **Our Solution**: We machine-check both the exact exponent identity `(k_0 R + k_1)(j_1 C + j_0) mod (R·C) ≡ R(k_0 j_0) + j_0 k_1 + C(k_1 j_1)` AND a concrete `N = 4` (`𝔽_5`, `ω = 2`) counterexample where skipping `ω^{j_0 k_1}` corrupts `P(ω^1)`!
2. **Single-Shuffle Network Bottleneck in Distributed QAP Proving ([`PerWorkerMemoryScaling.lean`](VerifiedDIZK/PerWorkerMemoryScaling.lean))**:
   - **Open Problem During Verification**: Standard `log_2 N`-stage radix-2 butterfly FFT across a cluster triggers `log_2 N = 30` full-network Spark shuffles!
   - **Our Solution**: DIZK's 2D matrix-transpose layout requires only **2** network shuffles regardless of `N = R · C` (`2 < 30`).

## Scope

This repository mechanizes DIZK's 4-step distributed transpose-FFT exponent factorization, partitioned MSM equivalence, per-worker RAM bounds, and missing-twiddle `N = 4` DFT counterexamples.

## Axiom Audit

[`VerifiedDIZK/Audit/Axioms.lean`](VerifiedDIZK/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDIZK/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_dizk,
  author       = {Xu, Hao},
  title        = {{Verified DIZK}: A {Lean~4} Formalization of Distributed Two-Stage Cooley-Tukey Matrix-Transpose FFT, Partitioned Multi-Scalar Multiplication Reduction, Sublinear Per-Executor Memory Scaling, and Omitted-Twiddle-Factor Corruption Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-dizk}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *DIZK: A Distributed Zero Knowledge Proof System* by Howard Wu, Wenting Zheng, Alessandro Chiesa, Raluca Ada Popa, and Ion Stoica (27th USENIX Security Symposium — USENIX Security 2018, pp. 675–692). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
