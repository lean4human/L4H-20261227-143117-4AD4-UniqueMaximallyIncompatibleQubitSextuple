/-
Adapted NOTICE from the Apache-2.0 source distribution:
Five Binary Qubit Measurements: Exact Vector Threshold and Optimizers in Lean4.
Author of the five-setting contribution: Amos J. Maley.
Derived from Maximally incompatible dichotomic qubit measurements, by
Ion Nechita and Monique Laurent, distributed under Apache-2.0.
https://github.com/inechita/maximally-incompatible-dichotomic-qubit-measurements/tree/e199bf0aa60b2232de5bb1f2b813313bcf6ba0d6
The inherited Lean modules include CutSix. Amos J. Maley updated the overview,
library dependencies and audit for the five-setting result; prior proofs are unchanged.
This derivative restricts the hypothesis to the three finite facet shapes and
partitions closed certificates to use default Lean limits, by Codex gpt-6.1-sol.
Original NOTICE:
https://github.com/somamaley-ux/qubit-five-setting-threshold-lean/blob/fe590751826c615e8626f111e360993da5062548/NOTICE
Apache-2.0 license text is distributed in docs/licenses/trureturing-Apache-2.0.txt.
-/
/-
Adapted from Ion Nechita and Monique Laurent, inherited unchanged in the
Amos J. Maley supplement at fe590751826c615e8626f111e360993da5062548.
Original license Apache-2.0, retained in the source evidence.
Finite-family and default-budget adaptation: Codex gpt-6.1-sol, 2026-12-31.
-/
import CutSix.Convex
import CutSix.Data0
import CutSix.Data1
import CutSix.Data2
import CutSix.Data3
import CutSix.Data4
import CutSix.Data5
import CutSix.Data6
import CutSix.Data7
import CutSix.Data8
import CutSix.Data9
import CutSix.Data10
import CutSix.Data11
import CutSix.Data12
import CutSix.Data13
import CutSix.Data14
import CutSix.Data15

namespace CutSix

lemma mclaim_last : MClaim (mask 1688) := by
  have h0 : ∀ j < 1, MClaim (mask j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact mclaim_zero
  have h1 : ∀ j < 105, MClaim (mask j) := by
    have := chunkOK_sound data0 1 data0_ok h0
    rwa [data0_length] at this
  have h2 : ∀ j < 211, MClaim (mask j) := by
    have := chunkOK_sound data1 105 data1_ok h1
    rwa [data1_length] at this
  have h3 : ∀ j < 317, MClaim (mask j) := by
    have := chunkOK_sound data2 211 data2_ok h2
    rwa [data2_length] at this
  have h4 : ∀ j < 418, MClaim (mask j) := by
    have := chunkOK_sound data3 317 data3_ok h3
    rwa [data3_length] at this
  have h5 : ∀ j < 519, MClaim (mask j) := by
    have := chunkOK_sound data4 418 data4_ok h4
    rwa [data4_length] at this
  have h6 : ∀ j < 624, MClaim (mask j) := by
    have := chunkOK_sound data5 519 data5_ok h5
    rwa [data5_length] at this
  have h7 : ∀ j < 724, MClaim (mask j) := by
    have := chunkOK_sound data6 624 data6_ok h6
    rwa [data6_length] at this
  have h8 : ∀ j < 827, MClaim (mask j) := by
    have := chunkOK_sound data7 724 data7_ok h7
    rwa [data7_length] at this
  have h9 : ∀ j < 933, MClaim (mask j) := by
    have := chunkOK_sound data8 827 data8_ok h8
    rwa [data8_length] at this
  have h10 : ∀ j < 1039, MClaim (mask j) := by
    have := chunkOK_sound data9 933 data9_ok h9
    rwa [data9_length] at this
  have h11 : ∀ j < 1150, MClaim (mask j) := by
    have := chunkOK_sound data10 1039 data10_ok h10
    rwa [data10_length] at this
  have h12 : ∀ j < 1260, MClaim (mask j) := by
    have := chunkOK_sound data11 1150 data11_ok h11
    rwa [data11_length] at this
  have h13 : ∀ j < 1368, MClaim (mask j) := by
    have := chunkOK_sound data12 1260 data12_ok h12
    rwa [data12_length] at this
  have h14 : ∀ j < 1478, MClaim (mask j) := by
    have := chunkOK_sound data13 1368 data13_ok h13
    rwa [data13_length] at this
  have h15 : ∀ j < 1590, MClaim (mask j) := by
    have := chunkOK_sound data14 1478 data14_ok h14
    rwa [data14_length] at this
  have h16 : ∀ j < 1689, MClaim (mask j) := by
    have := chunkOK_sound data15 1590 data15_ok h15
    rwa [data15_length] at this
  exact h16 1688 (by norm_num)

theorem mem_convexHull_of_hypermetric {C : Fin 6 → Fin 6 → ℝ}
    (hdiag : ∀ i, C i i = 1) (hsymm : ∀ i j, C i j = C j i)
    (hC : ∀ b : Fin 6 → ℤ, ValidFacet b →
      (∃ ε : Fin 6 → ℤˣ, ∑ i, (ε i : ℤ) * b i = 1) →
      1 ≤ ∑ i, ∑ j, (b i : ℝ) * b j * C i j) :
    C ∈ convexHull ℝ (Set.range signMat) :=
  mem_convexHull_of_hypermetric_from_claim mclaim_last hdiag hsymm hC

end CutSix
