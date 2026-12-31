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
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.PosDef
import CutSix.Sound

namespace CutSix

/-- **Dual form of the facet description of `CUT₆`.**  If all cuts of the weight matrix `W` are
nonnegative, then `W` pairs nonnegatively with every hypermetric `D`. -/
theorem pair_nonneg_from_claim (last : MClaim (mask 1688)) {W D : Fin 6 → Fin 6 → ℝ} (hD : Hyp D)
    (hW : ∀ S : Fin 6 → Bool, 0 ≤ cutVal S W) : 0 ≤ pair W D := by
  refine last D W hD (fun m _ => hW _) fun m hm hT => ?_
  have h : ∀ m < 32, tb (mask 1688) m = true → m = 0 := by decide +kernel
  obtain rfl := h m hm hT
  unfold cutVal
  simp [cutSet]

/-- The rank-one sign matrix `ε εᵀ`. -/
def signMat (ε : Fin 6 → ℤˣ) (i j : Fin 6) : ℝ := ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)

lemma unit_sq (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- **`CUT₆` is described by the hypermetric inequalities.**  A symmetric matrix with unit diagonal
satisfying `bᵀ C b ≥ 1` for every integer vector `b` having a signed sum equal to `1` is a convex
combination of the sign matrices `ε εᵀ`. -/
theorem mem_convexHull_of_hypermetric_from_claim (last : MClaim (mask 1688)) {C : Fin 6 → Fin 6 → ℝ} (hdiag : ∀ i, C i i = 1)
    (hsymm : ∀ i j, C i j = C j i)
    (hC : ∀ b : Fin 6 → ℤ, ValidFacet b → (∃ ε : Fin 6 → ℤˣ, ∑ i, (ε i : ℤ) * b i = 1) →
      1 ≤ ∑ i, ∑ j, (b i : ℝ) * b j * C i j) :
    C ∈ convexHull ℝ (Set.range signMat) := by
  by_contra hnot
  have hcl : IsClosed (convexHull ℝ (Set.range signMat)) :=
    (Set.finite_range signMat).isClosed_convexHull ℝ
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hnot
  -- `f` is given by a weight matrix `w`
  set w : Fin 6 → Fin 6 → ℝ := fun i j => f (Pi.single i (Pi.single j 1)) with hw
  have hfw : ∀ A : Fin 6 → Fin 6 → ℝ, f A = ∑ i, ∑ j, w i j * A i j := by
    intro A
    have hA : A = ∑ i, ∑ j, A i j • (Pi.single i (Pi.single j (1 : ℝ)) : Fin 6 → Fin 6 → ℝ) := by
      funext k l
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul, smul_eq_mul, hw]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- a maximising sign vector
  obtain ⟨ε, -, hε⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6 → ℤˣ))
    (fun ε => f (signMat ε)) Finset.univ_nonempty
  have hlt : f (signMat ε) < f C := (hf1 _ (subset_convexHull ℝ _ ⟨ε, rfl⟩)).trans hf2
  -- switch by `ε`
  have key := pair_nonneg_from_claim last (W := fun i j => w i j * signMat ε i j)
    (D := fun i j => 1 - signMat ε i j * C i j) ?_ ?_
  · have : pair (fun i j => w i j * signMat ε i j) (fun i j => 1 - signMat ε i j * C i j)
        = f (signMat ε) - f C := by
      rw [hfw, hfw]
      unfold pair
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : signMat ε i j * signMat ε i j = 1 := by
        unfold signMat
        linear_combination ((ε j : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * unit_sq (ε i) + unit_sq (ε j)
      linear_combination -(w i j * C i j) * h1
    rw [this] at key
    linarith

  · refine ⟨fun i => ?_, fun i j => ?_, fun b valid hb => ?_⟩
    · simp only [signMat, unit_sq, hdiag]; norm_num
    · simp only [signMat, hsymm i j]; ring
    · have h1 := hC (fun i => (ε i : ℤ) * b i) (valid.switch ε) ⟨ε, by
        rw [← hb]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc]
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩
      have h2 : ∑ i, ∑ j, (b i : ℝ) * b j * (1 - signMat ε i j * C i j)
          = (∑ i, (b i : ℝ)) * (∑ j, (b j : ℝ))
            - ∑ i, ∑ j, (((ε i : ℤ) * b i : ℤ) : ℝ) * (((ε j : ℤ) * b j : ℤ) : ℝ) * C i j := by
        rw [Finset.sum_mul_sum]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold signMat
        push_cast; ring
      have h3 : (∑ i, (b i : ℝ)) = 1 := by exact_mod_cast hb
      rw [h2, h3]
      linarith
  · intro S
    have h1 := hε (fun i => if S i then -ε i else ε i) (Finset.mem_univ _)
    have h2 : f (signMat ε) - f (signMat fun i => if S i then -ε i else ε i)
        = 2 * cutVal S (fun i j => w i j * signMat ε i j) := by
      rw [hfw, hfw]
      unfold cutVal
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold signMat
      cases h : S i <;> cases h' : S j <;> simp [h, h'] <;> ring
    linarith


end CutSix
