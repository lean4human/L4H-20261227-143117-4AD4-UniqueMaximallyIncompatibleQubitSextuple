/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleGram

open scoped Matrix
open Finset

namespace Sextuple

def basisMatrix (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![a, b, a ⨯₃ b] j i

theorem basisMatrix_orthogonal (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (basisMatrix a b).transpose * basisMatrix a b = 1 := by
  have hba : b ⬝ᵥ a = 0 := (dotProduct_comm b a).trans hab
  have hc : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 := by
    rw [cross_dot_cross, ha, hb, hab, hba]
    norm_num
  ext i j
  change (![a, b, a ⨯₃ b] i) ⬝ᵥ (![a, b, a ⨯₃ b] j) = _
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hab, hba, hc, dotProduct_comm]

theorem coords_preserve_dot (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B * B.transpose = 1)
    (u v : Fin 3 → ℝ) : (B.transpose *ᵥ u) ⬝ᵥ (B.transpose *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]

theorem coords_neg (B : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    B.transpose *ᵥ (-u) = -(B.transpose *ᵥ u) := Matrix.mulVec_neg _ _

theorem orthogonal_other_coords (a b x : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0)
    (hx : x ⬝ᵥ x = 1)
    (hxa : (a ⬝ᵥ x)^2 = 1 / 4) (hxb : (b ⬝ᵥ x)^2 = 1 / 4) :
    let y := (basisMatrix a b).transpose *ᵥ x
    (y 0)^2 = 1 / 4 ∧ (y 1)^2 = 1 / 4 ∧ (y 2)^2 = 1 / 2 := by
  dsimp only
  let B := basisMatrix a b
  have ht := basisMatrix_orthogonal a b ha hb hab
  have hh : B * B.transpose = 1 := by
    have : B.transpose * B = 1 := ht
    exact mul_eq_one_comm.mp this
  let y := B.transpose *ᵥ x
  have hu : y ⬝ᵥ y = 1 := (coords_preserve_dot B hh x x).trans hx
  have hx0 : y 0 ^ 2 = 1 / 4 := hxa
  have hx1 : y 1 ^ 2 = 1 / 4 := hxb
  refine ⟨hx0, hx1, ?_⟩
  rw [Matrix.vec3_dotProduct] at hu
  change y 2 ^ 2 = 1 / 2
  nlinarith

end Sextuple
