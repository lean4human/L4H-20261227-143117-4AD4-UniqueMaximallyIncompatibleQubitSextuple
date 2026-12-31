/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleCoords

open scoped Matrix
open Finset

namespace Sextuple

noncomputable section

def referencePlane : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0],
    ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0],
    ![0, 0, 1]]

theorem referencePlane_orthogonal : referencePlane.transpose * referencePlane = 1 := by
  have hs : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [one_div] at hs
  ext i j
  change (∑ k : Fin 3, referencePlane k i * referencePlane k j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [referencePlane, Fin.sum_univ_three] <;> nlinarith

def coordinateAxis (i : Fin 6) : Fin 3 → ℝ :=
  referencePlane.mulVec ((1 / Real.sqrt 2 : ℝ) • blochReference i)

theorem coordinateAxis_0 : coordinateAxis 0 = ![1, 0, 0] := by
  have hs : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [one_div] at hs
  ext i
  fin_cases i <;>
    norm_num [coordinateAxis, referencePlane, blochReference, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.smul_apply]; nlinarith

theorem coordinateAxis_1 : coordinateAxis 1 = ![0, 1, 0] := by
  have hs : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [one_div] at hs
  ext i
  fin_cases i <;>
    norm_num [coordinateAxis, referencePlane, blochReference, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.smul_apply]; nlinarith

theorem coordinateAxis_signs (s t : Bool) :
    ∃ (j : Fin 6) (z : Bool),
      ![blochSign s / 2, blochSign t / 2, 1 / Real.sqrt 2] = blochSign z • coordinateAxis j := by
  have hs : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [one_div] at hs
  cases s <;> cases t
  · refine ⟨3, false, ?_⟩
    ext i
    fin_cases i <;> norm_num [coordinateAxis, referencePlane, blochReference, blochSign,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> nlinarith
  · refine ⟨5, false, ?_⟩
    ext i
    fin_cases i <;> norm_num [coordinateAxis, referencePlane, blochReference, blochSign,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> nlinarith
  · refine ⟨4, true, ?_⟩
    ext i
    fin_cases i <;> norm_num [coordinateAxis, referencePlane, blochReference, blochSign,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> nlinarith
  · refine ⟨2, true, ?_⟩
    ext i
    fin_cases i <;> norm_num [coordinateAxis, referencePlane, blochReference, blochSign,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> nlinarith

end

end Sextuple
