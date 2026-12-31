/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleGeometry

open scoped Matrix
open Finset

namespace Sextuple

def columns (u : Fin 6 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  fun k i => u i k

def gram (u : Fin 6 → Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (columns u).transpose * columns u

def GramDiscrete (u : Fin 6 → Fin 3 → ℝ) : Prop :=
  ∀ i j, i ≠ j → (gram u i j)^2 = 0 ∨ (gram u i j)^2 = 1 / 4

theorem gram_apply (u : Fin 6 → Fin 3 → ℝ) (i j : Fin 6) :
    gram u i j = blochDot (u i) (u j) := rfl

theorem gram_symmetric (u : Fin 6 → Fin 3 → ℝ) (i j : Fin 6) :
    gram u i j = gram u j i := by
  simp only [gram_apply, blochDot]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem gram_idempotent (u : Fin 6 → Fin 3 → ℝ)
    (tight : columns u * (columns u).transpose = (2 : ℝ) • 1) :
    gram u * gram u = (2 : ℝ) • gram u := by
  simp only [gram]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (columns u), tight,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

theorem unique_partner (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (tight : columns u * (columns u).transpose = (2 : ℝ) • 1)
    (discrete : GramDiscrete u) (a : Fin 6) :
    ∃! i : Fin 5, gram u a (a.succAbove i) = 0 := by
  have hId := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M a a)
    (gram_idempotent u tight)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, gram_apply u a a, unit a, mul_one] at hId
  have sumSquare : (∑ j : Fin 6, (gram u a j) ^ 2) = 2 := by
    rw [← hId]
    apply sum_congr rfl
    intro j _
    rw [← gram_symmetric u a j, pow_two]
  have sumOther : (∑ j : Fin 5, (gram u a (a.succAbove j)) ^ 2) = 1 := by
    rw [Fin.sum_univ_succAbove _ a, gram_apply, unit a, one_pow] at sumSquare
    linarith
  exact one_zero_per_row _ (fun j => discrete _ _ (Fin.succAbove_ne _ _).symm) sumOther

theorem transfer (U V : Matrix (Fin 3) (Fin 6) ℝ)
    (hU : U * U.transpose = (2 : ℝ) • 1)
    (hV : V * V.transpose = (2 : ℝ) • 1)
    (hG : U.transpose * U = V.transpose * V) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O * V = U := by
  let O := (1 / 2 : ℝ) • (U * V.transpose)
  refine ⟨O, ?_, ?_⟩
  · dsimp only [O]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.transpose, hG, Matrix.mul_assoc V.transpose,
      hV, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hV]
    norm_num [smul_smul]
  · dsimp only [O]
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← hG, ← Matrix.mul_assoc, hU,
      Matrix.smul_mul, Matrix.one_mul]
    norm_num [smul_smul]

end Sextuple
