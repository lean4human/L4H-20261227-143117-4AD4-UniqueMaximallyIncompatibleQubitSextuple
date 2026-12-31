/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleClassify

open scoped Matrix
open Finset

namespace Sextuple

abbrev Sign := Fin 6 → Bool
abbrev Gram := Matrix (Fin 6) (Fin 6) ℝ

def signMatrix (s : Sign) : Gram := fun i j => blochSign (s i) * blochSign (s j)

def IsCut (C : Gram) : Prop :=
  ∃ w : Sign → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    C = ∑ s, w s • signMatrix s

def pairing (A B : Gram) : ℝ := ∑ i, ∑ j, A i j * B i j

noncomputable def contraction (u : Fin 6 → Fin 3 → ℝ) : Gram :=
  (1 / 3 : ℝ) • 1 + (2 / 3 : ℝ) • gram u

def axisGram (u : Fin 6 → Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  ∑ i, u i k * u i l

theorem pairing_sign (u : Fin 6 → Fin 3 → ℝ) (s : Sign) :
    pairing (signMatrix s) (gram u) =
      blochDot (blochSignedSum s u) (blochSignedSum s u) := by
  simp only [pairing, signMatrix, gram_apply, blochDot, blochSignedSum]
  simp_rw [sum_mul_sum, mul_sum]
  calc
    (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 3,
      blochSign (s i) * blochSign (s j) * (u i k * u j k)) =
        ∑ k : Fin 3, ∑ i : Fin 6, ∑ j : Fin 6,
          blochSign (s i) * blochSign (s j) * (u i k * u j k) := by
      simp_rw [sum_comm (s := (univ : Finset (Fin 6))) (t := (univ : Finset (Fin 3)))]
    _ = _ := by
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring

theorem pairing_cut_bound (u : Fin 6 → Fin 3 → ℝ)
    (h : ∀ s : Sign, blochDot (blochSignedSum s u) (blochSignedSum s u) ≤ 10)
    (C : Gram) (cut : IsCut C) : pairing C (gram u) ≤ 10 := by
  obtain ⟨w, nonneg, sumOne, rfl⟩ := cut
  calc
    pairing (∑ s, w s • signMatrix s) (gram u)
        = ∑ s, w s * pairing (signMatrix s) (gram u) := by
          simp only [pairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_sum]
          simp_rw [sum_comm (s := (univ : Finset (Fin 6))) (t := (univ : Finset Sign))]
          apply sum_congr rfl
          intro s _
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ s, w s * 10 := sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (by rw [pairing_sign]; exact h s) (nonneg s)
    _ = 10 := by rw [← sum_mul, sumOne, one_mul]

theorem pairing_self (u : Fin 6 → Fin 3 → ℝ) :
    pairing (gram u) (gram u) = ∑ k, ∑ l, axisGram u k l ^ 2 := by
  simp only [pairing, gram_apply, blochDot, axisGram, pow_two]
  simp_rw [sum_mul_sum]
  calc
    (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 3, ∑ l : Fin 3,
      (u i k * u j k) * (u i l * u j l)) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 3, ∑ l : Fin 3,
        (u i k * u i l) * (u j k * u j l) := by
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          apply sum_congr rfl; intro k _
          apply sum_congr rfl; intro l _
          ring
    _ = _ := by
      simp_rw [sum_comm (s := (univ : Finset (Fin 6)))
        (t := (univ : Finset (Fin 3)))]

theorem pairing_contraction (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1) :
    pairing (contraction u) (gram u) = 2 + (2 / 3) * pairing (gram u) (gram u) := by
  have hOne : pairing 1 (gram u) = 6 := by
    simp [pairing, Matrix.one_apply, gram_apply, unit]
  simp only [contraction, pairing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at *
  linarith

theorem tight_of_pairing_bound (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (h : pairing (contraction u) (gram u) ≤ 10) :
    columns u * (columns u).transpose = (2 : ℝ) • 1 := by
  have trace : ∑ k, axisGram u k k = 6 := by
    simp only [axisGram]
    rw [sum_comm]
    change ∑ i, blochDot (u i) (u i) = 6
    simp [unit]
  rw [pairing_contraction u unit, pairing_self] at h
  have certificate : ∑ k : Fin 3, ∑ l : Fin 3,
      (axisGram u k l - if k = l then 2 else 0)^2 ≤ 0 := by
    have eqsum : (∑ k : Fin 3, ∑ l : Fin 3,
        (axisGram u k l - if k = l then 2 else 0)^2) =
        (∑ k : Fin 3, ∑ l : Fin 3, axisGram u k l ^ 2) -
          4 * (∑ k : Fin 3, axisGram u k k) + 12 := by
      simp only [Fin.sum_univ_three]
      norm_num; ring
    rw [eqsum, trace]
    linarith
  have allZero : ∀ k l : Fin 3, (axisGram u k l - if k = l then 2 else 0)^2 = 0 := by
    intro k l
    have term := single_le_sum (f := fun j : Fin 3 =>
        (axisGram u k j - if k = j then 2 else 0)^2) (s := univ)
        (fun j _ => sq_nonneg _) (mem_univ l)
    have row := single_le_sum (f := fun i : Fin 3 =>
        ∑ j : Fin 3, (axisGram u i j - if i = j then 2 else 0)^2) (s := univ)
        (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ k)
    exact le_antisymm (term.trans (row.trans certificate)) (sq_nonneg _)
  ext k l
  change axisGram u k l = ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) k l
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sub_eq_zero.mp (by nlinarith [allZero k l])

theorem pairing_tight (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (tight : columns u * (columns u).transpose = (2 : ℝ) • 1) :
    pairing (contraction u) (gram u) = 10 := by
  rw [pairing_contraction u unit, pairing_self]
  have h (k l : Fin 3) : axisGram u k l = if k = l then 2 else 0 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k l) tight
    change axisGram u k l = ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) k l at he
    simpa [Matrix.one_apply, mul_ite] using he
  norm_num [h]

end Sextuple
