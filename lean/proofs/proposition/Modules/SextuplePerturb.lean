/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleFacets

open scoped Matrix
open Finset

namespace Sextuple

def perturb (C : Gram) (i j : Fin 6) (t : ℝ) : Gram :=
  fun l m => C l m + if (l = i ∧ m = j) ∨ (l = j ∧ m = i) then t else 0

theorem hyperPerturb (b : Fin 6 → ℝ) (C : Gram) (i j : Fin 6) (hij : i ≠ j) (t : ℝ) :
    hyperValue b (perturb C i j t) = hyperValue b C + (2 * b i * b j) * t := by
  classical
  have cut i' j' :
      (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then t else 0) =
      (if i' = i then if j' = j then t else 0 else 0) +
      (if i' = j then if j' = i then t else 0 else 0) := by
    by_cases h₁ : i' = i <;> by_cases h₂ : i' = j <;>
      by_cases h₃ : j' = i <;> by_cases h₄ : j' = j <;>
      simp_all
  simp_rw [hyperValue, perturb, cut, mul_add, sum_add_distrib, mul_ite, mul_zero]
  simp_rw [Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

theorem pairingPerturb (G C : Gram) (i j : Fin 6) (hij : i ≠ j)
    (symm : G i j = G j i) (t : ℝ) :
    pairing (perturb C i j t) G = pairing C G + (2 * G i j) * t := by
  classical
  have cut i' j' :
      (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then t else 0) =
      (if i' = i then if j' = j then t else 0 else 0) +
      (if i' = j then if j' = i then t else 0 else 0) := by
    by_cases h₁ : i' = i <;> by_cases h₂ : i' = j <;>
      by_cases h₃ : j' = i <;> by_cases h₄ : j' = j <;>
      simp_all
  simp_rw [pairing, perturb, cut, add_mul, sum_add_distrib, ite_mul, zero_mul]
  simp_rw [Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

theorem entry_zero_of_no_active (d : FacetDescription) (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ x, blochDot (u x) (u x) = 1)
    (bound : ∀ s : Sign, blochDot (blochSignedSum s u) (blochSignedSum s u) ≤ 10)
    (i j : Fin 6) (hij : i ≠ j)
    (unused : ∀ f : Facet, hyperValue (facetVector f) (contraction u) = 1 →
      facetVector f i * facetVector f j = 0) :
    gram u i j = 0 := by
  classical
  let C := contraction u
  let gap (f : Facet) := hyperValue (facetVector f) C - 1
  let a (f : Facet) := 2 * facetVector f i * facetVector f j
  let radius (f : Facet) := if gap f = 0 then 1 else gap f / (1 + |a f|)
  have feasible (f : Facet) : 1 ≤ hyperValue (facetVector f) C := by
    change 1 ≤ hyperValue (facetVector f) (contraction u)
    rw [hyperContraction, facetNorm]
    have nonnegative : 0 ≤ ∑ k : Fin 3, (∑ i, facetVector f i * u i k)^2 :=
      sum_nonneg fun k _ => sq_nonneg _
    generalize f.1 = k
    fin_cases k <;> norm_num <;> linarith
  have positive (f : Facet) : 0 < radius f := by
    by_cases h : gap f = 0
    · simp [radius, h]
    · have hpos : 0 < gap f := lt_of_le_of_ne (sub_nonneg.mpr (feasible f)) (Ne.symm h)
      simpa [radius, h] using div_pos hpos (by positivity : 0 < 1 + |a f|)
  let : Nonempty Facet := ⟨(0, Equiv.refl _, fun _ => false)⟩
  have nempty : (univ : Finset Facet).Nonempty := Finset.univ_nonempty
  let ε := univ.inf' nempty radius
  have hε : 0 < ε := (lt_inf'_iff nempty).mpr fun i _ => positive i
  have perturbCut (t : ℝ) (ht : |t| ≤ ε) : IsCut (perturb C i j t) := by
    apply d
    · intro l m
      have sym : C l m = C m l := by
        simp [C, contraction, Matrix.one_apply, eq_comm, gram_symmetric u l m]
      rw [show perturb C i j t l m = C l m +
          (if (l = i ∧ m = j) ∨ (l = j ∧ m = i) then t else 0) from rfl,
        show perturb C i j t m l = C m l +
          (if (m = i ∧ l = j) ∨ (m = j ∧ l = i) then t else 0) from rfl, sym]
      congr 1
      simp only [and_comm (a := m = i), and_comm (a := m = j), or_comm]
    · intro l
      have neq : ¬((l = i ∧ l = j) ∨ (l = j ∧ l = i)) := by
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        exacts [hij h, hij h.symm]
      norm_num [perturb, neq, C, contraction, gram_apply, unit l]
    · intro f
      rw [hyperPerturb (facetVector f) C i j hij]
      change 1 ≤ hyperValue (facetVector f) C + a f * t
      by_cases h : gap f = 0
      · have heq : hyperValue (facetVector f) (contraction u) = 1 := sub_eq_zero.mp h
        have ha : a f = 0 := by
          dsimp only [a]
          rw [mul_assoc, unused f heq, mul_zero]
        rw [ha, zero_mul, add_zero]
        exact feasible f
      · have small : ε ≤ radius f := inf'_le radius (mem_univ f)
        have divBound : ε * (1 + |a f|) ≤ gap f := by
          apply (le_div_iff₀ (by positivity : 0 < 1 + |a f|)).mp
          simpa [radius, h] using small
        have hdiff : |a f * t| ≤ gap f := by
          rw [abs_mul]
          calc
            _ ≤ |a f| * ε := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
            _ ≤ _ := by nlinarith
        have lower := (abs_le.mp hdiff).1
        dsimp only [gap] at lower
        linarith
  have tight := tight_of_original d u unit bound
  have finish (t : ℝ) (h : |t| ≤ ε) : pairing (perturb C i j t) (gram u) ≤ 10 :=
    pairing_cut_bound u bound _ (perturbCut t h)
  have forward := finish ε (by rw [abs_of_pos hε])
  have backward := finish (-ε) (by rw [abs_neg, abs_of_pos hε])
  rw [pairingPerturb _ _ i j hij (gram_symmetric u i j),
    show pairing C (gram u) = 10 from pairing_tight u unit tight] at forward backward
  nlinarith [mul_pos_iff.mp (show 0 < ε * ε by positivity)]

end Sextuple
