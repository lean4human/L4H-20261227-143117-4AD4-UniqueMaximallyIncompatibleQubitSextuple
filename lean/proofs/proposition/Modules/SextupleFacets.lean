/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextuplePairing

open scoped Matrix
open Finset

namespace Sextuple

abbrev Facet := Fin 3 × Equiv.Perm (Fin 6) × Sign

def facetMagnitude (kind : Fin 3) : Fin 6 → ℝ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 1, 0], ![2, 1, 1, 1, 1, 1]] kind

def facetVector (f : Facet) (i : Fin 6) : ℝ :=
  blochSign (f.2.2 i) * facetMagnitude f.1 (f.2.1 i)

def hyperValue (b : Fin 6 → ℝ) (C : Gram) : ℝ :=
  ∑ i, ∑ j, b i * b j * C i j

def FacetDescription : Prop :=
  ∀ C : Gram, (∀ i j, C i j = C j i) → (∀ i, C i i = 1) →
    (∀ f : Facet, 1 ≤ hyperValue (facetVector f) C) → IsCut C

theorem blochSign_sq (s : Bool) : blochSign s ^ 2 = 1 := by
  cases s <;> norm_num [blochSign]

theorem facetNorm (f : Facet) : ∑ i, facetVector f i ^ 2 = ![3, 5, 9] f.1 := by
  simp only [facetVector, mul_pow, blochSign_sq, one_mul]
  rw [Equiv.sum_comp f.2.1 (fun i => facetMagnitude f.1 i ^ 2)]
  generalize f.1 = kind
  fin_cases kind <;> norm_num [facetMagnitude, Fin.sum_univ_six]

theorem hyperContraction (b : Fin 6 → ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    hyperValue b (contraction u) =
      (∑ i, b i ^ 2) / 3 + (2 / 3) * ∑ k : Fin 3, (∑ i, b i * u i k)^2 := by
  have hGram : hyperValue b (gram u) = ∑ k : Fin 3, (∑ i, b i * u i k)^2 := by
    simp only [hyperValue, gram_apply, blochDot, pow_two]
    simp_rw [sum_mul_sum, mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (Fin 6))) (t := (univ : Finset (Fin 3)))]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  have hOne : hyperValue b 1 = ∑ i, b i ^ 2 := by
    simp [hyperValue, Matrix.one_apply, mul_ite, pow_two]
  simp only [contraction, hyperValue, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib]
  simp_rw [← mul_left_comm (1 / 3 : ℝ), ← mul_left_comm (2 / 3 : ℝ)]
  simp only [← mul_sum]
  change (1 / 3 : ℝ) * hyperValue b 1 + (2 / 3) * hyperValue b (gram u) = _
  rw [hOne, hGram]
  ring

theorem contraction_feasible (d : FacetDescription) (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1) : IsCut (contraction u) := by
  apply d
  · intro i j
    simp [contraction, Matrix.one_apply, eq_comm, gram_symmetric u i j]
  · intro i
    norm_num [contraction, gram_apply, unit i]
  · intro f
    rw [hyperContraction, facetNorm]
    have h : 0 ≤ ∑ k : Fin 3, (∑ i, facetVector f i * u i k)^2 :=
      sum_nonneg fun k _ => sq_nonneg _
    generalize f.1 = kind
    fin_cases kind <;> norm_num <;> linarith

theorem tight_of_original (d : FacetDescription) (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (bound : ∀ s : Sign, blochDot (blochSignedSum s u) (blochSignedSum s u) ≤ 10) :
    columns u * (columns u).transpose = (2 : ℝ) • 1 :=
  tight_of_pairing_bound u unit (pairing_cut_bound u bound _ (contraction_feasible d u unit))

theorem activeFacet (u : Fin 6 → Fin 3 → ℝ) (f : Facet)
    (h : hyperValue (facetVector f) (contraction u) = 1) :
    f.1 = 0 ∧ ∀ k : Fin 3, ∑ i, facetVector f i * u i k = 0 := by
  rw [hyperContraction, facetNorm] at h
  let total := ∑ k : Fin 3, (∑ i, facetVector f i * u i k)^2
  have nn : 0 ≤ total := sum_nonneg fun k _ => sq_nonneg _
  change (![3, 5, 9] f.1 : ℝ) / 3 + (2 / 3) * total = 1 at h
  have kind : f.1 = 0 := by
    generalize f.1 = kind at h ⊢
    fin_cases kind <;> norm_num at h ⊢ <;> linarith
  have eqZero : total = 0 := by rw [kind] at h; norm_num at h; linarith
  refine ⟨kind, fun k => ?_⟩
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
    (∑ i, facetVector f i * u i j))).mp eqZero k (mem_univ k)
  nlinarith

end Sextuple
