/-
Finite facet closure for the complete six-axis classification.
Cut certificate: Nechita and Laurent, Apache-2.0, as pinned in CutSix.
Geometry reduction: loning, CC BY4.0. Bridge: Codex gpt-6.1-sol.
-/
import SextupleFacets
import CutSix.Convex

open scoped Matrix
open Finset

namespace Sextuple

theorem signMatrix_isCut (t : Sign) : IsCut (signMatrix t) := by
  classical
  refine ⟨fun s => if s = t then 1 else 0, ?_, ?_, ?_⟩
  · intro s
    dsimp only
    split_ifs <;> norm_num
  · simp
  · simp

theorem isCut_convex : Convex ℝ {C : Gram | IsCut C} := by
  classical
  rintro C ⟨w, hw, hs, rfl⟩ D ⟨v, hv, ht, rfl⟩ a b ha hb hab
  refine ⟨fun s => a * w s + b * v s, ?_, ?_, ?_⟩
  · intro s
    exact add_nonneg (mul_nonneg ha (hw s)) (mul_nonneg hb (hv s))
  · simp only [sum_add_distrib, ← mul_sum, hs, ht, mul_one, hab]
  · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]

theorem integerUnit_sign (e : ℤˣ) :
    ((e : ℤ) : ℝ) = blochSign (decide ((e : ℤ) = 1)) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num [blochSign]

theorem signMat_isCut (ε : Fin 6 → ℤˣ) : IsCut (CutSix.signMat ε) := by
  have eqSign : CutSix.signMat ε = signMatrix (fun i => decide ((ε i : ℤ) = 1)) := by
    funext i j
    simp only [CutSix.signMat, signMatrix, integerUnit_sign]
  rw [eqSign]
  exact signMatrix_isCut _

theorem convexHull_isCut {C : Gram}
    (h : C ∈ convexHull ℝ (Set.range CutSix.signMat)) : IsCut C := by
  exact convexHull_min (by rintro C ⟨ε, rfl⟩; exact signMat_isCut ε) isCut_convex h

theorem magnitude_cast (k : Fin 3) (i : Fin 6) :
    ((CutSix.magnitude k i : ℤ) : ℝ) = facetMagnitude k i := by
  fin_cases k <;> fin_cases i <;> norm_num [CutSix.magnitude, facetMagnitude]

theorem facetVector_of_valid {b : Fin 6 → ℤ} (valid : CutSix.ValidFacet b) :
    ∃ f : Facet, ∀ i, (b i : ℝ) = facetVector f i := by
  obtain ⟨k, σ, ε, he⟩ := valid
  refine ⟨(k, σ, fun i => decide ((ε i : ℤ) = 1)), fun i => ?_⟩
  rw [he i, Int.cast_mul, integerUnit_sign, magnitude_cast]
  rfl

theorem finiteFacetDescription (last : CutSix.MClaim (CutSix.mask 1688)) : FacetDescription := by
  intro C symm diag facets
  apply convexHull_isCut
  refine CutSix.mem_convexHull_of_hypermetric_from_claim last diag symm ?_
  intro b valid _
  obtain ⟨f, he⟩ := facetVector_of_valid valid
  simpa only [hyperValue, he] using facets f

end Sextuple
