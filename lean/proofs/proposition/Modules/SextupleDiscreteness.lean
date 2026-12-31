/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextuplePerturb

open scoped Matrix
open Finset

namespace Sextuple

private theorem triangle_sum (v : Fin 6 → Fin 3 → ℝ) (f : Facet)
    (hk : f.1 = 0) (k : Fin 3) :
    (∑ i, facetVector f i * v i k) =
      blochSign (f.2.2 (f.2.1.symm 0)) * v (f.2.1.symm 0) k +
      blochSign (f.2.2 (f.2.1.symm 1)) * v (f.2.1.symm 1) k +
      blochSign (f.2.2 (f.2.1.symm 2)) * v (f.2.1.symm 2) k := by
  calc
    _ = ∑ i, facetVector f (f.2.1.symm i) * v (f.2.1.symm i) k :=
      (Equiv.sum_comp f.2.1.symm (fun i => facetVector f i * v i k)).symm
    _ = _ := by
      simp [facetVector, hk, facetMagnitude, Fin.sum_univ_six]

theorem active_pair (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1) (i j : Fin 6) (hij : i ≠ j)
    (f : Facet) (active : hyperValue (facetVector f) (contraction u) = 1)
    (both : facetVector f i * facetVector f j ≠ 0) : (gram u i j)^2 = 1 / 4 := by
  obtain ⟨kind, sumZero⟩ := activeFacet u f active
  let p := f.2.1
  have support (i : Fin 6) (hi : facetVector f i ≠ 0) :
      p i = 0 ∨ p i = 1 ∨ p i = 2 := by
    have mag : facetMagnitude 0 (p i) ≠ 0 := by
      intro h
      exact hi (by change blochSign (f.2.2 i) * facetMagnitude f.1 (p i) = 0; rw [kind, h, mul_zero])
    generalize p i = x at mag ⊢
    fin_cases x <;> (try norm_num [facetMagnitude] at mag) <;> (try decide)
  have hi := support i (left_ne_zero_of_mul both)
  have hj := support j (right_ne_zero_of_mul both)
  let a := p.symm 0
  let b := p.symm 1
  let c := p.symm 2
  have relation (k : Fin 3) :
      blochSign (f.2.2 a) * u a k + blochSign (f.2.2 b) * u b k +
        blochSign (f.2.2 c) * u c k = 0 :=
    (triangle_sum u f kind k).symm.trans (sumZero k)
  have half (a' b' c' : Fin 6) (h : ∀ k,
      blochSign (f.2.2 a') * u a' k + blochSign (f.2.2 b') * u b' k +
        blochSign (f.2.2 c') * u c' k = 0) :
      gram u a' b' ^ 2 = 1 / 4 :=
    active_triangle_forces_half (u a') (u b') (u c') _ _ _
      (blochSign_sq _) (blochSign_sq _) (blochSign_sq _) (unit _) (unit _) (unit _) h
  have ab := half a b c relation
  have ac := half a c b (fun k => by linarith [relation k])
  have bc := half b c a (fun k => by linarith [relation k])
  have labels (x : Fin 6) (hx : p x = 0 ∨ p x = 1 ∨ p x = 2) :
      x = a ∨ x = b ∨ x = c := by
    rcases hx with h | h | h
    · exact Or.inl (p.injective (h.trans (p.apply_symm_apply _).symm))
    · exact Or.inr (Or.inl (p.injective (h.trans (p.apply_symm_apply _).symm)))
    · exact Or.inr (Or.inr (p.injective (h.trans (p.apply_symm_apply _).symm)))
  rcases labels i hi with rfl | rfl | rfl <;>
    rcases labels j hj with rfl | rfl | rfl
  · contradiction
  · exact ab
  · exact ac
  · rwa [gram_symmetric u b a]
  · contradiction
  · exact bc
  · rwa [gram_symmetric u c a]
  · rwa [gram_symmetric u c b]
  · contradiction

theorem discrete_of_original (d : FacetDescription) (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (bound : ∀ s : Sign, blochDot (blochSignedSum s u) (blochSignedSum s u) ≤ 10) :
    GramDiscrete u := by
  intro i j hij
  by_cases h : ∃ f : Facet, hyperValue (facetVector f) (contraction u) = 1 ∧
    facetVector f i * facetVector f j ≠ 0
  · obtain ⟨f, active, both⟩ := h
    exact Or.inr (active_pair u unit i j hij f active both)
  · apply Or.inl
    rw [entry_zero_of_no_active d u unit bound i j hij (fun f hf => by
      by_contra this
      exact h ⟨f, hf, this⟩), zero_pow (by decide : (2 : ℕ) ≠ 0)]

end Sextuple
