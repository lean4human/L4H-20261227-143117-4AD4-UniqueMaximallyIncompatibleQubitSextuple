/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleBasis

open scoped Matrix
open Finset

namespace Sextuple

theorem nonzero_orthogonal_pair (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (tight : columns u * (columns u).transpose = (2 : ℝ) • 1)
    (discrete : GramDiscrete u) :
    ∃ a b : Fin 6, a ≠ b ∧ gram u a b = 0 ∧
      ∀ i, i ≠ a → i ≠ b → (gram u a i)^2 = 1 / 4 ∧ (gram u b i)^2 = 1 / 4 := by
  let a : Fin 6 := 0
  obtain ⟨t, ht, unique⟩ := unique_partner u unit tight discrete a
  let b := a.succAbove t
  have hba : b ≠ a := Fin.succAbove_ne a t
  have hzero : gram u a b = 0 := ht
  have uniqueZero (x y z : Fin 6) (hy : y ≠ x) (hz : z ≠ x)
      (hxy : gram u x y = 0) (hxz : gram u x z = 0) : y = z := by
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hy
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hz
    obtain ⟨q, _, hq⟩ := unique_partner u unit tight discrete x
    have hqr : r = q := hq r (by change gram u x (x.succAbove r) = 0; rwa [hr])
    have hqs : s = q := hq s (by change gram u x (x.succAbove s) = 0; rwa [hs])
    rw [← hr, ← hs, hqr, hqs]
  refine ⟨a, b, hba.symm, hzero, ?_⟩
  intro i hiA hiB
  have hnotA : gram u a i ≠ 0 := fun h => hiB (uniqueZero a i b hiA hba h hzero)
  have hnotB : gram u b i ≠ 0 := fun h =>
    hiA (uniqueZero b i a hiB hba.symm h ((gram_symmetric u b a).trans hzero))
  exact ⟨(discrete a i hiA.symm).resolve_left (pow_ne_zero 2 hnotA),
    (discrete b i hiB.symm).resolve_left (pow_ne_zero 2 hnotB)⟩

theorem squaredCoordsClass (x : Fin 3 → ℝ)
    (h0 : x 0 ^ 2 = 1 / 4) (h1 : x 1 ^ 2 = 1 / 4) (h2 : x 2 ^ 2 = 1 / 2) :
    ∃ (s t z : Bool), x = blochSign z •
      ![blochSign s / 2, blochSign t / 2, 1 / Real.sqrt 2] := by
  have rootSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have rootInvSq : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, rootSq]
  have h00 : x 0 ^ 2 = (1 / 2 : ℝ)^2 := by norm_num; exact h0
  have h10 : x 1 ^ 2 = (1 / 2 : ℝ)^2 := by norm_num; exact h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h00 with hs | hs <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h10 with ht | ht <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2.trans rootInvSq.symm) with hz | hz
  · exact ⟨true, true, true, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨false, false, false, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨true, false, true, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨false, true, false, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨false, true, true, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨true, false, false, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨false, false, true, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩
  · exact ⟨true, true, false, by ext i; fin_cases i <;> norm_num [blochSign, hs, ht, hz]⟩

end Sextuple
