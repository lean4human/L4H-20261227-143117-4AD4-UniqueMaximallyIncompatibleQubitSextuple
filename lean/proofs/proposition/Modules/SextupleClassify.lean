/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import SextupleReference

open scoped Matrix
open Finset

namespace Sextuple

theorem same_axis_sq (x y r : Fin 3 → ℝ) (s t : Bool)
    (hx : x = blochSign s • r) (hy : y = blochSign t • r)
    (hu : x ⬝ᵥ x = 1) : (x ⬝ᵥ y)^2 = 1 := by
  have hu' : r ⬝ᵥ r = 1 := by
    rw [hx] at hu
    cases s <;> simpa [blochSign] using hu
  rw [hx, hy]
  cases s <;> cases t <;> norm_num [blochSign, hu']

theorem sign_multiply (s t : Bool) :
    blochSign s * blochSign t = blochSign (s == t) := by
  cases s <;> cases t <;> norm_num [blochSign]

theorem classification (u : Fin 6 → Fin 3 → ℝ)
    (unit : ∀ i, blochDot (u i) (u i) = 1)
    (tight : columns u * (columns u).transpose = (2 : ℝ) • 1)
    (discrete : GramDiscrete u) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ)
      (π : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
      O.transpose * O = 1 ∧
      ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i)) := by
  classical
  obtain ⟨a, b, hab, zero, others⟩ := nonzero_orthogonal_pair u unit tight discrete
  let B := basisMatrix (u a) (u b)
  let y : Fin 6 → Fin 3 → ℝ := fun i => B.transpose *ᵥ u i
  have hB : B.transpose * B = 1 := basisMatrix_orthogonal _ _ (unit a) (unit b) zero
  have hB' : B * B.transpose = 1 := mul_eq_one_comm.mp hB
  have uy (i : Fin 6) : y i ⬝ᵥ y i = 1 :=
    (coords_preserve_dot B hB' (u i) (u i)).trans (unit i)
  have hyAbs (i j : Fin 6) (hij : i ≠ j) :
      (y i ⬝ᵥ y j)^2 = 0 ∨ (y i ⬝ᵥ y j)^2 = 1 / 4 := by
    change ((B.transpose *ᵥ u i) ⬝ᵥ (B.transpose *ᵥ u j))^2 = 0 ∨
      ((B.transpose *ᵥ u i) ⬝ᵥ (B.transpose *ᵥ u j))^2 = 1 / 4
    rw [coords_preserve_dot B hB']
    exact discrete i j hij
  have haxes (i : Fin 6) : ∃ j s, y i = blochSign s • coordinateAxis j := by
    by_cases ha : i = a
    · subst i
      refine ⟨0, true, ?_⟩
      simp only [coordinateAxis_0, blochSign, ↓reduceIte, one_smul]
      ext k
      change (![u a, u b, u a ⨯₃ u b] k) ⬝ᵥ u a = _
      fin_cases k <;> simp [dotProduct_comm, (show u a ⬝ᵥ u a = 1 from unit a), (show u a ⬝ᵥ u b = 0 from zero)]
    by_cases hb : i = b
    · subst i
      refine ⟨1, true, ?_⟩
      simp only [coordinateAxis_1, blochSign, ↓reduceIte, one_smul]
      ext k
      change (![u a, u b, u a ⨯₃ u b] k) ⬝ᵥ u b = _
      fin_cases k <;> simp [dotProduct_comm, (show u b ⬝ᵥ u b = 1 from unit b), (show u a ⬝ᵥ u b = 0 from zero)]
    obtain ⟨h0, h1⟩ := others i ha hb
    obtain ⟨hx, hy, hz⟩ := orthogonal_other_coords (u a) (u b) (u i)
      (unit a) (unit b) zero (unit i) h0 h1
    obtain ⟨s, t, sg, hyi⟩ := squaredCoordsClass (y i) hx hy hz
    obtain ⟨j, st, hj⟩ := coordinateAxis_signs s t
    refine ⟨j, (sg == st), ?_⟩
    rwa [hj, smul_smul, sign_multiply] at hyi
  choose mapping sign signed using haxes
  have injective : Function.Injective mapping := by
    intro i j eq
    by_contra hij
    have xs : (y i ⬝ᵥ y j)^2 = 1 :=
      same_axis_sq (y i) (y j) (coordinateAxis (mapping i)) (sign i) (sign j)
        (signed i) (by rw [eq]; exact signed j) (uy i)
    rcases hyAbs i j hij with h | h <;> linarith
  let π := Equiv.ofBijective mapping ⟨injective, Finite.injective_iff_surjective.mp injective⟩
  let O := B * referencePlane
  refine ⟨O, π, sign, ?_, ?_⟩
  · dsimp [O]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.transpose,
      hB, Matrix.one_mul, referencePlane_orthogonal]
  · intro i
    have back : B *ᵥ y i = u i := by
      change B *ᵥ B.transpose *ᵥ u i = u i
      rw [Matrix.mulVec_mulVec, hB', Matrix.one_mulVec]
    have actual := congrArg (fun v => B *ᵥ v) (signed i)
    change B *ᵥ y i = B *ᵥ (blochSign (sign i) •
      (referencePlane *ᵥ ((1 / Real.sqrt 2 : ℝ) • blochReference (π i)))) at actual
    rw [back, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, smul_smul] at actual
    simpa [O, div_eq_mul_inv] using actual

end Sextuple
