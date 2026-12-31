/-
Adapted from the public conditional reduction by loning in Lean4Human issue2,
2026-12-27. Geometry follows Nechita and Laurent and the complete ordinary
classification by Amos J. Maley, DOI10.5281/zenodo.25576216.
Default-budget adaptation: Codex gpt-6.1-sol balanced_prefreeze, CC BY4.0.
-/
import Target

open scoped Matrix
open Finset

namespace Sextuple

def metric {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

theorem dot_neg_relation {d : ℕ} (x y z : Fin d → ℝ)
    (hx : metric x x = 1) (hy : metric y y = 1) (hz : metric z z = 1)
    (h : ∀ k, x k + y k + z k = 0) : metric x y = -1 / 2 := by
  have coord (k : Fin d) : (z k) ^ 2 = x k * x k + y k * y k + 2 * (x k * y k) := by
    have h' : z k = -(x k + y k) := by linarith [h k]
    rw [h']
    ring
  have he : ∑ k, z k * z k = ∑ k, (x k * x k + y k * y k + 2 * (x k * y k)) :=
    sum_congr rfl fun k _ => by rw [← coord k, pow_two]
  simp only [sum_add_distrib, ← mul_sum] at he
  change metric z z = metric x x + metric y y + 2 * metric x y at he
  linarith

theorem active_triangle_forces_half {d : ℕ} (a b c : Fin d → ℝ)
    (sa sb sc : ℝ) (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (hsc : sc ^ 2 = 1)
    (ha : metric a a = 1) (hb : metric b b = 1) (hc : metric c c = 1)
    (h : ∀ i, sa * a i + sb * b i + sc * c i = 0) :
    metric a b ^ 2 = 1 / 4 := by
  have scaled (s t : ℝ) (x y : Fin d → ℝ) :
      metric (fun i => s * x i) (fun i => t * y i) = (s * t) * metric x y := by
    simp only [metric, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have dot := dot_neg_relation (fun i => sa * a i) (fun i => sb * b i) (fun i => sc * c i)
    (by rw [scaled, ← pow_two, hsa, ha, mul_one])
    (by rw [scaled, ← pow_two, hsb, hb, mul_one])
    (by rw [scaled, ← pow_two, hsc, hc, mul_one]) h
  rw [scaled] at dot
  have hh := congrArg (fun r : ℝ => r ^ 2) dot
  rw [mul_pow, mul_pow, hsa, hsb, one_mul, one_mul] at hh
  norm_num at hh ⊢
  exact hh

theorem one_zero_per_row (x : Fin 5 → ℝ)
    (h : ∀ i, x i ^ 2 = 0 ∨ x i ^ 2 = 1 / 4)
    (hsum : ∑ i, x i ^ 2 = 1) :
    ∃! i, x i = 0 := by
  classical
  let zeros := (univ : Finset (Fin 5)).filter fun i => x i = 0
  have rewriteSquare (i : Fin 5) :
      x i ^ 2 = if i ∈ zeros then 0 else 1 / 4 := by
    by_cases hi : x i = 0
    · simp [zeros, hi]
    · have hi' : x i ^ 2 ≠ 0 := pow_ne_zero 2 hi
      simp [zeros, hi, (h i).resolve_left hi']
  have hsum' : (∑ i : Fin 5, if i ∈ zeros then (0 : ℝ) else 1 / 4) = 1 := by
    simpa only [rewriteSquare] using hsum
  have hcount : (5 : ℕ) - zeros.card = 4 := by
    have hc : (univ \ zeros : Finset (Fin 5)).card = 5 - zeros.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hval : ∑ i ∈ (univ \ zeros : Finset (Fin 5)), (1 / 4 : ℝ) = 1 := by
      calc
        _ = ∑ i : Fin 5, if i ∈ zeros then 0 else (1 / 4 : ℝ) := by
          have hf : ((univ : Finset (Fin 5)) \ zeros) = univ.filter (fun i => i ∉ zeros) := by
            ext i; simp
          rw [hf, sum_filter]
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ zeros <;> simp [hi]
        _ = 1 := hsum'
    simp only [sum_const, nsmul_eq_mul] at hval
    have hreal : ((univ \ zeros : Finset (Fin 5)).card : ℝ) = 4 := by linarith
    exact hc ▸ (by exact_mod_cast hreal)
  have hbook : zeros.card ≤ 5 := by simpa using card_le_univ zeros
  have hz : zeros.card = 1 := by omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hz
  refine ⟨i, ?_, ?_⟩
  · simpa [zeros] using (show i ∈ zeros by simp [hi])
  · intro j hj
    have hj' : j ∈ zeros := by simp [zeros, hj]
    rwa [hi, mem_singleton] at hj'

end Sextuple
