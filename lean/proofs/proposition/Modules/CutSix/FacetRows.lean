/-
Finite witnesses for the 75 certificate facet rows from Nechita and Laurent,
Apache-2.0. Three shape families match the exact six-axis target reduction.
Default-budget implementation: Codex gpt-6.1-sol balanced_prefreeze.
-/
import CutSix.Checker

namespace CutSix

def bvec (q : ℕ) (i : Fin 6) : ℤ :=
  ((Nat.mod (Nat.shiftRight bTab (Nat.add (Nat.mul 18 q) (Nat.mul 3 i.1))) 8 : ℕ) : ℤ) - 2

theorem bvec_valid_00 : ValidFacet (bvec 0) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_01 : ValidFacet (bvec 1) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![-1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_02 : ValidFacet (bvec 2) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![1, 2, 3, 4, 5, 0] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![-1, -1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_03 : ValidFacet (bvec 3) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 5, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_04 : ValidFacet (bvec 4) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 5, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_05 : ValidFacet (bvec 5) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_06 : ValidFacet (bvec 6) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_07 : ValidFacet (bvec 7) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 5, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_08 : ValidFacet (bvec 8) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 4, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_09 : ValidFacet (bvec 9) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 4, 1, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_10 : ValidFacet (bvec 10) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 4, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_11 : ValidFacet (bvec 11) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_12 : ValidFacet (bvec 12) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_13 : ValidFacet (bvec 13) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_14 : ValidFacet (bvec 14) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 5, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_15 : ValidFacet (bvec 15) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![1, 2, 3, 4, 0, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![-1, 1, -1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_16 : ValidFacet (bvec 16) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_17 : ValidFacet (bvec 17) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_18 : ValidFacet (bvec 18) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_19 : ValidFacet (bvec 19) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_20 : ValidFacet (bvec 20) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_21 : ValidFacet (bvec 21) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_22 : ValidFacet (bvec 22) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![-1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_23 : ValidFacet (bvec 23) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, -1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_24 : ValidFacet (bvec 24) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_25 : ValidFacet (bvec 25) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 1, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_26 : ValidFacet (bvec 26) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_27 : ValidFacet (bvec 27) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, -1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_28 : ValidFacet (bvec 28) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_29 : ValidFacet (bvec 29) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_30 : ValidFacet (bvec 30) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, -1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_31 : ValidFacet (bvec 31) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, -1, 1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_32 : ValidFacet (bvec 32) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_33 : ValidFacet (bvec 33) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 1, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_34 : ValidFacet (bvec 34) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_35 : ValidFacet (bvec 35) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_36 : ValidFacet (bvec 36) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_37 : ValidFacet (bvec 37) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 1, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_38 : ValidFacet (bvec 38) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_39 : ValidFacet (bvec 39) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_40 : ValidFacet (bvec 40) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_41 : ValidFacet (bvec 41) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 4, 0, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_42 : ValidFacet (bvec 42) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_43 : ValidFacet (bvec 43) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_44 : ValidFacet (bvec 44) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, -1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_45 : ValidFacet (bvec 45) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_46 : ValidFacet (bvec 46) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 1, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_47 : ValidFacet (bvec 47) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_48 : ValidFacet (bvec 48) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_49 : ValidFacet (bvec 49) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 5, 1, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_50 : ValidFacet (bvec 50) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 4, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_51 : ValidFacet (bvec 51) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_52 : ValidFacet (bvec 52) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_53 : ValidFacet (bvec 53) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_54 : ValidFacet (bvec 54) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_55 : ValidFacet (bvec 55) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![3, 0, 1, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_56 : ValidFacet (bvec 56) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, 1, -1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_57 : ValidFacet (bvec 57) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 4, 1, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_58 : ValidFacet (bvec 58) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 5, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_59 : ValidFacet (bvec 59) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_60 : ValidFacet (bvec 60) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_61 : ValidFacet (bvec 61) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 3, 1, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_62 : ValidFacet (bvec 62) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 5, 1, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, 1, -1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_63 : ValidFacet (bvec 63) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, -1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_64 : ValidFacet (bvec 64) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, -1, 1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_65 : ValidFacet (bvec 65) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, -1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_66 : ValidFacet (bvec 66) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 5, 2, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_67 : ValidFacet (bvec 67) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 2, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, -1, 1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_68 : ValidFacet (bvec 68) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 4, 2, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_69 : ValidFacet (bvec 69) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 3, 4, 5, 2] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨0, σ, (![1, 1, 1, 1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_70 : ValidFacet (bvec 70) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, -1, 1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_71 : ValidFacet (bvec 71) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, -1, 1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_72 : ValidFacet (bvec 72) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 5, 3, 4] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨1, σ, (![1, 1, 1, 1, -1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_73 : ValidFacet (bvec 73) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![1, 2, 3, 4, 5, 0] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![1, 1, 1, 1, -1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem bvec_valid_74 : ValidFacet (bvec 74) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective
    (fun i : Fin 6 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) i) (by decide)
  refine ⟨2, σ, (![1, 1, 1, -1, -1, -1] : Fin 6 → ℤˣ), ?_⟩
  decide +kernel

theorem fromFive {P : ℕ → Prop} {a : ℕ}
    (h0 : P (a+0)) (h1 : P (a+1)) (h2 : P (a+2))
    (h3 : P (a+3)) (h4 : P (a+4)) (i : Fin 5) : P (a+i.val) := by
  rcases i with ⟨i, hi⟩
  have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem bvec_valid_group00 (i : Fin 5) : ValidFacet (bvec (0+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 0) bvec_valid_00 bvec_valid_01 bvec_valid_02 bvec_valid_03 bvec_valid_04 i

theorem bvec_valid_group01 (i : Fin 5) : ValidFacet (bvec (5+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 5) bvec_valid_05 bvec_valid_06 bvec_valid_07 bvec_valid_08 bvec_valid_09 i

theorem bvec_valid_group02 (i : Fin 5) : ValidFacet (bvec (10+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 10) bvec_valid_10 bvec_valid_11 bvec_valid_12 bvec_valid_13 bvec_valid_14 i

theorem bvec_valid_group03 (i : Fin 5) : ValidFacet (bvec (15+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 15) bvec_valid_15 bvec_valid_16 bvec_valid_17 bvec_valid_18 bvec_valid_19 i

theorem bvec_valid_group04 (i : Fin 5) : ValidFacet (bvec (20+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 20) bvec_valid_20 bvec_valid_21 bvec_valid_22 bvec_valid_23 bvec_valid_24 i

theorem bvec_valid_group05 (i : Fin 5) : ValidFacet (bvec (25+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 25) bvec_valid_25 bvec_valid_26 bvec_valid_27 bvec_valid_28 bvec_valid_29 i

theorem bvec_valid_group06 (i : Fin 5) : ValidFacet (bvec (30+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 30) bvec_valid_30 bvec_valid_31 bvec_valid_32 bvec_valid_33 bvec_valid_34 i

theorem bvec_valid_group07 (i : Fin 5) : ValidFacet (bvec (35+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 35) bvec_valid_35 bvec_valid_36 bvec_valid_37 bvec_valid_38 bvec_valid_39 i

theorem bvec_valid_group08 (i : Fin 5) : ValidFacet (bvec (40+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 40) bvec_valid_40 bvec_valid_41 bvec_valid_42 bvec_valid_43 bvec_valid_44 i

theorem bvec_valid_group09 (i : Fin 5) : ValidFacet (bvec (45+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 45) bvec_valid_45 bvec_valid_46 bvec_valid_47 bvec_valid_48 bvec_valid_49 i

theorem bvec_valid_group10 (i : Fin 5) : ValidFacet (bvec (50+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 50) bvec_valid_50 bvec_valid_51 bvec_valid_52 bvec_valid_53 bvec_valid_54 i

theorem bvec_valid_group11 (i : Fin 5) : ValidFacet (bvec (55+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 55) bvec_valid_55 bvec_valid_56 bvec_valid_57 bvec_valid_58 bvec_valid_59 i

theorem bvec_valid_group12 (i : Fin 5) : ValidFacet (bvec (60+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 60) bvec_valid_60 bvec_valid_61 bvec_valid_62 bvec_valid_63 bvec_valid_64 i

theorem bvec_valid_group13 (i : Fin 5) : ValidFacet (bvec (65+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 65) bvec_valid_65 bvec_valid_66 bvec_valid_67 bvec_valid_68 bvec_valid_69 i

theorem bvec_valid_group14 (i : Fin 5) : ValidFacet (bvec (70+i.val)) :=
  fromFive (P := fun q => ValidFacet (bvec q)) (a := 70) bvec_valid_70 bvec_valid_71 bvec_valid_72 bvec_valid_73 bvec_valid_74 i

theorem bvec_valid (q : ℕ) (hq : q < nB) : ValidFacet (bvec q) := by
  have bound : q < 75 := hq
  have split : 0 ≤ q ∧ q < 5 ∨ 5 ≤ q ∧ q < 10 ∨ 10 ≤ q ∧ q < 15 ∨ 15 ≤ q ∧ q < 20 ∨ 20 ≤ q ∧ q < 25 ∨ 25 ≤ q ∧ q < 30 ∨ 30 ≤ q ∧ q < 35 ∨ 35 ≤ q ∧ q < 40 ∨ 40 ≤ q ∧ q < 45 ∨ 45 ≤ q ∧ q < 50 ∨ 50 ≤ q ∧ q < 55 ∨ 55 ≤ q ∧ q < 60 ∨ 60 ≤ q ∧ q < 65 ∨ 65 ≤ q ∧ q < 70 ∨ 70 ≤ q ∧ q < 75 := by omega
  rcases split with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · have idx : q - 0 < 5 := by omega
    have h := bvec_valid_group00 ⟨q - 0, idx⟩
    change ValidFacet (bvec (0 + (q - 0))) at h
    simpa only [show 0 + (q - 0) = q by omega] using h
  · have idx : q - 5 < 5 := by omega
    have h := bvec_valid_group01 ⟨q - 5, idx⟩
    change ValidFacet (bvec (5 + (q - 5))) at h
    simpa only [show 5 + (q - 5) = q by omega] using h
  · have idx : q - 10 < 5 := by omega
    have h := bvec_valid_group02 ⟨q - 10, idx⟩
    change ValidFacet (bvec (10 + (q - 10))) at h
    simpa only [show 10 + (q - 10) = q by omega] using h
  · have idx : q - 15 < 5 := by omega
    have h := bvec_valid_group03 ⟨q - 15, idx⟩
    change ValidFacet (bvec (15 + (q - 15))) at h
    simpa only [show 15 + (q - 15) = q by omega] using h
  · have idx : q - 20 < 5 := by omega
    have h := bvec_valid_group04 ⟨q - 20, idx⟩
    change ValidFacet (bvec (20 + (q - 20))) at h
    simpa only [show 20 + (q - 20) = q by omega] using h
  · have idx : q - 25 < 5 := by omega
    have h := bvec_valid_group05 ⟨q - 25, idx⟩
    change ValidFacet (bvec (25 + (q - 25))) at h
    simpa only [show 25 + (q - 25) = q by omega] using h
  · have idx : q - 30 < 5 := by omega
    have h := bvec_valid_group06 ⟨q - 30, idx⟩
    change ValidFacet (bvec (30 + (q - 30))) at h
    simpa only [show 30 + (q - 30) = q by omega] using h
  · have idx : q - 35 < 5 := by omega
    have h := bvec_valid_group07 ⟨q - 35, idx⟩
    change ValidFacet (bvec (35 + (q - 35))) at h
    simpa only [show 35 + (q - 35) = q by omega] using h
  · have idx : q - 40 < 5 := by omega
    have h := bvec_valid_group08 ⟨q - 40, idx⟩
    change ValidFacet (bvec (40 + (q - 40))) at h
    simpa only [show 40 + (q - 40) = q by omega] using h
  · have idx : q - 45 < 5 := by omega
    have h := bvec_valid_group09 ⟨q - 45, idx⟩
    change ValidFacet (bvec (45 + (q - 45))) at h
    simpa only [show 45 + (q - 45) = q by omega] using h
  · have idx : q - 50 < 5 := by omega
    have h := bvec_valid_group10 ⟨q - 50, idx⟩
    change ValidFacet (bvec (50 + (q - 50))) at h
    simpa only [show 50 + (q - 50) = q by omega] using h
  · have idx : q - 55 < 5 := by omega
    have h := bvec_valid_group11 ⟨q - 55, idx⟩
    change ValidFacet (bvec (55 + (q - 55))) at h
    simpa only [show 55 + (q - 55) = q by omega] using h
  · have idx : q - 60 < 5 := by omega
    have h := bvec_valid_group12 ⟨q - 60, idx⟩
    change ValidFacet (bvec (60 + (q - 60))) at h
    simpa only [show 60 + (q - 60) = q by omega] using h
  · have idx : q - 65 < 5 := by omega
    have h := bvec_valid_group13 ⟨q - 65, idx⟩
    change ValidFacet (bvec (65 + (q - 65))) at h
    simpa only [show 65 + (q - 65) = q by omega] using h
  · have idx : q - 70 < 5 := by omega
    have h := bvec_valid_group14 ⟨q - 70, idx⟩
    change ValidFacet (bvec (70 + (q - 70))) at h
    simpa only [show 70 + (q - 70) = q by omega] using h

end CutSix
