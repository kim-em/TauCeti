/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric form on the root lattice of a symmetrizable datum

The symmetrized Cartan matrix with entries $`d_i a_{ij}` gives the integral form that determines the
braiding between homogeneous degrees in Lusztig's half algebra. Its square norms are even,
and its evaluation on nonnegative degrees is a weighted sum of simple-coroot pairings.

{forward}`TauCeti.SymmetrizableDatum.corootPairing` evaluates a simple coroot on $`\Lambda - \beta`,
for a dominant weight $`\Lambda` and a positive root-lattice element $`\beta`.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

local notation "B" => A.symmetrizedMatrix.finsuppBilinForm

/-- The square norm of every root-lattice element is even. -/
theorem two_dvd_finsuppBilinForm_symmetrizedMatrix_self (ν : I →₀ ℤ) : 2 ∣ B ν ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    obtain ⟨m, hm⟩ := hμ
    obtain ⟨n, hn⟩ := hν
    refine ⟨m + n + B μ ν, ?_⟩
    have hsymm := A.isSymm_symmetrizedMatrix.finsuppBilinForm
    simp only [map_add, LinearMap.add_apply, ← hsymm.eq μ ν, hm, hn]
    omega
  | single i n =>
    refine ⟨n * n * A.symmetrizer i, ?_⟩
    rw [Matrix.finsuppBilinForm_single_single, A.symmetrizedMatrix_apply_self]
    ring

local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- On nonnegative degrees the root form is the weighted sum of the simple-coroot pairings,
with the symmetrizer weighting the second degree. -/
theorem finsuppBilinForm_symmetrizedMatrix_mapRange_natCast (μ ν : I →₀ ℕ) :
    B (toRootLattice μ) (toRootLattice ν) =
      Finsupp.weight (fun i => (A.symmetrizer i : ℤ) * Finsupp.weight (A.cartan i) μ) ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν₁ ν₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single i n =>
    induction μ using Finsupp.induction_linear with
    | zero => simp [Finsupp.weight_single]
    | add μ₁ μ₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, Finsupp.weight_single, mul_add, smul_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single j m =>
      rw [A.isSymm_symmetrizedMatrix.finsuppBilinForm.eq]
      simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Nat.coe_castAddMonoidHom]
      rw [Matrix.finsuppBilinForm_single_single]
      simp [Finsupp.weight_single]
      ring

/-- The value $`\langle h_i, \Lambda - \beta \rangle = \Lambda_i - \sum_j a_{ij} \beta_j` of the
coroot $`h_i` on the weight $`\Lambda - \beta`, for a dominant weight $`\Lambda : I \to \mathbb{N}`
and {lean}`β` in the positive root lattice. -/
def corootPairing (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) : ℤ :=
  Λ i - β.sum fun j b ↦ A.cartan i j * b

/-- Unfold $`\langle h_i, \Lambda - \beta\rangle`. -/
theorem corootPairing_def (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) :
    A.corootPairing Λ β i = Λ i - β.sum fun j b ↦ A.cartan i j * b :=
  (rfl)

/-- On the highest weight, $`\langle h_i, \Lambda\rangle = \Lambda_i`. -/
@[simp]
theorem corootPairing_zero (Λ : I → ℕ) (i : I) : A.corootPairing Λ 0 i = Λ i := by
  simp [corootPairing_def]

/-- Removing {lean}`β'` from the weight lowers $`\langle h_i, \Lambda - \beta\rangle` by
$`\langle h_i, \beta'\rangle`. -/
theorem corootPairing_add (Λ : I → ℕ) (β β' : I →₀ ℕ) (i : I) :
    A.corootPairing Λ (β + β') i =
      A.corootPairing Λ β i - β'.sum fun j b ↦ A.cartan i j * b := by
  rw [corootPairing_def, corootPairing_def,
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by push_cast; ring]
  ring

/-- Adding {lean}`m` copies of the simple root indexed by {lean}`j` lowers
$`\langle h_i, \Lambda - \beta\rangle` by $`a_{ij} m`. -/
@[simp]
theorem corootPairing_add_single (Λ : I → ℕ) (β : I →₀ ℕ) (i j : I) (m : ℕ) :
    A.corootPairing Λ (β + Finsupp.single j m) i = A.corootPairing Λ β i - A.cartan i j * m := by
  simp [corootPairing_add]

/-- The shifts $`d_i(m(1 - \langle h_i, \Lambda - \beta \rangle) + 2 \binom{m}{2})` are additive
along {lean}`β`: the shift for $`\beta + m\alpha_i` and $`1`, plus the shift for {lean}`β` and
{lean}`m`, is the shift for {lean}`β` and $`m + 1`. -/
theorem symmetrizer_mul_add_symmetrizer_mul (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ) :
    (A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i) +
        (A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2) =
      (A.symmetrizer i : ℤ) *
        (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2) := by
  rw [corootPairing_add_single, cartan_apply_self, Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  ring

end TauCeti.SymmetrizableDatum
