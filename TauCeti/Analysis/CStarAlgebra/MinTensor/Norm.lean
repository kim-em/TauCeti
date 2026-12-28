/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Norm
import TauCeti.Analysis.CStarAlgebra.SpatialNorm.Map

set_option doc.verso true

/-!
# The minimal C\*-norm on an algebraic tensor product of abstract C\*-algebras

Let $`A` and $`B` be (possibly non-unital) C\*-algebras. A *pair of representations* of $`A` and
$`B` ({name}`TauCeti.RepresentationPair`) is a pair of star homomorphisms $`\pi : A \to B(E)` and
$`\rho : B \to B(F)` on Hilbert spaces $`E` and $`F` in the universes of $`A` and $`B`. Each pair
gives the spatial tensor homomorphism $`A \otimes_{\mathbb{C}} B \to B(E \otimes_2 F)`,
$`a \otimes b \mapsto \pi(a) \otimes \rho(b)` ({name}`NonUnitalStarAlgHom.spatialTensorHom`).
The *minimal norm* of $`x \in A \otimes_{\mathbb{C}} B` is the supremum of
$`\|(\pi \otimes \rho)(x)\|` over all pairs ({forward}`TauCeti.minTensorNorm`).

The spatial tensor homomorphism of a pair is the integrated form of the commuting spatial pair
$`a \mapsto \pi(a) \otimes 1`, $`b \mapsto 1 \otimes \rho(b)`
({name}`TauCeti.CommutingRepresentationPair.spatial`), so the minimal norm is the supremum of the
norms defining {name}`TauCeti.maxTensorNorm` over a subfamily of the commuting pairs
({name}`TauCeti.supTensorNorm`). Hence $`\|x\|_{\min} \le \|x\|_{\max}`
({forward}`TauCeti.minTensorNorm_le_maxTensorNorm`), and the norm properties of the minimal norm
are those of {name}`TauCeti.supTensorNorm`. The minimal norm is a submultiplicative star norm
with the C\*-identity $`\|x^\star x\|_{\min} = \|x\|_{\min}^2`
({forward}`TauCeti.minTensorNorm_star_mul_self`), it vanishes only at $`0` (a pair of faithful
representations, which exists by the Gelfand–Naimark theorem, has injective spatial tensor
homomorphism), and it is a cross norm, $`\|a \otimes b\|_{\min} = \|a\| \, \|b\|`
({forward}`TauCeti.minTensorNorm_tmul`). For closed concrete operator algebras it dominates the
spatial norm of the given representations
({forward}`NonUnitalStarSubalgebra.spatialNorm_le_minTensorNorm`), hence so does the maximal norm
({forward}`NonUnitalStarSubalgebra.spatialNorm_le_maxTensorNorm`). If a star homomorphism
$`\Phi` carries $`A \otimes_{\mathbb{C}} B` bijectively onto a C\*-algebra, the minimal norm is
$`\|\Phi(x)\|` ({forward}`TauCeti.minTensorNorm_eq_norm_of_bijective`).

By representation independence of the spatial norm (Takesaki I, Theorem IV.4.9;
{name}`TauCeti.norm_spatialTensorLinearMap_map_le`), a pair of faithful representations attains
the supremum: the minimal norm is the norm of $`(\pi \otimes \rho)(x)` for *every* pair of
faithful representations, on Hilbert spaces in any universes
({forward}`TauCeti.minTensorNorm_eq_norm_spatialTensorHom`), and it bounds
$`\|(\pi \otimes \rho)(x)\|` for every pair of representations
({forward}`TauCeti.norm_spatialTensorHom_le_minTensorNorm`). For closed concrete operator
algebras it is the spatial norm ({forward}`NonUnitalStarSubalgebra.minTensorNorm_eq_spatialNorm`),
that is, the norm in the spatial tensor product $`A \otimes_{\min} B`
({forward}`NonUnitalStarSubalgebra.norm_toMinTensor_eq_minTensorNorm`). Hence the minimal norm is
*functorial*: star homomorphisms $`\varphi : A \to A'` and $`\psi : B \to B'` give
$`\|(\varphi \otimes \psi)(x)\|_{\min} \le \|x\|_{\min}`
({forward}`TauCeti.minTensorNorm_mapNonUnitalStarAlgHom_le`), with equality for injective
$`\varphi` and $`\psi` ({forward}`TauCeti.minTensorNorm_mapNonUnitalStarAlgHom`), and it is
invariant under the flip $`A \otimes_{\mathbb{C}} B \simeq B \otimes_{\mathbb{C}} A`
({forward}`TauCeti.minTensorNorm_comm`).

The completion $`A \otimes_{\min} B` is MinTensorProduct, in
{module -checked}`TauCeti.Analysis.CStarAlgebra.MinTensor.Product`. That every C\*-norm on
$`A \otimes_{\mathbb{C}} B` dominates the minimal norm is not in this file.

## Main declarations

* {forward}`TauCeti.minTensorNorm`: the minimal C\*-norm on $`A \otimes_{\mathbb{C}} B`, with
  {forward}`TauCeti.norm_spatialTensorHom_le_minTensorNorm` and
  {forward}`TauCeti.minTensorNorm_le_maxTensorNorm`.
* {forward}`TauCeti.minTensorNorm_eq_norm_spatialTensorHom`: the minimal norm is the spatial norm
  through any pair of faithful representations.
* {forward}`TauCeti.minTensorNorm_mapNonUnitalStarAlgHom_le`,
  {forward}`TauCeti.minTensorNorm_mapNonUnitalStarAlgHom` and
  {forward}`TauCeti.minTensorNorm_comm`: functoriality and flip invariance.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.1–II.9.2.3.
* M. Takesaki, _Theory of Operator Algebras I_, Chapter IV, §4.
-/

public section

noncomputable section

open UniformSpace TensorProduct ContinuousLinearMap

universe u v

namespace TauCeti

variable (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

open RepresentationPair

/-- The *minimal C\*-norm* $`\|x\|_{\min}` on {lean}`A ⊗[ℂ] B`: the supremum of
$`\|(\pi \otimes \rho)(x)\|` over all pairs of representations $`\pi` of {lean}`A` and $`\rho` of
{lean}`B` on Hilbert spaces in the universes of {lean}`A` and {lean}`B`, where
$`\pi \otimes \rho : A \otimes_{\mathbb{C}} B \to B(E \otimes_2 F)` is the spatial tensor
homomorphism, written as the integrated form of the commuting spatial pair
({name}`TauCeti.CommutingRepresentationPair.tensorHom_spatial`). -/
def minTensorNorm (x : A ⊗[ℂ] B) : ℝ :=
  supTensorNorm (RepresentationPair.spatial (A := A) (B := B)) x

/-- Unfolding {name}`TauCeti.minTensorNorm`. -/
theorem minTensorNorm_def (x : A ⊗[ℂ] B) :
    minTensorNorm A B x = ⨆ p : RepresentationPair A B, ‖p.left.spatialTensorHom p.right x‖ := by
  simp_rw [minTensorNorm, supTensorNorm_def, CommutingRepresentationPair.tensorHom_spatial]

variable {A B}

/-- The minimal norm dominates the spatial norm of every pair of representations, on Hilbert
spaces in any universes. -/
theorem norm_spatialTensorHom_le_minTensorNorm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)) (x : A ⊗[ℂ] B) :
    ‖π.spatialTensorHom ρ x‖ ≤ minTensorNorm A B x := by
  obtain ⟨E', _, _, _, σ, hσ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A
  obtain ⟨F', _, _, _, τ, hτ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation B
  calc ‖π.spatialTensorHom ρ x‖ ≤ ‖σ.spatialTensorHom τ x‖ := by
        rw [NonUnitalStarAlgHom.spatialTensorHom_apply,
          NonUnitalStarAlgHom.spatialTensorHom_apply]
        exact norm_spatialTensorLinearMap_map_le π ρ σ τ hσ hτ x
    _ ≤ minTensorNorm A B x := by
        rw [← CommutingRepresentationPair.tensorHom_spatial]
        exact norm_tensorHom_le_supTensorNorm RepresentationPair.spatial ⟨E', F', σ, τ⟩ x

/-- To bound the minimal norm it suffices to bound every pair of representations. -/
theorem minTensorNorm_le_of_forall {x : A ⊗[ℂ] B} {c : ℝ}
    (h : ∀ p : RepresentationPair A B, ‖p.left.spatialTensorHom p.right x‖ ≤ c) :
    minTensorNorm A B x ≤ c := by
  rw [minTensorNorm_def]
  exact ciSup_le h

/-- *The minimal norm is at most the maximal norm*: $`\|x\|_{\min} \le \|x\|_{\max}`. -/
theorem minTensorNorm_le_maxTensorNorm (x : A ⊗[ℂ] B) :
    minTensorNorm A B x ≤ maxTensorNorm A B x :=
  supTensorNorm_le_maxTensorNorm _ x

theorem minTensorNorm_nonneg (x : A ⊗[ℂ] B) : 0 ≤ minTensorNorm A B x :=
  supTensorNorm_nonneg _ x

/-- The minimal norm of $`\Sigma a_i \otimes b_i` is at most $`\Sigma \|a_i\| \|b_i\|`. -/
theorem minTensorNorm_le_sum {ι : Type*} (s : Finset ι) (a : ι → A) (b : ι → B) :
    minTensorNorm A B (∑ i ∈ s, a i ⊗ₜ b i) ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ :=
  supTensorNorm_le_sum _ s a b

theorem minTensorNorm_tmul_le (a : A) (b : B) : minTensorNorm A B (a ⊗ₜ b) ≤ ‖a‖ * ‖b‖ :=
  supTensorNorm_tmul_le _ a b

@[simp]
theorem minTensorNorm_zero : minTensorNorm A B 0 = 0 :=
  supTensorNorm_zero _

theorem minTensorNorm_add_le (x y : A ⊗[ℂ] B) :
    minTensorNorm A B (x + y) ≤ minTensorNorm A B x + minTensorNorm A B y :=
  supTensorNorm_add_le _ x y

theorem minTensorNorm_smul (c : ℂ) (x : A ⊗[ℂ] B) :
    minTensorNorm A B (c • x) = ‖c‖ * minTensorNorm A B x :=
  supTensorNorm_smul _ c x

@[simp]
theorem minTensorNorm_neg (x : A ⊗[ℂ] B) : minTensorNorm A B (-x) = minTensorNorm A B x :=
  supTensorNorm_neg _ x

@[simp]
theorem minTensorNorm_star (x : A ⊗[ℂ] B) : minTensorNorm A B (star x) = minTensorNorm A B x :=
  supTensorNorm_star _ x

theorem minTensorNorm_mul_le (x y : A ⊗[ℂ] B) :
    minTensorNorm A B (x * y) ≤ minTensorNorm A B x * minTensorNorm A B y :=
  supTensorNorm_mul_le _ x y

/-- *The C\*-identity* for the minimal norm. -/
theorem minTensorNorm_star_mul_self (x : A ⊗[ℂ] B) :
    minTensorNorm A B (star x * x) = minTensorNorm A B x ^ 2 :=
  supTensorNorm_star_mul_self _ x

/-- The minimal norm is definite: it vanishes only at $`0`. -/
@[simp]
theorem minTensorNorm_eq_zero_iff {x : A ⊗[ℂ] B} : minTensorNorm A B x = 0 ↔ x = 0 :=
  supTensorNorm_eq_zero_iff _
    ((exists_tensorHom_spatial_injective_and_norm_tensorHom_spatial_tmul A B).imp fun _ h ↦ h.1)

/-- The minimal norm is a *cross norm*: $`\|a \otimes b\|_{\min} = \|a\| \, \|b\|`. -/
@[simp]
theorem minTensorNorm_tmul (a : A) (b : B) : minTensorNorm A B (a ⊗ₜ b) = ‖a‖ * ‖b‖ :=
  supTensorNorm_tmul _
    ((exists_tensorHom_spatial_injective_and_norm_tensorHom_spatial_tmul A B).imp fun _ h ↦ h.2 a b)

/-- *The minimal norm is the spatial norm through any faithful pair* (representation independence,
Takesaki I, Theorem IV.4.9): for injective star homomorphisms $`\pi : A \to B(E)` and
$`\rho : B \to B(F)`, on Hilbert spaces in any universes,
$`\|x\|_{\min} = \|(\pi \otimes \rho)(x)\|`. -/
theorem minTensorNorm_eq_norm_spatialTensorHom {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)} {ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)}
    (hπ : Function.Injective π) (hρ : Function.Injective ρ) (x : A ⊗[ℂ] B) :
    minTensorNorm A B x = ‖π.spatialTensorHom ρ x‖ := by
  refine le_antisymm (minTensorNorm_le_of_forall fun p ↦ ?_)
    (norm_spatialTensorHom_le_minTensorNorm π ρ x)
  rw [NonUnitalStarAlgHom.spatialTensorHom_apply, NonUnitalStarAlgHom.spatialTensorHom_apply]
  exact norm_spatialTensorLinearMap_map_le p.left p.right π ρ hπ hρ x

/-- *Functoriality of the minimal norm*: star homomorphisms $`\varphi : A \to A'` and
$`\psi : B \to B'` give $`\|(\varphi \otimes \psi)(x)\|_{\min} \le \|x\|_{\min}`. -/
theorem minTensorNorm_mapNonUnitalStarAlgHom_le {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    minTensorNorm A' B' (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ x) ≤
      minTensorNorm A B x := by
  obtain ⟨E, _, _, _, π, hπ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A'
  obtain ⟨F, _, _, _, ρ, hρ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation B'
  rw [minTensorNorm_eq_norm_spatialTensorHom hπ hρ,
    NonUnitalStarAlgHom.spatialTensorHom_mapNonUnitalStarAlgHom]
  exact norm_spatialTensorHom_le_minTensorNorm _ _ x

/-- *Injective star homomorphisms are isometric for the minimal norm*: for injective
$`\varphi : A \to A'` and $`\psi : B \to B'`,
$`\|(\varphi \otimes \psi)(x)\|_{\min} = \|x\|_{\min}`. -/
theorem minTensorNorm_mapNonUnitalStarAlgHom {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] {φ : A →⋆ₙₐ[ℂ] A'} {ψ : B →⋆ₙₐ[ℂ] B'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (x : A ⊗[ℂ] B) :
    minTensorNorm A' B' (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ x) =
      minTensorNorm A B x := by
  obtain ⟨E, _, _, _, π, hπ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A'
  obtain ⟨F, _, _, _, ρ, hρ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation B'
  rw [minTensorNorm_eq_norm_spatialTensorHom hπ hρ,
    minTensorNorm_eq_norm_spatialTensorHom (π := π.comp φ) (ρ := ρ.comp ψ) (hπ.comp hφ)
      (hρ.comp hψ), NonUnitalStarAlgHom.spatialTensorHom_mapNonUnitalStarAlgHom]

/-- *Flip invariance of the minimal norm*: $`\|\tau(x)\|_{\min} = \|x\|_{\min}` for the flip
$`\tau : A \otimes_{\mathbb{C}} B \simeq B \otimes_{\mathbb{C}} A`. -/
@[simp]
theorem minTensorNorm_comm (x : A ⊗[ℂ] B) :
    minTensorNorm B A (TensorProduct.comm ℂ A B x) = minTensorNorm A B x := by
  obtain ⟨E, _, _, _, π, hπ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A
  obtain ⟨F, _, _, _, ρ, hρ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation B
  rw [minTensorNorm_eq_norm_spatialTensorHom hρ hπ, minTensorNorm_eq_norm_spatialTensorHom hπ hρ,
    NonUnitalStarAlgHom.spatialTensorHom_apply, NonUnitalStarAlgHom.spatialTensorHom_apply,
    TensorProduct.map_comm, norm_spatialTensorLinearMap_comm]

/-- If a star homomorphism {lean}`Φ` carries {lean}`A ⊗[ℂ] B` bijectively onto a C\*-algebra, the
minimal norm is {lean}`‖Φ x‖`. -/
theorem minTensorNorm_eq_norm_of_bijective {D : Type*} [NonUnitalCStarAlgebra D]
    {Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΦ : Function.Bijective Φ) (x : A ⊗[ℂ] B) :
    minTensorNorm A B x = ‖Φ x‖ :=
  supTensorNorm_eq_norm_of_bijective _ hΦ
    ((exists_tensorHom_spatial_injective_and_norm_tensorHom_spatial_tmul A B).imp fun _ h ↦ h.1) x

end TauCeti

namespace NonUnitalStarSubalgebra

open TauCeti

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E)) (B : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F))
  [IsClosed (A : Set (E →L[ℂ] E))] [IsClosed (B : Set (F →L[ℂ] F))]

/-- For closed concrete operator algebras $`A \subseteq B(E)` and $`B \subseteq B(F)`, the minimal
norm is the spatial norm relative to the given representations. -/
theorem minTensorNorm_eq_spatialNorm (x : A ⊗[ℂ] B) : minTensorNorm A B x = A.spatialNorm B x := by
  rw [spatialNorm_def, spatialTensorHom_def]
  exact minTensorNorm_eq_norm_spatialTensorHom Subtype.val_injective Subtype.val_injective x

/-- For closed concrete operator algebras, the norm of {lean}`x` in the spatial tensor product
$`A \otimes_{\min} B` is its minimal norm. -/
theorem norm_toMinTensor_eq_minTensorNorm (x : A ⊗[ℂ] B) :
    ‖toMinTensor A B x‖ = minTensorNorm A B x := by
  rw [norm_toMinTensor, minTensorNorm_eq_spatialNorm]

/-- For closed concrete operator algebras $`A \subseteq B(E)` and $`B \subseteq B(F)`, the minimal
norm dominates the spatial norm relative to the given representations. -/
theorem spatialNorm_le_minTensorNorm (x : A ⊗[ℂ] B) : A.spatialNorm B x ≤ minTensorNorm A B x :=
  (minTensorNorm_eq_spatialNorm A B x).ge

/-- *The spatial norm is at most the maximal norm*: for closed concrete operator algebras
$`A \subseteq B(E)` and $`B \subseteq B(F)`, the spatial norm {lean}`A.spatialNorm B x` is at most
$`\|x\|_{\max}`. -/
theorem spatialNorm_le_maxTensorNorm (x : A ⊗[ℂ] B) : A.spatialNorm B x ≤ maxTensorNorm A B x :=
  (spatialNorm_le_minTensorNorm A B x).trans (minTensorNorm_le_maxTensorNorm x)

end NonUnitalStarSubalgebra
