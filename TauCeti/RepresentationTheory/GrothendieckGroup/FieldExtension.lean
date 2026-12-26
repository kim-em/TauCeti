/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.LinearAlgebra.Dimension.End
public import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality
public import TauCeti.RepresentationTheory.GrothendieckGroup.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan and Euler matrices of a finite field extension

Let $`K / k` be a finite field extension, and regard $`K` as a finite-dimensional $`k`-algebra. Its
only indecomposable finitely generated projective module and its only simple module are both $`K`
itself, and every $`K`-module is projective, so every higher $`\operatorname{Ext}` group vanishes
({name}`CategoryTheory.Abelian.Ext.subsingleton_of_projective`). The Cartan matrix is therefore the
one-by-one identity matrix, and the multiplicity pairing of $`[K]` with $`[K]` is $`1`. The
endomorphism algebra $`\operatorname{End}_K(K) = K` has $`k`-dimension $`[K : k]`, however, so the
Ext-Euler value $`\chi(K, K) = \dim_k \operatorname{Hom}_K(K, K)` is $`[K : k]` and the Ext-Euler
matrix of the simple module is $`[K : k]`.

When $`K \ne k`, the simple module $`K` is not absolutely simple, and this separates the raw Hom
dimension from the multiplicity pairing:

* the general-field identity
  $`C^T \cdot E = \operatorname{diagonal}(i \mapsto \dim_k \operatorname{End}_A(S_i))` of
  {name}`TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_eq_diagonal` reads $`[1] \cdot [d] = [d]`
  with $`d = [K : k]`, while the unweighted identity $`C^T \cdot E = 1` fails;
* the Euler form differs from the multiplicity pairing and is not a perfect pairing over
  $`\mathbb{Z}`.

For $`k = \mathbb{R}` and $`K = \mathbb{C}`: the Cartan matrix is $`[1]`, the endomorphism algebra
is $`\mathbb{C}` with $`\dim_{\mathbb{R}} \mathbb{C} = 2`, the Ext-Euler matrix is $`[2]`, and the
multiplicity pairing is $`[1]`.

## Main results

* {forward}`TauCeti.cartanMatrix_field`: the Cartan matrix of a field is $`1`.
* {forward}`TauCeti.extEulerMatrix_field`: the Ext-Euler matrix of $`K` as a $`k`-algebra is
  $`[K : k]`.
* {forward}`TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_field_ne_one`: $`C^T \cdot E \ne 1`
  when $`[K : k] \ne 1`.
* {forward}`TauCeti.projectiveExtEuler_field`: $`\chi([K], [K]) = [K : k]`.
* {forward}`TauCeti.projectiveExtEuler_ne_projectiveSimplePairing_field` and
  {forward}`TauCeti.not_isPerfPair_projectiveExtEuler_field`: when $`[K : k] \ne 1`, the Euler form
  is not the multiplicity pairing and is not perfect.
* {forward}`TauCeti.extEulerMatrix_complex` and {forward}`TauCeti.projectiveExtEuler_complex`: for
  $`\mathbb{C}` over $`\mathbb{R}`, the Ext-Euler matrix is $`2` and
  $`\chi([\mathbb{C}], [\mathbb{C}]) = 2`.

## References

* Peter Webb, _A Course in Finite Group Representation Theory_, Chapter 7, Section 7.4, Proposition
  7.4.1 and Corollary 7.4.2, for the factor $`\dim_k \operatorname{End}_A(S)` over a general field.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped Matrix ModuleCat.Algebra

universe u

variable (k : Type*) [Field k] (K : Type u) [Field K]

/-! ### The projective and simple module of a field -/

/-- {lean}`K` is, up to isomorphism, the only indecomposable finitely generated projective
{lean}`K`-module. -/
theorem isExhaustiveIndecomposableProjectiveFamily_field :
    IsExhaustiveIndecomposableProjectiveFamily fun _ : Unit ↦ FiniteProjectiveModules.of K K :=
  isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing _ (LinearEquiv.refl _ _)

/-- {lean}`K` is, up to isomorphism, the only simple finitely generated {lean}`K`-module. -/
theorem isExhaustiveSimpleFamily_field :
    IsExhaustiveSimpleFamily fun _ : Unit ↦ FGModuleCat.of K K :=
  isExhaustiveSimpleFamily_of_isLocalRing _

/-- *The Cartan matrix of a field is the one-by-one identity matrix*, in the bases given by the
field as a projective and as a simple module over itself. -/
@[simp]
theorem cartanMatrix_field :
    cartanMatrix (fun _ : Unit ↦ FiniteProjectiveModules.of K K) (fun _ : Unit ↦ FGModuleCat.of K K)
      (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
      (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
      (isExhaustiveSimpleFamily_field K) = 1 :=
  cartanMatrix_eq_one_of_isSemisimpleRing _ _ _ _ _ _ _ (f := fun _ ↦ LinearMap.id)
    fun _ ↦ Function.surjective_id

/-! ### Euler values over a subfield -/

variable [Algebra k K] [FiniteDimensional k K]

omit [FiniteDimensional k K] in
/-- A bundled {lean}`K`-module isomorphic to {lean}`K` has an endomorphism algebra of
{lean}`k`-dimension $`[K : k]` ({name}`LinearEquiv.finrank_end`). It is stated for a bundled
{lean}`M` so that the {lean}`k`-module structure is the one that
{module}`Mathlib.Algebra.Category.ModuleCat.Algebra` puts on a bundled {lean}`K`-module, which is
the structure in the Ext-Euler lemmas. Stated directly for {lean}`FGModuleCat.of K K`, instance
search would instead pick {name}`Algebra.toModule` on the carrier {lean}`K`, which is not
definitionally equal to it for an abstract {lean}`Algebra k K`. Below it is applied to
{lean}`M = (FGModuleCat.of K K).obj`, whose carrier is {lean}`K` by definition, so that
{lean}`LinearEquiv.refl K K` serves as {lean}`e`. -/
private theorem finrank_end_of_linearEquiv {M : ModuleCat.{u} K} (e : M ≃ₗ[K] K) :
    Module.finrank k (Module.End K M) = Module.finrank k K :=
  LinearEquiv.finrank_end k e

/-- *The Ext-Euler matrix of a finite field extension.* For {lean}`K` as a finite-dimensional
{lean}`k`-algebra, the Ext-Euler matrix of its simple module {lean}`K` is the one-by-one matrix
$`[K : k]`: $`\chi(K, K) = \dim_k \operatorname{End}_K(K) = \dim_k K`. Euler admissibility holds
because every finitely generated {lean}`K`-module is its own finite projective resolution. -/
theorem extEulerMatrix_field :
    extEulerMatrix (ModuleCat.isFG K) (ModuleCat.isFG K)
        (isExtensionClosed_finiteModules K) (isExtensionClosed_finiteModules K)
        (isEulerAdmissibleOn_isFG k (finiteModules_le_admitsFiniteResolution K))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv) =
      (Module.finrank k K : Matrix Unit Unit ℤ) := by
  rw [extEulerMatrix_eq_diagonal_of_isSemisimpleRing,
    finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)]
  exact Matrix.diagonal_natCast _

/-- *The unweighted Cartan/Ext-Euler identity fails for a proper field extension.* When
$`[K : k] \ne 1`, the simple module {lean}`K` is not absolutely simple, and $`C^T \cdot E = [K : k]`
is not the identity matrix. Thus the hypothesis $`\dim_k \operatorname{End}_A(S i) = 1` of
{name}`TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_eq_one` cannot be dropped. -/
theorem cartanMatrix_transpose_mul_extEulerMatrix_field_ne_one
    (h : Module.finrank k K ≠ 1) :
    (cartanMatrix (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
        (fun _ : Unit ↦ FGModuleCat.of K K)
        (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
        (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
        (isExhaustiveSimpleFamily_field K))ᵀ *
      extEulerMatrix (ModuleCat.isFG K) (ModuleCat.isFG K)
        (isExtensionClosed_finiteModules K) (isExtensionClosed_finiteModules K)
        (isEulerAdmissibleOn_isFG k (finiteModules_le_admitsFiniteResolution K))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv) ≠ 1 := by
  rw [cartanMatrix_field, extEulerMatrix_field]
  refine fun h' ↦ h ?_
  simpa [Matrix.natCast_apply] using congrFun (congrFun h' ()) ()

/-- *The Euler form of {lean}`K` against itself is $`[K : k]`*:
$`\chi([K], [K]) = \dim_k \operatorname{Hom}_K(K, K)`. By contrast, the multiplicity pairing of
$`[K]` with $`[K]` is $`1` ({name}`TauCeti.projectiveSimplePairing_basis`). -/
theorem projectiveExtEuler_field :
    projectiveExtEuler k K (ExactK0.of (FiniteProjectiveModules.of K K))
      (ExactK0.of (FGModuleCat.of K K)) = Module.finrank k K := by
  rw [projectiveExtEuler_of_of]
  exact_mod_cast finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)

/-- *The Euler form of a proper field extension is not the multiplicity pairing*: when
$`[K : k] \ne 1`, the simple module {lean}`K` is not absolutely simple. -/
theorem projectiveExtEuler_ne_projectiveSimplePairing_field (h : Module.finrank k K ≠ 1) :
    projectiveExtEuler k K ≠
      projectiveSimplePairing (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
        (fun _ : Unit ↦ FGModuleCat.of K K)
        (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
        (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
        (isExhaustiveSimpleFamily_field K) := by
  rw [Ne, projectiveExtEuler_eq_projectiveSimplePairing_iff _ _ _ _ _ _ _
    (f := fun _ ↦ LinearMap.id) fun _ ↦ isProjectiveCover_id]
  exact fun h' ↦ h ((finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)).symm.trans (h' ()))

/-- *The Euler form of a proper field extension is not perfect over $`\mathbb{Z}`*: when
$`[K : k] \ne 1`, every value $`\chi(x, [K])` is divisible by $`[K : k]`, so the coordinate
functional of $`[K]` is not of the form $`\chi(x, -)`. -/
theorem not_isPerfPair_projectiveExtEuler_field (h : Module.finrank k K ≠ 1) :
    ¬ (projectiveExtEuler k K).IsPerfPair := by
  rw [projectiveExtEuler_isPerfPair_iff (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
    (fun _ : Unit ↦ FGModuleCat.of K K)
    (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
    (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
    (isExhaustiveSimpleFamily_field K) (f := fun _ ↦ LinearMap.id) fun _ ↦ isProjectiveCover_id]
  exact fun h' ↦ h ((finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)).symm.trans (h' ()))

/-! ### The complex numbers over the reals -/

/-- *The Ext-Euler matrix of $`\mathbb{C}` over $`\mathbb{R}` is $`[2]`*, although its Cartan matrix
is $`[1]` ({name}`TauCeti.cartanMatrix_field`): the simple module $`\mathbb{C}` has
$`\operatorname{End}_{\mathbb{C}}(\mathbb{C}) = \mathbb{C}`, of real dimension two. -/
theorem extEulerMatrix_complex :
    extEulerMatrix (ModuleCat.isFG ℂ) (ModuleCat.isFG ℂ)
        (isExtensionClosed_finiteModules ℂ) (isExtensionClosed_finiteModules ℂ)
        (isEulerAdmissibleOn_isFG ℝ (finiteModules_le_admitsFiniteResolution ℂ))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of ℂ ℂ) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field ℂ)).map
            (finiteModulesExactK0Equiv ℂ).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of ℂ ℂ) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field ℂ)).map
            (finiteModulesExactK0Equiv ℂ).toIntLinearEquiv) = 2 := by
  rw [extEulerMatrix_field, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- *The Euler form of $`\mathbb{C}` over $`\mathbb{R}` pairs $`[\mathbb{C}]` with itself to $`2`*,
whereas the multiplicity pairing gives $`1` ({name}`TauCeti.projectiveSimplePairing_basis`). -/
theorem projectiveExtEuler_complex :
    projectiveExtEuler ℝ ℂ (ExactK0.of (FiniteProjectiveModules.of ℂ ℂ))
      (ExactK0.of (FGModuleCat.of ℂ ℂ)) = 2 := by
  rw [projectiveExtEuler_field, Complex.finrank_real_complex, Nat.cast_ofNat]

end TauCeti
