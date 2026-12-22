/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.Algebra.MonoidAlgebra.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential graded module $`\bigoplus_{k \in \mathbb{Z}} R[k]`

The module $`\bigoplus_{k \in \mathbb{Z}} R[k]` with zero differential has one copy of $`R` in every
degree. It is the ring $`R[T;T^{-1}]` of Laurent polynomials graded by the exponent
({name}`AddMonoidAlgebra.grade`), with zero differential, a differential graded right module over
the trivially graded ring $`R`. Restricted along an augmentation $`\varepsilon : A \to R`, it is a
differential graded right module over $`A` on which $`a` acts by the scalar $`\varepsilon(a)`. For
the chains on the Moore loops of a space and their augmentation, this is a DG local system on which
the loops act trivially.

Its cohomology is $`R` in every degree, so it is bounded neither below nor above. These are the
test coefficients for statements about DG coefficients whose cohomology is unbounded on both
sides.

Over a DG algebra concentrated in nonpositive cohomological degrees, such as the chains on Moore
loops, its canonical truncation $`\tau^{\le k}` ({name}`TauCeti.DGRightModuleCat.truncLE`) is the
sub-DG module $`\bigoplus_{j \le k} R[j]`, one copy of $`R` in each degree $`j \le k`: its
differential vanishes ({forward}`TauCeti.DGAlgAugmentation.truncLE_laurentPolynomial_d_eq_zero`),
its inclusion into $`\bigoplus_{k \in \mathbb{Z}} R[k]` is an isomorphism on cohomology in degrees
$`p \le k`
({forward}`TauCeti.DGAlgAugmentation.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial`),
and its cohomology vanishes above $`k`
({forward}`TauCeti.DGAlgAugmentation.isZero_truncLE_laurentPolynomial_homology`). In the homological
grading $`C_j = C^{-j}` of DG local systems, the good truncation $`\tau_{\ge m}` of
$`\bigoplus_k R[k]` is $`R` in every degree $`\ge m`: its homology is bounded below, and the
truncations increase to $`\bigoplus_k R[k]` as $`m \to -\infty`.

## Main definitions

* {forward}`TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`: the cohomology of
  $`\bigoplus_k R[k]` is $`R` in every degree.
* {forward}`TauCeti.DGAlgAugmentation.truncLELaurentPolynomialHomologyIso`: the cohomology of its
  truncation $`\tau^{\le k}` is $`R` in every degree $`p \le k`.

## Main results

* {forward}`TauCeti.isDGRightModule_laurentPolynomial`: Laurent polynomials graded by the exponent,
  with zero differential, form a differential graded right module over the trivially graded ring.
* {forward}`TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`: their restriction along an
  augmentation.
* {forward}`TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`: on the restriction, $`a` acts by
  $`\varepsilon(a)`.
* {forward}`TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_hom_homologyπ_apply` and
  {forward}`TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_inv_apply`: the class of a cycle
  of degree $`p` goes to its coefficient of $`T^p`, and $`r` comes from the class of $`r T^p`.
* {forward}`TauCeti.DGAlgAugmentation.truncLE_laurentPolynomial_d_eq_zero`: the truncation
  $`\tau^{\le k}` has zero differential.
* An unnamed instance makes every term of the truncation $`\tau^{\le k}` a flat $`R`-module, so that
  {name (scope := "TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain")}`CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat`
  applies to it.
* {forward}`TauCeti.DGAlgAugmentation.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial` and
  {forward}`TauCeti.DGAlgAugmentation.isZero_truncLE_laurentPolynomial_homology`: its cohomology is
  that of $`\bigoplus_k R[k]` in degrees $`p \le k`, through the inclusion, and vanishes above $`k`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary 4.17.
-/

public section

noncomputable section

open CategoryTheory MulOpposite HomologicalComplex
open scoped LaurentPolynomial

namespace TauCeti

universe u uA

section LaurentPolynomial

variable (R : Type u) [CommRing R]

/-- *The module $`\bigoplus_{k \in \mathbb{Z}} R[k]`.* The Laurent polynomials {lean}`R[T;T⁻¹]`,
graded by the exponent ({name}`AddMonoidAlgebra.grade`), with zero differential, form a differential
graded right module over the trivially graded ring {lean}`R`: a copy of {lean}`R`, spanned by
$`T^k`, in every degree $`k`. -/
theorem isDGRightModule_laurentPolynomial :
    IsDGRightModule (isDGAlgebra_trivialGrading R)
      (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹]) 0 :=
  isDGRightModule_zero _

end LaurentPolynomial

namespace DGAlgAugmentation

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (e : DGAlgAugmentation h)

/-- The Laurent polynomials restricted along the augmentation. -/
local notation "𝓛" => DGRightModule.RestrictScalars e R[T;T⁻¹]

/-- Their grading by the exponent. -/
local notation "ℒ" => IsDGRightModule.restrictScalarsGrading
  (ℳ := (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹])) e

/-- Their zero differential. -/
local notation "δ" => IsDGRightModule.restrictScalarsDifferential
  (dM := (0 : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹])) e

/-- *The module $`\bigoplus_{k \in \mathbb{Z}} R[k]` acted on through an augmentation.* Restricting
the Laurent polynomials {lean}`R[T;T⁻¹]`, graded by the exponent with zero differential, along an
augmentation $`\varepsilon : A \to R` makes them a differential graded right module over {lean}`A`,
on which $`a` acts by the scalar $`\varepsilon(a)`
({forward}`TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`). -/
theorem isDGRightModule_laurentPolynomial : IsDGRightModule h ℒ δ :=
  (TauCeti.isDGRightModule_laurentPolynomial R).restrictScalars e

/-- An element {lean}`a` acts on $`\bigoplus_k R[k]` restricted along the augmentation by the scalar
$`\varepsilon(a)`. -/
@[simp]
theorem op_smul_laurentPolynomial (a : A) (α : 𝓛) : op a • α = e a • α :=
  DGRightModule.RestrictScalars.ext <| by
    rw [DGRightModule.RestrictScalars.val_op_smul, DGRightModule.RestrictScalars.val_smul]
    exact op_smul_eq_smul _ _

/-- Every term of $`\bigoplus_k R[k]` is a copy of {lean}`R`. -/
instance (q : ℤ) : Module.Flat R (ℒ q) :=
  Module.Flat.of_linearEquiv ((IsDGRightModule.restrictScalarsGradingEquiv e q).trans
    (AddMonoidAlgebra.gradeLinearEquiv R q))

/-- The underlying cochain complex of `⊕_k R[k]`. -/
local notation "𝒞" => gradedCochainComplex ℒ δ
  (IsDGRightModule.isHomogeneous (isDGRightModule_laurentPolynomial e))
  fun _ x ↦ IsDGRightModule.sq_zero (isDGRightModule_laurentPolynomial e) x

/-- The differential of $`\bigoplus_k R[k]` vanishes. -/
theorem laurentPolynomial_d_eq_zero (p q : ℤ) : (𝒞).d p q = 0 :=
  gradedCochainComplex_d_eq_zero_of_eq_zero (IsDGRightModule.restrictScalarsDifferential_zero e) _ _

/-- *The cohomology of $`\bigoplus_k R[k]` is {lean}`R` in every degree*: the differential vanishes
and the term of degree {lean}`p` is spanned by $`T^p`. So this cohomology is bounded neither below
nor above. -/
def laurentPolynomialHomologyIso (p : ℤ) : (𝒞).homology p ≅ ModuleCat.of R R :=
  ((𝒞).XIsoHomologyOfDEqZero p (e.laurentPolynomial_d_eq_zero _ _)
      (e.laurentPolynomial_d_eq_zero _ _)).symm ≪≫
    ((gradedCochainComplexXEquiv p).trans ((IsDGRightModule.restrictScalarsGradingEquiv e p).trans
      (AddMonoidAlgebra.gradeLinearEquiv R p))).toModuleIso

/-- {name}`laurentPolynomialHomologyIso` sends the class of a cycle of degree {lean}`p` to its
coefficient of $`T^p`. -/
@[simp]
theorem laurentPolynomialHomologyIso_hom_homologyπ_apply (p : ℤ) (z : (𝒞).cycles p) :
    (e.laurentPolynomialHomologyIso p).hom ((𝒞).homologyπ p z) =
      AddMonoidAlgebra.coeff
        ((gradedCochainComplexXEquiv p ((𝒞).iCycles p z) : 𝓛).val : R[T;T⁻¹]) p := by
  simp [laurentPolynomialHomologyIso, XIsoHomologyOfDEqZero_inv, ← ConcreteCategory.comp_apply]

/-- The inverse of {name}`laurentPolynomialHomologyIso` sends {lean}`r` to the class of the term
$`r T^p` of degree {lean}`p`. -/
theorem laurentPolynomialHomologyIso_inv_apply (p : ℤ) (r : R) :
    (e.laurentPolynomialHomologyIso p).inv r =
      ((𝒞).XIsoHomologyOfDEqZero p (e.laurentPolynomial_d_eq_zero _ _)
          (e.laurentPolynomial_d_eq_zero _ _)).hom
        ((gradedCochainComplexXEquiv p).symm ((IsDGRightModule.restrictScalarsGradingEquiv e p).symm
          ((AddMonoidAlgebra.gradeLinearEquiv R p).symm r))) := by
  rw [laurentPolynomialHomologyIso, Iso.trans_inv, Iso.symm_inv, ConcreteCategory.comp_apply]
  simp

/-! ### The canonical truncations -/

section Truncation

open DGRightModuleCat

variable (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- `⊕_k R[k]`, restricted along the augmentation, as a bundled DG right module. -/
local notation "𝓛'" => DGRightModuleCat.of (isDGRightModule_laurentPolynomial e)

/-- The differential of the truncation $`\tau^{\le k}` of $`\bigoplus_k R[k]` vanishes. -/
theorem truncLE_laurentPolynomial_d_eq_zero (k p q : ℤ) :
    ((𝓛').truncLE h𝒜 k).toCochainComplex.d p q = 0 :=
  gradedCochainComplex_d_eq_zero_of_eq_zero
    ((𝓛').truncLE_differential_eq_zero (IsDGRightModule.restrictScalarsDifferential_zero e) k) _ _

/-- Every term of the truncation $`\tau^{\le k}` of $`\bigoplus_k R[k]` is flat: a copy of {lean}`R`
in degrees $`p \le k` and $`0` above. -/
instance (k p : ℤ) : Module.Flat R (((𝓛').truncLE h𝒜 k).toCochainComplex.X p) := by
  rcases le_or_gt p k with hp | hp
  · have : Module.Flat R ((𝓛').toCochainComplex.X p) :=
      Module.Flat.of_linearEquiv (gradedCochainComplexXEquiv p)
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _
      ((𝓛').bijective_toCochainMap_ιTruncLE_f (IsDGRightModule.restrictScalarsDifferential_zero e)
        hp))
  · have := (𝓛').subsingleton_truncLE_toCochainComplex_X (h𝒜 := h𝒜) hp
    infer_instance

/-- *In degrees $`p \le k` the truncation $`\tau^{\le k}` of $`\bigoplus_k R[k]` has the cohomology
of $`\bigoplus_k R[k]`*: its inclusion induces an isomorphism on cohomology in degree {lean}`p`. -/
theorem isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial {k p : ℤ} (hp : p ≤ k) :
    IsIso (homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p) := by
  have : IsIso ((toCochainMap ((𝓛').ιTruncLE h𝒜 k)).f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ((𝓛').bijective_toCochainMap_ιTruncLE_f (IsDGRightModule.restrictScalarsDifferential_zero e)
        hp)
  -- With zero differentials, the map on cohomology is the map of terms.
  rw [(Iso.eq_inv_comp _).2 (XIsoHomologyOfDEqZero_hom_naturality _ p
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.laurentPolynomial_d_eq_zero _ _) (e.laurentPolynomial_d_eq_zero _ _)).symm]
  infer_instance

/-- *The cohomology of the truncation $`\tau^{\le k}` of $`\bigoplus_k R[k]` vanishes in degrees
$`p > k`.*
-/
theorem isZero_truncLE_laurentPolynomial_homology {k p : ℤ} (hp : k < p) :
    Limits.IsZero (((𝓛').truncLE h𝒜 k).toCochainComplex.homology p) := by
  have := (𝓛').subsingleton_truncLE_toCochainComplex_X (h𝒜 := h𝒜) hp
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (XIsoHomologyOfDEqZero _ p
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)).symm

/-- *The cohomology of the truncation $`\tau^{\le k}` of $`\bigoplus_k R[k]` is {lean}`R` in every
degree $`p \le k`*, through its inclusion into $`\bigoplus_k R[k]` and
{name}`laurentPolynomialHomologyIso`. -/
def truncLELaurentPolynomialHomologyIso {k p : ℤ} (hp : p ≤ k) :
    ((𝓛').truncLE h𝒜 k).toCochainComplex.homology p ≅ ModuleCat.of R R :=
  haveI := e.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial h𝒜 hp
  asIso (homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p) ≪≫ e.laurentPolynomialHomologyIso p

/-- {name}`truncLELaurentPolynomialHomologyIso` is the map induced by the inclusion of the
truncation, followed by {name}`laurentPolynomialHomologyIso`. -/
theorem truncLELaurentPolynomialHomologyIso_hom {k p : ℤ} (hp : p ≤ k) :
    (e.truncLELaurentPolynomialHomologyIso h𝒜 hp).hom =
      homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p ≫
        (e.laurentPolynomialHomologyIso p).hom :=
  (rfl)

end Truncation

end DGAlgAugmentation

end TauCeti
