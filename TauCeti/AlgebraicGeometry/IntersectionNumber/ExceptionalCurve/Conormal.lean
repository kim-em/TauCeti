/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Conormal.ProjectiveLine
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of conormal sections of an exceptional curve

Let $`E \subseteq X` be an exceptional curve of the first kind, cut out by the ideal sheaf $`I`, and
write $`\iota : E \longrightarrow X` for its inclusion. The restrictions $`\iota^* I^n` of the
powers of $`I` are the powers $`\mathcal{C}^n` of the conormal bundle $`\mathcal{C} = \iota^* I` of
$`E`, and since $`\mathcal{C}` is the twisting sheaf $`\mathcal{O}(1)` on
$`E \cong \mathbb{P}^1_{\kappa}`, the conormal power $`\mathcal{C}^n` is $`\mathcal{O}(n)`. Global
sections of $`\mathcal{O}(n)` are the forms of degree $`n` in two variables, and every form of
degree $`m + n` is a sum of products of forms of degrees $`m` and $`n`. Hence the multiplication

  $`\Gamma(E, \iota^* I^m) \otimes \Gamma(E, \iota^* I^n) \to \Gamma(E, \iota^* I^{m+n})`,

restricting the multiplication $`I^m \otimes I^n \longrightarrow I^{m+n}` of local functions to
$`E`, is surjective: the graded ring $`\bigoplus_n \Gamma(E, \mathcal{C}^n)` is generated in degree
one.

This is the multiplicative input to the computation of the ring of functions on the formal
neighbourhood of $`E` in Castelnuovo's contraction theorem: there the functions are filtered by
their order of vanishing along $`E`, the graded pieces of this filtration are computed by the
$`\Gamma(E, \mathcal{C}^n)`, and their generation in degree one is what makes the completed local
ring at the contracted point a power series ring in two variables.

## Main results

* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_pullback_pow)}`IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_pullback_pow`:
  the tensor map
  $`\Gamma(E, \iota^* I^m) \otimes \Gamma(E, \iota^* I^n) \to \Gamma(E, \iota^* I^m \otimes \iota^* I^n)`
  of sections is surjective.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_comp_map_pullback_reesMul)}`IsExceptionalCurveOfFirstKind.surjective_sectionsFunctor_μ_comp_map_pullback_reesMul`:
  the multiplication
  $`\Gamma(E, \iota^* I^m) \otimes \Gamma(E, \iota^* I^n) \to \Gamma(E, \iota^* I^{m+n})` is
  surjective.

## References

* [The Stacks Project, Lemma 54.16.3 (0C2K)](https://stacks.math.columbia.edu/tag/0C2K), whose proof
  uses that $`\bigoplus_n \Gamma(E, \mathcal{C}^n)` is the polynomial ring $`\kappa[T_0, T_1]`.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  [QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Conormal.lean](https://github.com/q-painleve-lean/QPainleve/blob/main/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Conormal.lean).
-/

public section

open CategoryTheory Functor.LaxMonoidal
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace IsExceptionalCurveOfFirstKind

variable (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- *Conormal sections of an exceptional curve generate under products.* For an exceptional curve of
the first kind $`E`, cut out by {lean}`I`, with inclusion $`\iota : E \longrightarrow X`, every
global section of $`\iota^* I^m \otimes \iota^* I^n` is a sum of tensor products of global sections
of the conormal powers $`\iota^* I^m` and $`\iota^* I^n`, which are $`\mathcal{O}(m)` and
$`\mathcal{O}(n)` on $`E \cong \mathbb{P}^1_{\kappa}`. -/
theorem surjective_sectionsFunctor_μ_pullback_pow (m n : ℕ) :
    Function.Surjective (μ (sectionsFunctor ⊤) ((pullback I.subschemeι).obj (I ^ m).sheaf)
      ((pullback I.subschemeι).obj (I ^ n).sheaf)) := by
  obtain ⟨κ, _, e, ha⟩ := hE.exists_iso
  -- Transport the question to `ℙ¹_κ` along `e`.
  rw [e.hom.surjective_sectionsFunctor_μ_iff_pullback _ ⊤ e.hom.opensRange_of_isIso.ge]
  obtain ⟨hm⟩ := hE.isEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf e.hom ha m
  obtain ⟨hn⟩ := hE.isEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf e.hom ha n
  exact (surjective_sectionsFunctor_μ_iff_of_iso hm hn).mpr
    (SymmetricAlgebra.surjective_sectionsFunctor_μ_twistingSheaf m n (Pi.basisFun κ (Fin 2)))

/-- *Multiplication of conormal sections of an exceptional curve is surjective.* For an exceptional
curve of the first kind $`E`, cut out by {lean}`I`, with inclusion $`\iota : E \longrightarrow X`,
the multiplication
$`\Gamma(E, \iota^* I^m) \otimes \Gamma(E, \iota^* I^n) \to \Gamma(E, \iota^* I^{m+n})`, the
restriction to $`E` of the multiplication $`I^m \otimes I^n \longrightarrow I^{m+n}` of local
functions, is surjective. Equivalently, the graded ring $`\bigoplus_n \Gamma(E, \iota^* I^n)` of the
conormal powers is generated by its degree-one part. -/
theorem surjective_sectionsFunctor_μ_comp_map_pullback_reesMul (m n : ℕ) :
    Function.Surjective
      (μ (sectionsFunctor ⊤) ((pullback I.subschemeι).obj (I ^ m).sheaf)
          ((pullback I.subschemeι).obj (I ^ n).sheaf) ≫
        (sectionsFunctor ⊤).map
          (μ (pullback I.subschemeι) (I ^ m).sheaf (I ^ n).sheaf ≫
            (pullback I.subschemeι).map (I.reesMul m n))) := by
  -- The restricted multiplication is an isomorphism, since `Iⁿ` is invertible.
  have := isIso_sheafMul (I ^ m) (isEffectiveCartier_pow hE.isEffectiveCartier n)
  have : IsIso (I.reesMul m n) := by
    rw [reesMul_def]
    infer_instance
  rw [ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).surjective.comp
    (hE.surjective_sectionsFunctor_μ_pullback_pow m n)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
