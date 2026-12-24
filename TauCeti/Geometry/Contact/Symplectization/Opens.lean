/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator.Opens
import TauCeti.Geometry.Contact.Symplectization.Contactomorphism
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectizations over open subsets and lifts of local contactomorphisms

Let $`\xi` be a contact structure on a finite-dimensional manifold $`M`, with annihilator line
$`\xi^0 \subset T\cdot M`, tautological one-form $`\theta_z(v) = z(d\pi\, v)`
({name}`TauCeti.IsContactDistribution.annihilatorLiouvilleForm`) and symplectization
$`\xi^0 \setminus 0` ({name}`TauCeti.IsContactDistribution.annihilatorPunctured`), on which
$`d\theta` is symplectic. For an open subset $`U` of $`M`, the restriction
$`\xi|_U : x \mapsto (d\iota_x)^{-1}(\xi(x))` of $`\xi` along the inclusion $`\iota : U \to M` is a
contact structure on $`U` ({name}`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`), with its
own annihilator line, form $`\theta_U` and symplectization.

The annihilator line of $`\xi|_U` is identified with the part of $`\xi^0` over $`U` by the
diffeomorphism {name}`TauCeti.IsContMDiffDistribution.annihilatorOpensDiffeomorph`. This file shows
that this identification is compatible with the symplectization:

* it pulls $`\theta` back to $`\theta_U`
  ({forward}`TauCeti.IsContactDistribution.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm`),
  hence $`d\theta` back to $`d\theta_U` ({name}`TauCeti.IsContactDistribution` lemma
  {forward (full := TauCeti.IsContactDistribution.mpullback_annihilatorOpensDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm)}`mpullback_annihilatorOpensDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm`);
* it maps the symplectization of $`\xi|_U` onto the part of the symplectization of $`\xi` over $`U`
  ({forward}`TauCeti.IsContactDistribution.annihilatorOpensDiffeomorph_mem_annihilatorPunctured_iff`).

So the symplectization of the restriction of a contact structure to an open subset is the
restriction of its symplectization, as an exact symplectic manifold. The proof is the corresponding
statement for cotangent bundles: the inclusion $`T\cdot U \to T\cdot M` pulls the Liouville form of
$`T\cdot M` back to that of $`T\cdot U`
({name}`TauCeti.CotangentBundle.mpullback_openInclusion_liouvilleForm`), and the identification of
annihilator lines is that inclusion read in the cotangent bundles
({name}`TauCeti.IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph`).

The same identifications lift *local contactomorphisms* to the symplectizations. Let $`\Psi` be a
diffeomorphism from an open subset $`U` of $`M` onto an open subset $`U'` of $`N` whose differential
carries $`\xi` onto a contact structure $`\xi'` on $`N`, such as a contact Darboux chart or a germ
of a Gray isotopy. It need not extend to $`M`, and no contact form or coorientation is chosen. Its
lift {name}`Diffeomorph.annihilatorOpensLift` is a diffeomorphism from the part of $`\xi^0` over
$`U` onto the part of $`\xi'^0` over $`U'`. It preserves the tautological one-forms and restricts to
an exact symplectomorphism between the symplectizations $`\xi^0 \setminus 0` and
$`\xi'^0 \setminus 0` over $`U` and $`U'`:

* it pulls $`\theta'` back to $`\theta`
  ({forward}`Diffeomorph.mpullback_annihilatorOpensLift_annihilatorLiouvilleForm`), hence
  $`d\theta'` back to $`d\theta`
  ({forward}`Diffeomorph.mpullback_annihilatorOpensLift_mextDerivₗ_annihilatorLiouvilleForm`);
* it maps the symplectization onto the symplectization
  ({forward}`Diffeomorph.annihilatorOpensLift_mem_annihilatorPunctured_iff`), since it sends exactly
  the zero covectors to zero ({name}`Diffeomorph.annihilatorOpensLift_snd_eq_zero_iff`);
* it is the only smooth map covering $`\Psi` that pulls $`\theta'` back to $`\theta`
  ({forward}`Diffeomorph.eq_annihilatorOpensLift_of_mpullback_annihilatorLiouvilleForm`).

These follow from the corresponding statements for the lift of $`\Psi` as a contactomorphism of the
restrictions $`\xi|_U` and $`\xi'|_U'`
({name}`Diffeomorph.mpullback_annihilatorLift_annihilatorLiouvilleForm` and
{name}`Diffeomorph.eq_annihilatorLift_of_mpullback_annihilatorLiouvilleForm`), transported by the
identifications above.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1 and Appendix B (symplectization of a contact structure).
-/

public section

noncomputable section

open Bundle Function Manifold Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

open CotangentBundle

namespace IsContactDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] {ξ : Π x : M, Submodule ℝ (TangentSpace I x)}
  (hξ : IsContactDistribution I ∞ ξ) (U : Opens M)

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance instIsManifoldSymplectizationOpens : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- *The symplectization of a restriction is the restriction of the symplectization.* The
identification of the annihilator line of the restriction $`\xi|_U` of {lean}`ξ` to an open subset
{lean}`U` with the part of $`\xi^0` over {lean}`U` pulls the tautological one-form $`\theta` of
$`\xi^0` back to that of $`(\xi|_U)^0`. -/
theorem mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm [Nonempty U] :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘
          hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U)
        (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
          hξ.finrank_sub_one_add_one U).contMDiff)
        hξ.annihilatorLiouvilleForm =
      (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  -- Read in the cotangent bundles, the identification is the inclusion `T*U → T*M`, which pulls
  -- the Liouville form of `T*M` back to that of `T*U`.
  rw [annihilatorLiouvilleForm_def, annihilatorLiouvilleForm_def,
    SmoothForm.mpullback_mpullback_of_comp_eq
      (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
        hξ.finrank_sub_one_add_one U).contMDiff) _
      ((hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).contMDiff_annihilatorInclusion
        hξ.finrank_sub_one_add_one)
      (contMDiff_openInclusion U)
      (funext IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph),
    mpullback_openInclusion_liouvilleForm]

/-- *The symplectic form of the symplectization of a restriction is the restriction.* The
identification of the annihilator line of the restriction $`\xi|_U` of {lean}`ξ` to an open subset
{lean}`U` with the part of $`\xi^0` over {lean}`U` pulls the exterior derivative $`d\theta` of the
tautological one-form of $`\xi^0`, the symplectic form of the symplectization of {lean}`ξ`, back to
$`d\theta_U`. -/
theorem mpullback_annihilatorOpensDiffeomorph_mextDerivₗ_annihilatorLiouvilleForm [Nonempty U] :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘
          hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U)
        (contMDiff_subtypeVal.comp (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
          hξ.finrank_sub_one_add_one U).contMDiff)
        (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm) =
      mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1
        (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  rw [← SmoothForm.mextDerivₗ_mpullback,
    hξ.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm U]

/-- *The symplectization of a restriction is the part of the symplectization over the open subset.*
A covector annihilating the restriction $`\xi|_U` of {lean}`ξ` to an open subset {lean}`U` is
nonzero exactly when the corresponding covector of $`\xi^0` is. -/
theorem annihilatorOpensDiffeomorph_mem_annihilatorPunctured_iff [Nonempty U]
    {z : TotalSpace (Fin 1 → ℝ) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (ξ y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U z :
        TotalSpace (Fin 1 → ℝ) fun x : M ↦ annihilatorSpace I ξ x) ∈ hξ.annihilatorPunctured ↔
      z ∈ (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorPunctured := by
  simp

end IsContactDistribution

end TauCeti

/-! ### Lifting contactomorphisms between open subsets -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] {ξ : Π x : M, Submodule ℝ (TangentSpace I x)}
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [Nonempty N] {ξ' : Π y : N, Submodule ℝ (TangentSpace J y)}
  {U : Opens M} {U' : Opens N} [Nonempty U] (Ψ : U ≃ₘ⟮I, J⟯ U')
  (hΨ : ∀ (x : U) (v : TangentSpace I (x : M)), v ∈ ξ x ↔ mfderiv I J Ψ x v ∈ ξ' (Ψ x))
  (hξ : IsContactDistribution I ∞ ξ) (hξ' : IsContactDistribution J ∞ ξ')

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance instIsManifoldSymplectizationOpensLiftSource :
    IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- $`C^{\infty + 1}` charts on the target, as for the source. -/
local instance instIsManifoldSymplectizationOpensLiftTarget :
    IsManifold J ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- *Transporting the tautological one-forms to the restrictions.* Read through the identifications
$`A` of $`(\xi|_U)^0` and $`C` of $`(\xi'|_U')^0` with the parts of $`\xi^0` and $`\xi'^0` over
{lean}`U` and {lean}`U'`, a smooth map {lean}`G'` from $`(\xi|_U)^0` to $`(\xi'|_U')^0` pulls the
tautological one-form of $`(\xi'|_U')^0` back to that of $`(\xi|_U)^0` exactly when
$`C \circ G' \circ A^{-1}` pulls $`\theta'` back to the restriction of $`\theta`. -/
private theorem mpullback_annihilatorOpensDiffeomorph_comp_annihilatorLiouvilleForm_iff
    [Nonempty U'] {G' : (TotalSpace (Fin 1 → ℝ) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (ξ y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) →
      TotalSpace (Fin 1 → ℝ) fun x : U' ↦ annihilatorSpace J
        (fun y : U' ↦ (ξ' y).comap (mfderiv J J (Subtype.val : U' → N) y).toLinearMap) x} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
      hξ.finrank_sub_one_add_one
    haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
    letI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorFiberBundle
      hξ'.finrank_sub_one_add_one
    haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorVectorBundle
      hξ'.finrank_sub_one_add_one
    haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal
      U').annihilatorContMDiffVectorBundle hξ'.finrank_sub_one_add_one
    ∀ hG' : ContMDiff (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ G',
      SmoothForm.mpullback
          (Subtype.val ∘ hξ'.isContMDiffDistribution.annihilatorOpensDiffeomorph
            hξ'.finrank_sub_one_add_one U' ∘ G' ∘
              (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one
                U).symm)
          ((contMDiff_subtypeVal.comp (hξ'.isContMDiffDistribution.annihilatorOpensDiffeomorph
            hξ'.finrank_sub_one_add_one U').contMDiff).comp (hG'.comp
              (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one
                U).symm.contMDiff))
          hξ'.annihilatorLiouvilleForm =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal hξ.annihilatorLiouvilleForm ↔
      SmoothForm.mpullback G' hG'
          (hξ'.comap_mfderiv_subtypeVal (by simp) U').annihilatorLiouvilleForm =
        (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorFiberBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorVectorBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U').annihilatorContMDiffVectorBundle hξ'.finrank_sub_one_add_one
  fun hG' ↦ by
  set A := hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one U
  -- Both sides of the second equation are recovered by pulling back along `A⁻¹`, which is
  -- injective on forms.
  have hθ : SmoothForm.mpullback Subtype.val contMDiff_subtypeVal hξ.annihilatorLiouvilleForm =
      SmoothForm.mpullback A.symm A.symm.contMDiff
        (hξ.comap_mfderiv_subtypeVal (by simp) U).annihilatorLiouvilleForm := by
    rw [← hξ.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm U,
      SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _
      (funext fun z ↦ (congrArg Subtype.val (A.apply_symm_apply z)).symm) _
  refine Iff.trans ?_ (SmoothForm.mpullback_injective_of_rightInverse A.symm.contMDiff
    A.contMDiff A.symm_apply_apply).eq_iff
  rw [hθ, ← hξ'.mpullback_annihilatorOpensDiffeomorph_annihilatorLiouvilleForm U',
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  -- The two sides now differ only in how the composite `Subtype.val ∘ C ∘ G' ∘ A⁻¹` is bracketed.
  simp only [Function.comp_assoc]

/-- *The lift of a local contactomorphism preserves the tautological one-form.* Let {lean}`Ψ` be a
diffeomorphism from an open subset {lean}`U` of {lean}`M` onto an open subset {lean}`U'` of
{lean}`N` whose differential carries the contact structure {lean}`ξ` onto {lean}`ξ'`. Its lift from
the part of $`\xi^0` over {lean}`U` to the part of $`\xi'^0` over {lean}`U'` pulls the tautological
one-form $`\theta'` of $`\xi'^0` back to the tautological one-form $`\theta` of $`\xi^0`, restricted
to the part over {lean}`U`. -/
theorem mpullback_annihilatorOpensLift_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘ Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution
          hξ'.isContMDiffDistribution hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one)
        (contMDiff_subtypeVal.comp (Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution
          hξ'.isContMDiffDistribution hξ.finrank_sub_one_add_one
          hξ'.finrank_sub_one_add_one).contMDiff)
        hξ'.annihilatorLiouvilleForm =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal hξ.annihilatorLiouvilleForm :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorFiberBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorVectorBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U').annihilatorContMDiffVectorBundle hξ'.finrank_sub_one_add_one
  haveI : Nonempty U' := Nonempty.map Ψ ‹_›
  by
  -- Read in the restrictions `ξ|_U` and `ξ'|_U'`, the lift is the lift of `Ψ` as a
  -- contactomorphism, which preserves their tautological one-forms.
  have hB := Ψ.mpullback_annihilatorLift_annihilatorLiouvilleForm
    (mem_comap_mfderiv_subtypeVal_iff hΨ) (hξ.comap_mfderiv_subtypeVal (by simp) U)
    (hξ'.comap_mfderiv_subtypeVal (by simp) U')
  exact (SmoothForm.mpullback_congr _ _ (by rw [coe_annihilatorOpensLift]) _).trans
    ((mpullback_annihilatorOpensDiffeomorph_comp_annihilatorLiouvilleForm_iff hξ hξ' _).2 hB)

/-- *The lift of a local contactomorphism is symplectic.* The lift of {lean}`Ψ` from the part of
$`\xi^0` over {lean}`U` to the part of $`\xi'^0` over {lean}`U'` pulls the symplectic form
$`d\theta'` of the symplectization of {lean}`ξ'` back to $`d\theta`, restricted to the part over
{lean}`U`. -/
theorem mpullback_annihilatorOpensLift_mextDerivₗ_annihilatorLiouvilleForm :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    SmoothForm.mpullback
        (Subtype.val ∘ Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution
          hξ'.isContMDiffDistribution hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one)
        (contMDiff_subtypeVal.comp (Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution
          hξ'.isContMDiffDistribution hξ.finrank_sub_one_add_one
          hξ'.finrank_sub_one_add_one).contMDiff)
        (mextDerivₗ (J.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ'.annihilatorLiouvilleForm) =
      SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
        (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  by
  rw [← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    Ψ.mpullback_annihilatorOpensLift_annihilatorLiouvilleForm hΨ hξ hξ']

omit [Nonempty U] in
/-- *The lift of a local contactomorphism maps the symplectization onto the symplectization.* A
covector of $`\xi^0` over {lean}`U` is nonzero exactly when its lift is. -/
theorem annihilatorOpensLift_mem_annihilatorPunctured_iff :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    ∀ z : annihilatorOpens ξ (Fin 1 → ℝ) U,
      (Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution hξ'.isContMDiffDistribution
          hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one z :
          TotalSpace (Fin 1 → ℝ) fun y ↦ annihilatorSpace J ξ' y) ∈ hξ'.annihilatorPunctured ↔
        (z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x) ∈ hξ.annihilatorPunctured :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  fun z ↦ by
  simp only [IsContactDistribution.mem_annihilatorPunctured, ne_eq,
    annihilatorOpensLift_snd_eq_zero_iff]

/-- *The lift of a local contactomorphism is the unique lift preserving the tautological one-form.*
A smooth map {lean}`G` from the part of $`\xi^0` over {lean}`U` to $`\xi'^0`, covering {lean}`Ψ` and
pulling the tautological one-form $`\theta'` of $`\xi'^0` back to the restriction of $`\theta`, is
the lift of {lean}`Ψ`. -/
theorem eq_annihilatorOpensLift_of_mpullback_annihilatorLiouvilleForm
    {G : annihilatorOpens ξ (Fin 1 → ℝ) U → TotalSpace (Fin 1 → ℝ) fun y ↦ annihilatorSpace J ξ' y}
    (hproj : ∀ z, (G z).proj = Ψ ⟨z.val.proj, mem_annihilatorOpens.1 z.property⟩) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
    haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ'.finrank_sub_one_add_one
    ∀ hG : ContMDiff (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ G,
      SmoothForm.mpullback G hG hξ'.annihilatorLiouvilleForm =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal hξ.annihilatorLiouvilleForm →
        G = Subtype.val ∘ Ψ.annihilatorOpensLift hΨ hξ.isContMDiffDistribution
          hξ'.isContMDiffDistribution hξ.finrank_sub_one_add_one hξ'.finrank_sub_one_add_one :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := hξ'.isContMDiffDistribution.annihilatorFiberBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorVectorBundle hξ'.finrank_sub_one_add_one
  haveI := hξ'.isContMDiffDistribution.annihilatorContMDiffVectorBundle
    hξ'.finrank_sub_one_add_one
  letI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorFiberBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal U).annihilatorVectorBundle
    hξ.finrank_sub_one_add_one
  haveI := (hξ.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U).annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  letI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorFiberBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal U').annihilatorVectorBundle
    hξ'.finrank_sub_one_add_one
  haveI := (hξ'.isContMDiffDistribution.comap_mfderiv_subtypeVal
    U').annihilatorContMDiffVectorBundle hξ'.finrank_sub_one_add_one
  haveI : Nonempty U' := Nonempty.map Ψ ‹_›
  fun hG hθ ↦ by
  -- Read `G` as a map `G'` between the annihilator lines of the restrictions `ξ|_U` and `ξ'|_U'`,
  -- through the identifications `A` of `(ξ|_U)⁰` and `C` of `(ξ'|_U')⁰` with the parts of `ξ⁰`
  -- and `ξ'⁰` over `U` and `U'`.
  have hmem (w) : G (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph
      hξ.finrank_sub_one_add_one U w) ∈ annihilatorOpens ξ' (Fin 1 → ℝ) U' :=
    mem_annihilatorOpens.2 ((hproj _).symm ▸ (Ψ _).property)
  have hG' : ContMDiff (I.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
      fun w ↦ (⟨_, hmem w⟩ : annihilatorOpens ξ' (Fin 1 → ℝ) U') :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 (hG.comp
      (hξ.isContMDiffDistribution.annihilatorOpensDiffeomorph hξ.finrank_sub_one_add_one
        U).contMDiff)
  have hG'smooth := (hξ'.isContMDiffDistribution.annihilatorOpensDiffeomorph
    hξ'.finrank_sub_one_add_one U').symm.contMDiff.comp hG'
  -- `G'` covers `Ψ` and preserves the tautological one-forms, so it is the lift of `Ψ`.
  have hG'proj (w) : ((hξ'.isContMDiffDistribution.annihilatorOpensDiffeomorph
      hξ'.finrank_sub_one_add_one U').symm ⟨_, hmem w⟩).proj = Ψ w.proj := Subtype.ext <| by
    rw [IsContMDiffDistribution.proj_annihilatorOpensDiffeomorph_symm]
    exact (hproj _).trans (congrArg (fun x ↦ (Ψ x : N))
      (Subtype.ext (IsContMDiffDistribution.proj_annihilatorOpensDiffeomorph w)))
  have hG'θ := (mpullback_annihilatorOpensDiffeomorph_comp_annihilatorLiouvilleForm_iff hξ hξ'
    hG'smooth).1 ((SmoothForm.mpullback_congr _ hG
      (funext fun z ↦ by simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]) _).trans hθ)
  have hB := Ψ.eq_annihilatorLift_of_mpullback_annihilatorLiouvilleForm
    (mem_comap_mfderiv_subtypeVal_iff hΨ) (hξ.comap_mfderiv_subtypeVal (by simp) U)
    (hξ'.comap_mfderiv_subtypeVal (by simp) U') hG'proj hG'smooth hG'θ
  -- Hence `G = C ∘ G' ∘ A⁻¹` is the lift of `Ψ`.
  rw [coe_annihilatorOpensLift, ← hB]
  funext z
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Diffeomorph.apply_symm_apply]
  exact congrArg G (Diffeomorph.apply_symm_apply _ z).symm

end Diffeomorph
