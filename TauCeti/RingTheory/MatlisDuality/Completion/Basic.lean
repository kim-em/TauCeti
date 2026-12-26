/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatlisDuality.Complete
public import TauCeti.RingTheory.MatlisDuality.Completion.Envelope
import TauCeti.Algebra.Module.Dual.Bidual
import TauCeti.RingTheory.AdicCompletion.Small
import TauCeti.RingTheory.Artinian.LocalRing
import scripts.DocRoles

set_option doc.verso true

/-!
# General Matlis duality over the completion

Let $`R` be a commutative Noetherian local ring with maximal ideal $`\mathfrak{m}`, residue field
$`\kappa`, and $`\mathfrak{m}`-adic completion $`\hat{R}`, and let $`\iota`, an $`R`-linear map from
$`\kappa` to $`E`, be an injective envelope of $`\kappa` with {forward_lean}`(E : Type v)` and
{forward_lean}`[Small.{v} R]`. This file establishes the general Matlis duality between Artinian
$`R`-modules and finitely generated $`\hat{R}`-modules without assuming that $`R` is complete or
that $`\kappa` is finite.

Over an arbitrary Noetherian local ring $`R`, the canonical $`\hat{R}`-module structure on $`E`
makes $`E` an injective envelope of the residue field of $`\hat{R}`
({name}`TauCeti.IsInjectiveEnvelope.adicCompletion`, in
{module}`TauCeti.RingTheory.MatlisDuality.Completion.Envelope`, under
{forward_lean}`[Small.{v} R]`). Applying complete Matlis duality over $`\hat{R}` and the
identification of $`R`-linear and $`\hat{R}`-linear maps on $`\mathfrak{m}`-power-torsion modules
then yields the anti-equivalence between Artinian $`R`-modules and finite $`\hat{R}`-modules, and
identifies the double Matlis dual $`\operatorname{Hom}_R(\operatorname{Hom}_R(N, E), E)` of any
finite $`R`-module $`N` with its $`\mathfrak{m}`-adic completion
$`\operatorname{AdicCompletion}(\mathfrak{m}, N)`
({forward}`TauCeti.IsInjectiveEnvelope.adicCompletionEquivBidualOfFinite`).

The bundled categorical functors
{name (scope := "TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Completion")}`TauCeti.IsInjectiveEnvelope.matlisDualAdicCompletion`
and
{name (scope := "TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Completion")}`TauCeti.IsInjectiveEnvelope.matlisDualOfAdicCompletion`
live in {module -checked}`TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Completion` and do not
require {forward_lean}`[Small.{v} R]`, whereas their exactness
({name}`CategoryTheory.Limits.PreservesFiniteColimits`,
{name (scope := "Mathlib.Algebra.Homology.ShortComplex.PreservesHomology")}`CategoryTheory.Functor.PreservesHomology`)
and the restricted anti-equivalence
{name (scope := "TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Completion")}`TauCeti.IsInjectiveEnvelope.adicCompletionMatlisDuality`
require {forward_lean}`[Small.{v} R]`.

## Main results

Assuming {forward_lean}`[Small.{v} R]` for {forward_lean}`(E : Type v)`:

* {forward}`TauCeti.IsInjectiveEnvelope.isArtinian_adicCompletion_linearMap_of_finite`,
  {forward}`TauCeti.IsInjectiveEnvelope.isArtinian_adicCompletion_linearMap_iff_finite`,
  {forward}`TauCeti.IsInjectiveEnvelope.evalEquivAdicCompletionOfIsArtinian`, and
  {forward}`TauCeti.IsInjectiveEnvelope.evalEquivOfFiniteAdicCompletion`: Matlis duality between
  Artinian $`R`-modules and finite $`\hat{R}`-modules over any Noetherian local ring.
* {forward}`TauCeti.IsInjectiveEnvelope.adicCompletionEquivBidualOfFinite`: for any finite
  $`R`-module $`N`,
  $`\operatorname{AdicCompletion}(\mathfrak{m}, N) \simeq_{\hat{R}} \operatorname{Hom}_R(\operatorname{Hom}_R(N, E), E)`,
  intertwining {name}`AdicCompletion.of` with evaluation and {name}`AdicCompletion.map` with double
  precomposition.

## References

* The Stacks Project, Proposition 47.7.8 and Remark 47.7.9, Tags 08Z9 and 0EGL.
* W. Bruns, J. Herzog, _Cohen–Macaulay rings_, Theorem 3.2.13.
-/

public section

noncomputable section

open IsLocalRing LinearMap

namespace TauCeti

universe u v w z

namespace IsInjectiveEnvelope

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E]
  {ι : ResidueField R →ₗ[R] E} (hι : IsInjectiveEnvelope ι)

include hι

section CompletionDuality

variable [Small.{v} R]

/-! ### General Matlis duality between Artinian $`R`-modules and finite $`\hat{R}`-modules -/

/-- The Matlis dual $`\operatorname{Hom}_{\hat{R}}(N, E)` of any finitely generated
$`\hat{R}`-module is an Artinian {lean}`R`-module. -/
theorem isArtinian_adicCompletion_linearMap_of_finite (N : Type w) [AddCommGroup N]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) N]
    [Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    IsArtinian R (N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  have := hι.isArtinian
  exact TauCeti.isArtinian_linearMap_of_finite (R := R)
    (S := _root_.AdicCompletion (maximalIdeal R) R) N

/-- Over any Noetherian local ring {lean}`R`, the Matlis dual $`\operatorname{Hom}_{\hat{R}}(N, E)`
of an $`\hat{R}`-module {lean}`N` is Artinian over {lean}`R` iff {lean}`N` is finitely generated
over $`\hat{R}`. -/
theorem isArtinian_adicCompletion_linearMap_iff_finite (N : Type w) [AddCommGroup N]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    IsArtinian R (N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) ↔
      Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  refine ⟨fun _ ↦ ?_, fun _ ↦ hι.isArtinian_adicCompletion_linearMap_of_finite N⟩
  have : IsArtinian (_root_.AdicCompletion (maximalIdeal R) R)
      (N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :=
    isArtinian_of_tower R inferInstance
  exact (hι.adicCompletion.finite_iff_isArtinian_linearMap N).mpr this

/-- *General Matlis biduality for Artinian {lean}`R`-modules*: over any Noetherian local ring
{lean}`R` (assuming {lean}`[Small.{v} R]` for {lean}`E : Type v`), evaluation identifies an Artinian
{lean}`R`-module {lean}`M` with $`\operatorname{Hom}_{\hat{R}}(\operatorname{Hom}_R(M, E), E)`. -/
def evalEquivAdicCompletionOfIsArtinian (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) := by
  letI := AdicCompletion.torsionModule hι.mem_primaryComponent
  have hfg : (maximalIdeal R).FG := (maximalIdeal R).fg_of_isNoetherianRing
  letI := AdicCompletion.torsionModule
    (mem_primaryComponent_maximalIdeal_of_isArtinian (R := R) (M := M))
  haveI : IsArtinian (_root_.AdicCompletion (maximalIdeal R) R) M :=
    (AdicCompletion.isArtinian_iff_of_primaryComponent hfg
      (mem_primaryComponent_maximalIdeal_of_isArtinian (R := R) (M := M))).mpr inferInstance
  let eHom : (M →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) ≃ₗ[_root_.AdicCompletion
      (maximalIdeal R) R] (M →ₗ[R] E) :=
    AdicCompletion.restrictScalarsEquivOfPrimaryComponent hfg
      (mem_primaryComponent_maximalIdeal_of_isArtinian (R := R) (M := M))
  exact ((hι.adicCompletion.evalEquivOfIsArtinian M).trans
    (eHom.arrowCongr (LinearEquiv.refl _ E))).restrictScalars R

@[simp]
theorem evalEquivAdicCompletionOfIsArtinian_apply_apply (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] (m : M) (f : M →ₗ[R] E) :
    hι.evalEquivAdicCompletionOfIsArtinian M m f = f m := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  let := AdicCompletion.torsionModule
    (mem_primaryComponent_maximalIdeal_of_isArtinian (R := R) (M := M))
  simp [evalEquivAdicCompletionOfIsArtinian]

@[simp]
theorem evalEquivAdicCompletionOfIsArtinian_symm_apply_apply (M : Type w) [AddCommGroup M]
    [Module R M] [IsArtinian R M]
    (φ : letI := AdicCompletion.torsionModule hι.mem_primaryComponent
      (M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) (f : M →ₗ[R] E) :
    f ((hι.evalEquivAdicCompletionOfIsArtinian M).symm φ) = φ f := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  simpa only [evalEquivAdicCompletionOfIsArtinian_apply_apply] using
    congrArg (fun ψ : (M →ₗ[R] E) →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E ↦ ψ f)
      ((hι.evalEquivAdicCompletionOfIsArtinian M).apply_symm_apply φ)

/-- *General Matlis biduality for finite $`\hat{R}`-modules*: over any Noetherian local ring
{lean}`R` (assuming {lean}`[Small.{v} R]` for {lean}`E : Type v`), evaluation identifies a finitely
generated $`\hat{R}`-module {lean}`N` with
$`\operatorname{Hom}_R(\operatorname{Hom}_{\hat{R}}(N, E), E)`. -/
def evalEquivOfFiniteAdicCompletion (N : Type w) [AddCommGroup N]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) N]
    [Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    N ≃ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      ((N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) →ₗ[R] E) := by
  letI := AdicCompletion.torsionModule hι.mem_primaryComponent
  exact (hι.adicCompletion.evalEquivOfFinite N).trans
    (AdicCompletion.restrictScalarsEquivOfPrimaryComponent
      (maximalIdeal R).fg_of_isNoetherianRing
      ((maximalIdeal R).mem_primaryComponent_linearMap_of_finite hι.mem_primaryComponent))

@[simp]
theorem evalEquivOfFiniteAdicCompletion_apply_apply (N : Type w) [AddCommGroup N]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) N]
    [Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N] (x : N)
    (f : letI := AdicCompletion.torsionModule hι.mem_primaryComponent
      N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :
    hι.evalEquivOfFiniteAdicCompletion N x f = f x := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  simp [evalEquivOfFiniteAdicCompletion]

@[simp]
theorem evalEquivOfFiniteAdicCompletion_symm_apply_apply (N : Type w) [AddCommGroup N]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) N]
    [Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N]
    (φ : letI := AdicCompletion.torsionModule hι.mem_primaryComponent
      (N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) →ₗ[R] E)
    (f : letI := AdicCompletion.torsionModule hι.mem_primaryComponent
      N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) :
    f ((hι.evalEquivOfFiniteAdicCompletion N).symm φ) = φ f := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  simpa only [evalEquivOfFiniteAdicCompletion_apply_apply] using
    congrArg (fun ψ : (N →ₗ[_root_.AdicCompletion (maximalIdeal R) R] E) →ₗ[R] E ↦ ψ f)
      ((hι.evalEquivOfFiniteAdicCompletion N).apply_symm_apply φ)

/-- Over any Noetherian local ring, $`\operatorname{Hom}_R(-, E)` is bijective on morphisms into an
Artinian {lean}`R`-module, valued in $`\hat{R}`-linear maps between Matlis duals. -/
theorem bijective_lcomp_adicCompletion_of_isArtinian (M : Type w) [AddCommGroup M] [Module R M]
    (N : Type z) [AddCommGroup N] [Module R N] [IsArtinian R N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    Function.Bijective (fun f : M →ₗ[R] N ↦
      f.lcomp (_root_.AdicCompletion (maximalIdeal R) R) E) := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  exact bijective_lcomp_of_evalEquiv (_root_.AdicCompletion (maximalIdeal R) R)
    (hι.evalEquivAdicCompletionOfIsArtinian N)
    (hι.evalEquivAdicCompletionOfIsArtinian_apply_apply N)

/-- Over any Noetherian local ring, $`\operatorname{Hom}_{\hat{R}}(-, E)` is bijective on morphisms
into a finite $`\hat{R}`-module, valued in {lean}`R`-linear maps between Matlis duals. -/
theorem bijective_lcomp_of_finite_adicCompletion (M : Type w) [AddCommGroup M]
    [Module (_root_.AdicCompletion (maximalIdeal R) R) M]
    (N : Type z) [AddCommGroup N] [Module (_root_.AdicCompletion (maximalIdeal R) R) N]
    [Module.Finite (_root_.AdicCompletion (maximalIdeal R) R) N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    Function.Bijective (fun f : M →ₗ[_root_.AdicCompletion (maximalIdeal R) R] N ↦
      f.lcomp R E) := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  exact bijective_lcomp_of_evalEquiv R
    (hι.evalEquivOfFiniteAdicCompletion N) (hι.evalEquivOfFiniteAdicCompletion_apply_apply N)

/-! ### Double Matlis dual of a finite module as its completion -/

/-- *The double Matlis dual of a finite module is its $`\mathfrak{m}`-adic completion.* For any
finitely generated module {lean}`N` over a Noetherian local ring {lean}`R` (assuming
{lean}`[Small.{v} R]` for {lean}`E : Type v`), there is a canonical $`\hat{R}`-linear isomorphism
$`\operatorname{AdicCompletion}(\mathfrak{m}, N) \simeq_{\hat{R}} \operatorname{Hom}_R(\operatorname{Hom}_R(N, E), E)`
intertwining {name}`AdicCompletion.of` with evaluation
({forward}`adicCompletionEquivBidualOfFinite_of`). -/
def adicCompletionEquivBidualOfFinite (N : Type w) [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    letI := AdicCompletion.torsionModule hι.mem_primaryComponent
    _root_.AdicCompletion (maximalIdeal R) N ≃ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      ((N →ₗ[R] E) →ₗ[R] E) := by
  letI := AdicCompletion.torsionModule hι.mem_primaryComponent
  let eLift := (AdicCompletion.torsionLiftEquiv (I := maximalIdeal R) (N := N)
    hι.mem_primaryComponent).restrictScalars R
  exact (hι.evalEquivOfFiniteAdicCompletion (_root_.AdicCompletion (maximalIdeal R) N)).trans
    (eLift.symm.congrLeft E (_root_.AdicCompletion (maximalIdeal R) R))

/-- Evaluation of {name}`adicCompletionEquivBidualOfFinite` applies the canonical lift of {lean}`f`
to the completed element. -/
@[simp]
theorem adicCompletionEquivBidualOfFinite_apply_apply (N : Type w) [AddCommGroup N] [Module R N]
    [Module.Finite R N] (y : _root_.AdicCompletion (maximalIdeal R) N) (f : N →ₗ[R] E) :
    hι.adicCompletionEquivBidualOfFinite N y f =
      AdicCompletion.torsionLiftEquiv hι.mem_primaryComponent f y := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  simp [adicCompletionEquivBidualOfFinite]

/-- On the image of {lean}`N` in $`\operatorname{AdicCompletion}(\mathfrak{m}, N)`,
{name}`adicCompletionEquivBidualOfFinite` agrees with the Matlis evaluation map
{name}`LinearMap.applyₗ`. -/
@[simp]
theorem adicCompletionEquivBidualOfFinite_of (N : Type w) [AddCommGroup N] [Module R N]
    [Module.Finite R N] (x : N) :
    hι.adicCompletionEquivBidualOfFinite N (_root_.AdicCompletion.of (maximalIdeal R) N x) =
      applyₗ x := by
  ext f
  simp

/-- The inverse of {name}`adicCompletionEquivBidualOfFinite` sends the evaluation functional
{lean}`(applyₗ x : (N →ₗ[R] E) →ₗ[R] E)` to $`\operatorname{of}(\mathfrak{m}, N, x)`. -/
@[simp]
theorem adicCompletionEquivBidualOfFinite_symm_applyₗ (N : Type w) [AddCommGroup N] [Module R N]
    [Module.Finite R N] (x : N) :
    (hι.adicCompletionEquivBidualOfFinite N).symm (applyₗ x) =
      _root_.AdicCompletion.of (maximalIdeal R) N x := by
  rw [LinearEquiv.symm_apply_eq, hι.adicCompletionEquivBidualOfFinite_of]

@[simp]
theorem adicCompletionEquivBidualOfFinite_symm_apply_apply (N : Type w) [AddCommGroup N]
    [Module R N] [Module.Finite R N] (φ : (N →ₗ[R] E) →ₗ[R] E) (f : N →ₗ[R] E) :
    AdicCompletion.torsionLiftEquiv hι.mem_primaryComponent f
        ((hι.adicCompletionEquivBidualOfFinite N).symm φ) =
      φ f := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  simpa only [adicCompletionEquivBidualOfFinite_apply_apply] using
    congrArg (fun ψ : (N →ₗ[R] E) →ₗ[R] E ↦ ψ f)
      ((hι.adicCompletionEquivBidualOfFinite N).apply_symm_apply φ)

/-- {name}`adicCompletionEquivBidualOfFinite` intertwines {name}`AdicCompletion.map` with double
precomposition. -/
@[simp]
theorem adicCompletionEquivBidualOfFinite_map {M : Type w} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {N : Type z} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (y : _root_.AdicCompletion (maximalIdeal R) M) :
    hι.adicCompletionEquivBidualOfFinite N (_root_.AdicCompletion.map (maximalIdeal R) f y) =
      (f.lcomp R E).lcomp R E (hι.adicCompletionEquivBidualOfFinite M y) := by
  let := AdicCompletion.torsionModule hι.mem_primaryComponent
  ext g
  simp only [adicCompletionEquivBidualOfFinite_apply_apply, LinearMap.lcomp_apply]
  let lhs : _root_.AdicCompletion (maximalIdeal R) M →ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      E :=
    (AdicCompletion.torsionLiftEquiv hι.mem_primaryComponent g).comp
      (_root_.AdicCompletion.map (maximalIdeal R) f)
  let rhs : _root_.AdicCompletion (maximalIdeal R) M →ₗ[_root_.AdicCompletion (maximalIdeal R) R]
      E :=
    AdicCompletion.torsionLiftEquiv hι.mem_primaryComponent (g.comp f)
  exact LinearMap.congr_fun
    (AdicCompletion.linearMap_ext_of_finite (maximalIdeal R) (g₁ := lhs) (g₂ := rhs) fun x ↦ by
      simp [lhs, rhs, _root_.AdicCompletion.map_of]) y

end CompletionDuality

end IsInjectiveEnvelope

end TauCeti
