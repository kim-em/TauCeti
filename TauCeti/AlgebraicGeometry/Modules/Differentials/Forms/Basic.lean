/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sheaves of relative differential forms

For a scheme $`X` with a structure morphism $`f : X \longrightarrow \operatorname{Spec} R`, the
sheaf $`\Omega^p_{X/R}` of relative differential $`p`-forms is the $`p`-th exterior power, as a
sheaf of $`\mathcal{O}_X`-modules, of the sheaf of relative differentials $`\Omega_{X/R}`. The
exterior power is taken of the sheaf, not of its global sections: on a smooth scheme it is the sheaf
whose local frames are the wedge products of a local frame of $`\Omega_{X/R}`.

The structure morphism is an explicit argument, so that a base change
$`X_K \longrightarrow \operatorname{Spec} K` or any other morphism to $`\operatorname{Spec} R` can
be used directly; the statements below that compare with $`\Omega_{X/R}` use the structure morphism
$`X \searrow \operatorname{Spec} R` of an {name}`AlgebraicGeometry.Scheme.Over` (of $`X` over
$`\operatorname{Spec} R`) instance.

In degree zero $`\Omega^p_{X/R}` is $`\mathcal{O}_X` and in degree one it is $`\Omega_{X/R}`. If
$`X` is smooth of relative dimension $`n` over $`\operatorname{Spec} R`, then $`\Omega^p_{X/R}` is
finite locally free of rank $`\binom{n}{p}`; in particular the top-degree forms $`\Omega^n_{X/R}`
are an invertible sheaf, identified with the determinant $`\det \Omega_{X/R}` (the canonical sheaf
of $`X` over $`R`), and $`\Omega^p_{X/R}` vanishes for $`p > n`. Differential forms commute with
arbitrary base change of the base ring: for a cartesian square
$`X' = X \times_{\operatorname{Spec} R} \operatorname{Spec} S`, the pullback of $`\Omega^p_{X/R}` is
$`\Omega^p_{X'/S}`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.differentialForms` applied to $`R`, $`f` and $`p`: the sheaf
  $`\Omega^p_{X/R}`;
* {forward (full := TauCeti.AlgebraicGeometry.differentialFormsZeroIso)}`differentialFormsZeroIso`
  and
  {forward (full := TauCeti.AlgebraicGeometry.differentialFormsOneIso)}`differentialFormsOneIso`:
  $`\Omega^0_{X/R} \cong \mathcal{O}_X` and $`\Omega^1_{X/R} \cong \Omega_{X/R}`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentialForms)}`FiniteLocallyFreeSheaf.differentialForms`
  applied to $`R`, $`X` and $`p`,
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentialForms_def)}`FiniteLocallyFreeSheaf.differentialForms_def`,
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentialForms_apply')}`FiniteLocallyFreeSheaf.rank_differentialForms_apply'`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentialForms_apply)}`FiniteLocallyFreeSheaf.rank_differentialForms_apply`:
  on a smooth scheme $`\Omega^p_{X/R}` is the finite locally free exterior power of $`\Omega_{X/R}`,
  of rank $`\binom{n}{p}` in relative dimension $`n`;
* {forward (full := TauCeti.AlgebraicGeometry.isZero_differentialForms)}`isZero_differentialForms`:
  $`\Omega^p_{X/R} = 0` for $`p` above the relative dimension;
* {forward (full := TauCeti.AlgebraicGeometry.isInvertible_differentialForms)}`isInvertible_differentialForms`
  and
  {forward (full := TauCeti.AlgebraicGeometry.differentialFormsIsoDet)}`differentialFormsIsoDet`:
  the top-degree forms are invertible and are the determinant of $`\Omega_{X/R}`;
* {forward}`AlgebraicGeometry.Scheme.canonicalBundle`: the top-degree forms as a line bundle;
* {forward (full := TauCeti.AlgebraicGeometry.differentialFormsBaseChangeIso)}`differentialFormsBaseChangeIso`:
  $`g^* \Omega^p_{X/R} \cong \Omega^p_{X'/S}` for a base change
  $`X' = X \times_{\operatorname{Spec} R} \operatorname{Spec} S` along any ring homomorphism
  $`R \to S`.

## References

* R. Hartshorne, _Algebraic Geometry_, Section II.8 (the sheaves $`\Omega^p = \bigwedge^p \Omega`
  and the canonical sheaf $`\omega = \bigwedge^n \Omega` of a nonsingular variety of dimension
  $`n`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}}

/-- The sheaf $`\Omega^p_{X/R}` of *relative differential {lean}`p`-forms* of a scheme {lean}`X`
along a structure morphism $`f : X \longrightarrow \operatorname{Spec} R`: the {lean}`p`-th exterior
power, as a sheaf of $`\mathcal{O}_X`-modules, of the sheaf of relative differentials
$`\Omega_{X/R}` defined by {lean}`f`. -/
def differentialForms (f : X ⟶ Spec (.of R)) (p : ℕ) : X.Modules :=
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R)

/-- The sheaf of differential $`0`-forms is the structure sheaf. -/
def differentialFormsZeroIso (f : X ⟶ Spec (.of R)) :
    differentialForms R f 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.exteriorPowerZeroIso X.sheaf).app _

variable (X) [X.Over (Spec (.of R))]

/-- For the structure morphism of a scheme over $`\operatorname{Spec} R`, $`\Omega^p_{X/R}` is the
{lean}`p`-th exterior power of $`\Omega_{X/R}`. -/
lemma differentialForms_def (p : ℕ) :
    differentialForms R (X ↘ Spec (.of R)) p =
      (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R) :=
  (rfl)

/-- The sheaf of differential $`1`-forms is the sheaf of relative differentials. -/
def differentialFormsOneIso :
    differentialForms R (X ↘ Spec (.of R)) 1 ≅ X.relativeDifferentials R :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app _

/-- The identification $`\Omega^1_{X/R} \cong \Omega_{X/R}` is the degree-one identification of the
exterior power with the module itself, read through {name}`differentialForms_def`. -/
lemma differentialFormsOneIso_hom :
    (differentialFormsOneIso R X).hom = eqToHom (differentialForms_def R X 1) ≫
      (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app (X.relativeDifferentials R) :=
  -- `differentialForms_def` holds by definition, so its `eqToHom` is the identity.
  (Category.id_comp _).symm

/-- The sheaf $`\Omega^p_{X/R}` of differential {lean}`p`-forms of a scheme smooth over
$`\operatorname{Spec} R`, as a finite locally free sheaf. -/
def FiniteLocallyFreeSheaf.differentialForms [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    FiniteLocallyFreeSheaf X :=
  (exteriorPower X p).obj (relativeDifferentials R X)

/-- The underlying sheaf of {lean}`FiniteLocallyFreeSheaf.differentialForms R X p` is
$`\Omega^p_{X/R}`. -/
@[simp]
lemma FiniteLocallyFreeSheaf.differentialForms_obj [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    (differentialForms R X p).obj =
      TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) p := by
  rw [differentialForms, exteriorPower_obj_obj, relativeDifferentials_obj, differentialForms_def]

/-- On a scheme smooth over $`\operatorname{Spec} R`,
{lean}`FiniteLocallyFreeSheaf.differentialForms R X p` is the {lean}`p`-th exterior power of the
finite locally free sheaf $`\Omega_{X/R}`. -/
lemma FiniteLocallyFreeSheaf.differentialForms_def [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    differentialForms R X p = (exteriorPower X p).obj (relativeDifferentials R X) :=
  (rfl)

variable {X}

/-- On a scheme smooth over $`\operatorname{Spec} R`, the rank of the sheaf of differential
{lean}`p`-forms at {lean}`x` is $`\binom{r}{p}`, where $`r` is the rank of $`\Omega_{X/R}` at
{lean}`x`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.rank_differentialForms_apply' [Smooth (X ↘ Spec (.of R))] (p : ℕ)
    (x : X) : (differentialForms R X p).rank x = ((relativeDifferentials R X).rank x).choose p := by
  rw [differentialForms_def, rank_exteriorPower_apply]

/-- On a scheme smooth of relative dimension {lean}`n` over $`\operatorname{Spec} R`, the sheaf of
differential {lean}`p`-forms has rank {lean}`n.choose p` at every point. -/
theorem FiniteLocallyFreeSheaf.rank_differentialForms_apply (n p : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] (x : X) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    (differentialForms R X p).rank x = n.choose p := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  rw [rank_differentialForms_apply', rank_relativeDifferentials_apply R n]

variable (X)

/-- On a scheme smooth of relative dimension {lean}`n` over $`\operatorname{Spec} R`, there are no
nonzero differential {lean}`p`-forms for $`p > n`. -/
theorem isZero_differentialForms {n p : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
    (hp : n < p) : IsZero (differentialForms R (X ↘ Spec (.of R)) p) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  exact (FiniteLocallyFreeSheaf.differentialForms R X p).isZero_obj_iff_forall_rank_eq_zero.2
    fun x ↦ by
      rw [FiniteLocallyFreeSheaf.rank_differentialForms_apply R n, Nat.choose_eq_zero_of_lt hp]

/-- On a scheme smooth of relative dimension {lean}`n` over $`\operatorname{Spec} R`, the sheaf
$`\Omega^n_{X/R}` of top-degree differential forms is invertible. -/
theorem isInvertible_differentialForms (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    SheafOfModules.isInvertible X (differentialForms R (X ↘ Spec (.of R)) n) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  exact (FiniteLocallyFreeSheaf.differentialForms R X n).isInvertible_iff_forall_rank_eq_one.2
    fun x ↦ by rw [FiniteLocallyFreeSheaf.rank_differentialForms_apply R n, Nat.choose_self]

/-- The canonical line bundle of a smooth scheme of relative dimension {lean}`n` over
$`\operatorname{Spec} R` is its sheaf of differential {lean}`n`-forms. -/
def _root_.AlgebraicGeometry.Scheme.canonicalBundle (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] : InvertibleSheaf X :=
  ⟨differentialForms R (X ↘ Spec (.of R)) n, isInvertible_differentialForms R X n⟩

/-- The underlying module of the canonical line bundle is the sheaf of top forms. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.canonicalBundle_obj (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    (X.canonicalBundle R n).obj = differentialForms R (X ↘ Spec (.of R)) n :=
  (rfl)

/-- On a scheme smooth of relative dimension {lean}`n` over $`\operatorname{Spec} R`, the sheaf
$`\Omega^n_{X/R}` of top-degree differential forms is the determinant $`\det \Omega_{X/R}` of the
sheaf of relative differentials: the determinant is the exterior power in the degree given by the
rank, which is {lean}`n` everywhere. -/
def differentialFormsIsoDet (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    differentialForms R (X ↘ Spec (.of R)) n ≅
      (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X)).obj :=
  haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  eqToIso (differentialForms_def R X n) ≪≫
    ((locallyConstantExteriorPowerIso _
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n)).app _).symm ≪≫
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.det_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj])

section BaseChange

variable {R} {S : Type u} [CommRing S] [Algebra R S] {X} {X' : Scheme.{u}}
  [X'.Over (Spec (.of S))] {g : X' ⟶ X}
  (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- *Differential forms commute with arbitrary base change of the affine base ring.* For a cartesian
square $`X' = X \times_{\operatorname{Spec} R} \operatorname{Spec} S` along any ring homomorphism
$`R \to S`, with no flatness or finiteness assumption, the pullback of $`\Omega^p_{X/R}` is
$`\Omega^p_{X'/S}`. -/
def differentialFormsBaseChangeIso (p : ℕ) :
    (Scheme.Modules.pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p) ≅
      differentialForms S (X' ↘ Spec (.of S)) p :=
  (Scheme.Modules.pullback g).mapIso (eqToIso (differentialForms_def R X p)) ≪≫
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison g p).app
      (X.relativeDifferentials R)) ≪≫
    (SheafOfModules.exteriorPower X'.sheaf p).mapIso (relativeDifferentialsBaseChangeIso H) ≪≫
    eqToIso (differentialForms_def S X' p).symm

/-- The forward map of {name}`differentialFormsBaseChangeIso` is the exterior-power pullback
comparison $`g^* (\bigwedge^p \Omega_{X/R}) \longrightarrow \bigwedge^p (g^* \Omega_{X/R})` followed
by $`\bigwedge^p` of the base change map $`g^* \Omega_{X/R} \longrightarrow \Omega_{X'/S}`. -/
lemma differentialFormsBaseChangeIso_hom (p : ℕ) :
    (differentialFormsBaseChangeIso H p).hom =
      (Scheme.Modules.pullback g).map (eqToHom (differentialForms_def R X p)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g p).app (X.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map
          (relativeDifferentialsPullbackHom H.toCommSq) ≫
        eqToHom (differentialForms_def S X' p).symm := by
  rw [← relativeDifferentialsBaseChangeIso_hom H]
  rfl

end BaseChange

end

end TauCeti.AlgebraicGeometry
