/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric fibres of spectra of finite étale algebras

Let $`R` be a commutative ring and $`\Omega` a separably closed field which is an $`R`-algebra, so
that $`x : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` is a geometric point of
$`\operatorname{Spec} R`. For a finite étale $`R`-algebra $`A`, the geometric fibre of
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} R` at $`x` is the finite set
$`\operatorname{Hom}_{R\text{-alg}}(A, \Omega)` of $`\Omega`-valued points of $`A`, naturally in
$`A`: a point of the fibre is a lift of $`x` to $`\operatorname{Spec} A`, and such lifts are spectra
of $`R`-algebra maps $`A \to \Omega`. In other words, the composite of the spectrum functor
{forward_lean}`TauCeti.FiniteEtaleScheme.spec R` with the geometric fibre functor at $`x` is
Mathlib's fibre functor {name}`CommAlgCat.FiniteEtale.fiber` on finite étale $`R`-algebras,
taken at $`\Omega` ({forward}`TauCeti.FiniteEtaleScheme.specCompFiberIso`).

This computes geometric fibres, and hence actions of étale fundamental groups, on finite étale
covers given by explicit algebras over an affine base, without passing through the
classification of finite étale schemes over $`\operatorname{Spec} \Omega`.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.algSpecCompCoyonedaIso`: lifts of $`x` to the spectrum of a
  finite étale $`R`-algebra $`A` are the $`R`-algebra maps
  $`\operatorname{Hom}_{R\text{-alg}}(A, \Omega)`, naturally in $`A`.
* {forward}`TauCeti.FiniteEtaleScheme.specCompFiberIso`: the geometric fibre at $`x` of
  $`\operatorname{Spec} A` is $`\operatorname{Hom}_{R\text{-alg}}(A, \Omega)`, naturally in the
  finite étale $`R`-algebra $`A`.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.algSpec_map_specCompFiberIso_hom_app`: the algebra map
  attached to a point of the fibre has the corresponding lift of $`x` as its spectrum.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §§4–7.
* H. W. Lenstra, _Galois theory for schemes_, Section 5.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable (R : CommRingCat.{u}) (Ω : Type u) [Field Ω] [Algebra R Ω]

/-- The lifts of the point $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` to
the spectrum of a finite étale {lean}`R`-algebra $`A` are the {lean}`R`-algebra maps
$`\operatorname{Hom}_{R\text{-alg}}(A, \Omega)`, naturally in $`A`. This is
{name}`TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom` on finite étale algebras. -/
noncomputable def algSpecCompCoyonedaIso :
    (CommAlgCat.finiteEtale R).ι.op ⋙ algSpec R ⋙
        coyoneda.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))) ≅
      CommAlgCat.FiniteEtale.fiber R Ω ⋙ FintypeCat.incl :=
  NatIso.ofComponents
    (fun A ↦ (AlgebraicGeometry.algSpecHomEquivAlgHom A.unop.obj (.of R Ω)).toIso)
    fun {A B} f ↦ by
      ext g
      suffices AlgebraicGeometry.algSpecHomEquivAlgHom B.unop.obj (.of R Ω)
          (g ≫ (algSpec _).map f.unop.hom.op) =
            (AlgebraicGeometry.algSpecHomEquivAlgHom A.unop.obj (.of R Ω) g).comp
              f.unop.hom.hom by
        simpa
      exact AlgebraicGeometry.algSpecHomEquivAlgHom_comp (A := A.unop.obj) (B := .of R Ω)
        f.unop.hom g

/-- The components of {name}`algSpecCompCoyonedaIso` are
{name (full := TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom)}`algSpecHomEquivAlgHom`. -/
theorem algSpecCompCoyonedaIso_hom_app_apply (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ)
    (g : ((CommAlgCat.finiteEtale R).ι.op ⋙ algSpec R ⋙
        coyoneda.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))))).obj A) :
    (algSpecCompCoyonedaIso R Ω).hom.app A g =
      AlgebraicGeometry.algSpecHomEquivAlgHom A.unop.obj (.of R Ω) g :=
  (rfl)

variable [IsSepClosed Ω]

/-- The underlying isomorphism of types of {forward}`specCompFiberIso`. -/
private noncomputable def specCompFiberCompInclIso :
    (spec R ⋙ fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))) ⋙ FintypeCat.incl ≅
      CommAlgCat.FiniteEtale.fiber R Ω ⋙ FintypeCat.incl :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (spec R) (fiberCompInclIso _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    -- `spec R` followed by the inclusion into `Over (Spec R)` is `algSpec R` (`spec_comp_ι`).
    Functor.isoWhiskerRight (eqToIso (spec_comp_ι R)) _ ≪≫ Functor.associator _ _ _ ≪≫
    algSpecCompCoyonedaIso R Ω

/-- *The geometric fibre of the spectrum of a finite étale algebra is its set of {lean}`Ω`-points.*
For a separably closed {lean}`R`-algebra {lean}`Ω`, the geometric fibre at
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` of the spectrum of a finite
étale {lean}`R`-algebra $`A` is the finite set $`\operatorname{Hom}_{R\text{-alg}}(A, \Omega)`,
naturally in $`A`. A point of the fibre goes to the {lean}`R`-algebra map whose spectrum is the
corresponding lift of the geometric point ({forward}`algSpec_map_specCompFiberIso_hom_app`). -/
noncomputable def specCompFiberIso :
    spec R ⋙ fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) ≅
      CommAlgCat.FiniteEtale.fiber R Ω :=
  Functor.fullyFaithfulCancelRight FintypeCat.incl (specCompFiberCompInclIso R Ω)

/-- The algebra map that {name}`specCompFiberIso` attaches to a point {lean}`y` of the geometric
fibre of $`\operatorname{Spec} A` has as spectrum the lift of the geometric point to
$`\operatorname{Spec} A` given by {lean}`y`. -/
theorem algSpec_map_specCompFiberIso_hom_app (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj ((spec R).obj A)) :
    (algSpec R).map (CommAlgCat.ofHom ((specCompFiberIso R Ω).hom.app A y)).op =
      (fiberCompInclIso _).hom.app ((spec R).obj A) y ≫ eqToHom (spec_obj_obj R A) := by
  have h : (specCompFiberIso R Ω).hom.app A y = (specCompFiberCompInclIso R Ω).hom.app A y := by
    have := FintypeCat.incl.map_preimage ((specCompFiberCompInclIso R Ω).hom.app A)
    rw [ObjectProperty.ι_map] at this
    rw [specCompFiberIso, Functor.fullyFaithfulCancelRight_hom_app, ← FintypeCat.hom_apply, this]
  rw [h]
  -- Unfolding `specCompFiberCompInclIso`, the algebra map is `algSpecHomEquivAlgHom` of the lift.
  simp only [specCompFiberCompInclIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, eqToIso.hom, NatTrans.comp_app, Functor.comp_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, eqToHom_app, Category.id_comp, comp_apply]
  rw [algSpecCompCoyonedaIso_hom_app_apply]
  exact AlgebraicGeometry.algSpec_map_algSpecHomEquivAlgHom _

/-- The geometric fibre at $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` of
the spectrum of a finite étale {lean}`R`-algebra {lean}`A` is the set {lean}`A →ₐ[R] Ω`. This is the
component of {name}`specCompFiberIso` at {lean}`A`, as an equivalence of types. -/
noncomputable def specFiberEquiv (A : CommAlgCat.FiniteEtale.{u} R) :
    (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj ((spec R).obj (op A)) ≃
      (A.obj →ₐ[R] Ω) :=
  FintypeCat.equivEquivIso.symm ((specCompFiberIso R Ω).app (op A))

/-- {name}`specFiberEquiv` is the component of {name}`specCompFiberIso`. -/
theorem specFiberEquiv_apply (A : CommAlgCat.FiniteEtale.{u} R)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj ((spec R).obj (op A))) :
    specFiberEquiv R Ω A y = (specCompFiberIso R Ω).hom.app (op A) y :=
  (rfl)

/-- *Naturality of {name}`specFiberEquiv`.* On geometric fibres, the spectrum of a map
$`f : A \longrightarrow B` of finite étale {lean}`R`-algebras acts on {lean}`Ω`-points by
precomposition with {lean}`f`. -/
@[simp]
theorem specFiberEquiv_map {A B : CommAlgCat.FiniteEtale.{u} R} (f : A ⟶ B)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj ((spec R).obj (op B))) :
    specFiberEquiv R Ω A ((fiber _).map ((spec R).map f.op) y) =
      (specFiberEquiv R Ω B y).comp f.hom.hom :=
  ConcreteCategory.congr_hom ((specCompFiberIso R Ω).hom.naturality f.op) y

end TauCeti.FiniteEtaleScheme
