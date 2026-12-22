/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.CommAlgCat.Away.Points
public import TauCeti.Algebra.Category.Ring.Projective.Line.MultiHomogeneousIdeal
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal opens of affine space inside products of the projective line

This file constructs the functor-level geometry connecting principal opens
{name}`TauCeti.CommAlgCat.basicOpen` $`g` $`a` of affine space $`\operatorname{Spec} T`
(for an $`A`-algebra equivalence $`e` from {name}`MvPolynomial` $`\iota` $`A` to $`T`) with products
$`(\mathbb{P}^1)^{\iota}` of the projective line and their multihomogeneous ideal families:

* {forward}`TauCeti.projLine.affineToProjLinePow`,
  {forward}`TauCeti.projLine.mono_affineToProjLinePow`: the monomorphic embedding of affine
  $`\iota`-space into $`(\mathbb{P}^1)^{\iota}` via
  {name (full := TauCeti.projLine.affinePt)}`projLine.affinePt`.
* {forward}`TauCeti.projLine.multiHomogeneousIdealFamily`,
  {forward}`TauCeti.projLine.multiHomogeneousIdealFamily_bot_eq_top_iff`: the
  {name (full := CategoryTheory.IdealFamily)}`IdealFamily` on $`(\mathbb{P}^1)^{\iota}` associated
  to a polynomial $`\Phi` in {name}`MvPolynomial` $`\iota` $`A` and an {name}`Ideal` $`J` of $`A`,
  and the identification of its unit-ideal locus (for $`J = \bot`, $`\Phi = e^{-1}(a)`) with the
  image of {name}`TauCeti.CommAlgCat.basicOpen` $`g` $`a` under
  {forward}`TauCeti.projLine.affineToProjLinePow` applied to $`g` and $`e`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Duality/GoodPairs.lean][GoodPairs] (the source's
[New.Variety.affineToLines][GoodPairs-133], [New.Variety.multihomFamily][GoodPairs-200]
and [New.Variety.multihomogeneousIdeal\_eq\_top\_iff][GoodPairs-152]), generalized from
{forward_lean}`Fin d` on the source's test objects over $`A` to an arbitrary index type
$`\iota` and functor $`g` from $`C` to {name}`CommAlgCat` $`A`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[GoodPairs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean
[GoodPairs-133]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean#L133
[GoodPairs-152]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean#L152
[GoodPairs-200]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean#L200
-/

public section

open CategoryTheory

universe u' v' u v

namespace TauCeti.projLine

variable {C : Type u'} [Category.{v'} C] {ι : Type v} {A T : Type u} [CommRing A] [CommRing T]
  [Algebra A T] (g : C ⥤ CommAlgCat.{u} A)

/-- For an {lean}`A`-algebra equivalence {lean}`e : MvPolynomial ι A ≃ₐ[A] T`, the natural embedding
of $`\operatorname{Spec} T` into $`(\mathbb{P}^1)^{\iota}` along {lean}`g`, sending
an {lean}`A`-algebra map $`\psi : T \to g(c)`
to $`i \mapsto \operatorname{affinePt}(\psi(e(X_i)))`. -/
noncomputable def affineToProjLinePow (e : MvPolynomial ι A ≃ₐ[A] T) :
    (g ⋙ uliftCoyoneda.{v}.obj (Opposite.op (CommAlgCat.of A T))) ⟶
      (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι) where
  app _ := TypeCat.ofHom fun ψ i ↦ affinePt (ψ.down.hom (e (.X i)))
  naturality _ _ f := by
    ext ψ
    funext i
    exact (map_affinePt ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f)
      (ψ.down.hom (e (.X i)))).symm

/-- Evaluating {lean}`affineToProjLinePow g e` at a point {lean}`ψ` gives
$`\operatorname{affinePt}(\psi(e(X(i))))` in coordinate {lean}`i`. -/
@[simp]
theorem affineToProjLinePow_app_apply (e : MvPolynomial ι A ≃ₐ[A] T) (c : C)
    (ψ : ULift.{v} (CommAlgCat.of A T ⟶ g.obj c)) (i : ι) :
    ConcreteCategory.hom
      (X := ULift.{v} (CommAlgCat.of A T ⟶ g.obj c))
      (Y := (projLinePow.{u, v} ι).obj (CommRingCat.of (g.obj c)))
      ((affineToProjLinePow g e).app c) ψ i =
      affinePt (B := CommRingCat.of (g.obj c)) (ψ.down.hom (e (.X i))) :=
  (rfl)

/-- {lean}`affineToProjLinePow g e` is a monomorphism: an {lean}`A`-algebra map out of
$`T \simeq_{A} A[X_i]` is determined by its values on the generators $`e(X_i)`. -/
instance mono_affineToProjLinePow (e : MvPolynomial ι A ≃ₐ[A] T) :
    Mono (affineToProjLinePow g e) := by
  have (c : C) : Mono ((affineToProjLinePow g e).app c) :=
    (CategoryTheory.mono_iff_injective _).mpr fun ψ χ h ↦ by
      refine ULift.down_injective <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦ ?_
      obtain ⟨p, rfl⟩ := e.surjective t
      have hcomp : ψ.down.hom.comp e.toAlgHom = χ.down.hom.comp e.toAlgHom := by
        ext i
        exact affinePt_injective (congrFun h i)
      exact AlgHom.congr_fun hcomp p
  exact NatTrans.mono_of_mono_app (affineToProjLinePow g e)

/-- The compatible family of multihomogeneous ideals on $`(\mathbb{P}^1)^{\iota}` along {lean}`g`
associated to {lean}`Φ : MvPolynomial ι A` and {lean}`J : Ideal A`. -/
noncomputable def multiHomogeneousIdealFamily [Fintype ι] (Φ : MvPolynomial ι A) (J : Ideal A) :
    IdealFamily
      (Functor.Elements.π (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι) ⋙
        g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) where
  ideal x := Φ.multiHomogeneousIdeal J (algebraMap A (g.obj x.obj))
    (fun i ↦ (unimodularRow (x.val i)).swap)
  map_eq {x y} f := by
    rw [← f.map_val]
    have h := map_multiHomogeneousIdeal_unimodularRow Φ J (algebraMap A (g.obj x.obj))
      ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f.hom) x.val
    have hcomp : ((g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f.hom).hom.comp
        (algebraMap A (g.obj x.obj)) = algebraMap A (g.obj y.obj) :=
      (g.map f.hom).hom.comp_algebraMap
    rw [hcomp] at h
    exact h

@[simp]
theorem multiHomogeneousIdealFamily_ideal [Fintype ι] (Φ : MvPolynomial ι A) (J : Ideal A)
    (x : (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι).Elements) :
    (multiHomogeneousIdealFamily g Φ J).ideal x =
      Φ.multiHomogeneousIdeal J (algebraMap A (g.obj x.obj))
        (fun i ↦ (unimodularRow (x.val i)).swap) :=
  (rfl)

/-- For $`J = \bot` and $`a : T`, the multihomogeneous ideal of {lean}`e.symm a` at an element
{lean}`x` of $`(\mathbb{P}^1)^{\iota}` is the unit ideal if and only if {lean}`x.val` lies in the
image of {lean}`TauCeti.CommAlgCat.basicOpen g a` under {lean}`affineToProjLinePow g e`. -/
theorem multiHomogeneousIdealFamily_bot_eq_top_iff [Fintype ι] (e : MvPolynomial ι A ≃ₐ[A] T)
    (a : T)
    (x : (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ projLinePow.{u, v} ι).Elements) :
    (multiHomogeneousIdealFamily g (e.symm a) ⊥).ideal x = ⊤ ↔
      x.val ∈ (Subfunctor.range
        ((TauCeti.CommAlgCat.basicOpen.{v} g a).ι ≫ affineToProjLinePow g e)).obj x.obj := by
  rw [multiHomogeneousIdealFamily_ideal]
  refine (multiHomogeneousIdeal_bot_unimodularRow_eq_top_iff
    (B := (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).obj x.obj)
    (e.symm a) (algebraMap A (g.obj x.obj)) x.val).trans ?_
  constructor
  · rintro ⟨p, hp, hunit⟩
    let ψ : (g ⋙ uliftCoyoneda.{v}.obj (Opposite.op (CommAlgCat.of A T))).obj x.obj :=
      ULift.up (CommAlgCat.ofHom ((MvPolynomial.aeval (R := A) (S₁ := g.obj x.obj) p).comp e.symm))
    refine ⟨⟨ψ, (TauCeti.CommAlgCat.mem_basicOpen_iff g a ψ).mpr ?_⟩, funext fun i ↦ ?_⟩
    · simpa [ψ, MvPolynomial.aeval_def] using hunit
    · exact (affineToProjLinePow_app_apply g e x.obj ψ i).trans (by simpa [ψ] using hp i)
  · rintro ⟨⟨⟨ψ⟩, hψ⟩, hq⟩
    refine ⟨fun i ↦ ψ.hom (e (.X i)), fun i ↦ congrFun hq i, ?_⟩
    have heval : MvPolynomial.eval₂ (algebraMap A (g.obj x.obj)) (fun i ↦ ψ.hom (e (.X i)))
        (e.symm a) = ψ.hom a := by
      simpa [MvPolynomial.aeval_def, Function.comp_def] using
        (congr($(MvPolynomial.aeval_unique (ψ.hom.comp e.toAlgHom)) (e.symm a))).symm
    simpa [heval] using (TauCeti.CommAlgCat.mem_basicOpen_iff.{v} g a ⟨ψ⟩).mp hψ

end TauCeti.projLine
