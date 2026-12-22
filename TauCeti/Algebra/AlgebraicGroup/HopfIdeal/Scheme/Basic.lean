/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed subgroup schemes from Hopf ideals

A Hopf ideal $`I` in a commutative Hopf algebra $`H` determines a quotient commutative Hopf
algebra $`H / I`. Applying relative spectrum contravariantly to the quotient morphism gives a
morphism of group objects

$`\operatorname{Spec}(H / I) \longrightarrow \operatorname{Spec}(H)`

over $`\operatorname{Spec} R`. Its underlying morphism of schemes is a closed immersion because the
coordinate map is surjective. Thus the construction retains the scheme structure cut out by $`I`,
rather than only the induced inclusion on ordinary points.

If $`I \le J`, the quotient-to-quotient coordinate map $`H / I \longrightarrow H / J` gives a closed
immersion $`\operatorname{Spec}(H / J) \longrightarrow \operatorname{Spec}(H / I)`. The ambient
triangle, identity, and composition laws below record that these closed subgroup schemes depend
contravariantly on the Hopf ideal. For a finite-type coordinate Hopf algebra, the quotient group
scheme remains locally of finite type over the base.

The pinned affine-group-scheme bridge requires the base ring and the Hopf-algebra carrier to lie
in the same universe, which is reflected in all scheme-level declarations in this file.

## Main declarations

* {forward}`TauCeti.CommHopfAlgCat.quotientSpec`: the group scheme represented by $`H / I`.
* {forward}`TauCeti.CommHopfAlgCat.isAffine_quotientSpec`: its underlying scheme is affine.
* {forward}`TauCeti.CommHopfAlgCat.quotientSpecι`: its group-object morphism to the group scheme
  represented by $`H`.
* {forward}`CommHopfAlgCat.mapMulEquiv_comp_quotientSpecι`: on points, the inclusion of the closed
  subgroup cut out by a Hopf ideal is the map of points
  {name}`TauCeti.CommHopfAlgCat.quotientPointsHom`.
* {forward}`TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι`: the underlying scheme morphism
  of {forward (full := TauCeti.CommHopfAlgCat.quotientSpecι)}`quotientSpecι` is a closed immersion.
* {forward}`TauCeti.CommHopfAlgCat.quotientSpecMapOfLe`: the closed subgroup morphism induced by
  $`I \le J`.
* {forward}`TauCeti.CommHopfAlgCat.surjective_quotientSpecMapOfLe_of_le_nilradical`: it is
  surjective when the image of $`J` in $`H / I` is nil.
* {forward}`CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec`: for $`I \le J`, the subgroup
  scheme of $`\operatorname{Spec} (H / I)` cut out by the image of $`J` is that of $`J`.
* {forward}`CommHopfAlgCat.locallyOfFiniteType_quotientSpec`: a finite-type commutative Hopf algebra
  has quotient group schemes locally of finite type over $`\operatorname{Spec} R`.

## References

Milne, _Algebraic Groups_, Definition 3.10 and Propositions 3.12 and 3.15, describes Hopf-ideal
quotients and their relation to closed subgroup schemes over a field. The forward construction
used here works over an arbitrary commutative ring and is supplied by Tau Ceti's quotient Hopf
algebra API together with Mathlib's affine $`\operatorname{Spec}` and closed-immersion APIs.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory

namespace TauCeti

universe u

namespace CommHopfAlgCat

open AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- The affine group scheme represented by the quotient Hopf algebra $`H / I`.

The same-universe restriction on {lean}`H` is imposed by Mathlib's current
{name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec` construction. -/
noncomputable abbrev quotientSpec (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) : Grp (Over (Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (quotient H I))

/-- The scheme underlying a Hopf-ideal quotient group scheme is affine: it is the spectrum of
the quotient Hopf algebra. -/
instance isAffine_quotientSpec (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsAffine (quotientSpec H I).X.left := by
  rw [hopfSpec_obj_X_left]
  exact isAffine_Spec _

/-- The group-object morphism $`\operatorname{Spec}(H / I) \longrightarrow \operatorname{Spec}(H)`
induced contravariantly by the quotient Hopf-algebra morphism $`H \longrightarrow H / I`. -/
noncomputable def quotientSpecι (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) :
    quotientSpec H I ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op H) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (mkQuotient H I).op

/-- {name}`quotientSpecι` is the image under {name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec`
of the opposite quotient morphism. -/
lemma quotientSpecι_def (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    quotientSpecι H I =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (mkQuotient H I).op :=
  (rfl)

/-- The morphism over the base underlying the subgroup inclusion is the spectrum of the
coordinate quotient map. -/
lemma _root_.CommHopfAlgCat.quotientSpecι_hom_hom
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    (quotientSpecι H I).hom.hom =
      (Spec.map (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of R)) := by
  rw [quotientSpecι_def]
  rfl

/-- On {lean}`A`-points, the inclusion
$`\operatorname{Spec} (H / I) \longrightarrow \operatorname{Spec} H` of the closed subgroup cut out
by {lean}`I` is the map of points {lean}`quotientPointsHom H I A`. -/
@[reassoc]
theorem _root_.CommHopfAlgCat.mapMulEquiv_comp_quotientSpecι
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := H.quotient I) A) :
    Spec.mapMulEquiv g ≫ (quotientSpecι H I).hom.hom =
      Spec.mapMulEquiv (quotientPointsHom H I A g) := by
  rw [_root_.CommHopfAlgCat.quotientSpecι_hom_hom, coe_quotientPointsHom]
  exact (mapMulEquiv_mapDomain A _ g).symm

/-- A morphism into a quotient Hopf spectrum, followed by its inclusion, is represented by
precomposing the coordinate morphism with the quotient map. -/
lemma hopfSpec_map_comp_quotientSpecι {H K : _root_.CommHopfAlgCat.{u} R}
    (I : HopfIdeal R H) (f : quotient H I ⟶ K) :
    (hopfSpec (CommRingCat.of R)).map f.op ≫ quotientSpecι H I =
      (hopfSpec (CommRingCat.of R)).map (mkQuotient H I ≫ f).op := by
  rw [quotientSpecι_def, op_comp, Functor.map_comp]

/-- Transporting a quotient spectrum along an equality of Hopf ideals and then including it into
the ambient Hopf spectrum gives the original quotient-spectrum inclusion. -/
theorem eqToHom_comp_quotientSpecι (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (h : I = J) :
    eqToHom (congrArg (quotientSpec H) h) ≫ quotientSpecι H J = quotientSpecι H I := by
  subst J
  simp

/-- The underlying scheme morphism of {name}`quotientSpecι` is a closed immersion. Thus the quotient
Hopf algebra defines a closed subgroup scheme of the affine group scheme represented by {lean}`H`.
-/
instance isClosedImmersion_quotientSpecι (H : _root_.CommHopfAlgCat.{u} R)
    (I : HopfIdeal R H) : IsClosedImmersion (quotientSpecι H I).hom.hom.left := by
  rw [quotientSpecι_def, isClosedImmersion_hopfSpec_map_iff]
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I.toIdeal q
  exact ⟨h, mkQuotient_apply H I h⟩

/-- The closed-subgroup inclusion is a monomorphism in schemes over the ground ring. -/
instance _root_.CommHopfAlgCat.quotientSpecι_hom_mono
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    Mono (quotientSpecι H I).hom.hom :=
  Over.mono_of_mono_left (quotientSpecι H I).hom.hom

/-- If $`I \le J`, the quotient coordinate map $`H / I \longrightarrow H / J` induces the
group-object morphism $`\operatorname{Spec}(H / J) \longrightarrow \operatorname{Spec}(H / I)`. -/
noncomputable def quotientSpecMapOfLe (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) : quotientSpec H J ⟶ quotientSpec H I :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (quotientMapOfLe H hIJ).op

/-- {name}`quotientSpecMapOfLe` is the image under
{name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec` of the opposite quotient-to-quotient morphism.
-/
lemma quotientSpecMapOfLe_def (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    quotientSpecMapOfLe H hIJ =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (quotientMapOfLe H hIJ).op :=
  (rfl)

/-- The scheme morphism underlying {name}`quotientSpecMapOfLe` is a closed immersion. In particular,
a larger Hopf ideal defines a closed subgroup scheme of the subgroup defined by a smaller one. -/
instance isClosedImmersion_quotientSpecMapOfLe (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    IsClosedImmersion (quotientSpecMapOfLe H hIJ).hom.hom.left := by
  rw [quotientSpecMapOfLe_def, isClosedImmersion_hopfSpec_map_iff]
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J.toIdeal q
  exact ⟨Ideal.Quotient.mkₐ R I.toIdeal h, quotientMapOfLe_mk H hIJ h⟩

/-- If the image of {lean}`J` in $`H / I` consists of nilpotent elements, the closed subgroup
inclusion $`\operatorname{Spec}(H / J) \longrightarrow \operatorname{Spec}(H / I)` is surjective:
both quotients have the same prime ideals. This applies when {lean}`J` cuts out the reduction of
$`H / I`. -/
theorem surjective_quotientSpecMapOfLe_of_le_nilradical (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J)
    (hJ : (J.map (mkQuotient H I).hom).toIdeal ≤ nilradical (quotient H I)) :
    Surjective (quotientSpecMapOfLe H hIJ).hom.hom.left := by
  rw [quotientSpecMapOfLe_def, hopfSpec_map_hom_hom_left]
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ Set.range
      (PrimeSpectrum.comap (quotientMapOfLe H hIJ).hom.toAlgHom.toRingHom) := by
    rw [range_comap_of_surjective _ _ (quotientMapOfLe_surjective H hIJ),
      quotientMapOfLe_ker H hIJ]
    apply PrimeSpectrum.zeroLocus_anti_mono_ideal hJ
    rw [PrimeSpectrum.zeroLocus_nilradical]
    trivial
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, (Spec.map_apply (CommRingCat.ofHom _) y).trans hy⟩

/-- The inclusion associated to $`I \le J`, followed by the inclusion into the ambient group scheme,
is the inclusion associated to {lean}`J`. -/
@[simp]
lemma quotientSpecMapOfLe_comp_quotientSpecι (H : _root_.CommHopfAlgCat.{u} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    quotientSpecMapOfLe H hIJ ≫ quotientSpecι H I = quotientSpecι H J := by
  rw [quotientSpecMapOfLe_def, quotientSpecι_def, quotientSpecι_def,
    ← (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map_comp,
    ← op_comp, mkQuotient_comp_quotientMapOfLe]

/-- The group-scheme inclusion induced by the reflexive inclusion $`I \le I` is the identity. -/
@[simp]
lemma quotientSpecMapOfLe_refl (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    quotientSpecMapOfLe H (le_refl I) = 𝟙 (quotientSpec H I) := by
  rw [quotientSpecMapOfLe_def, quotientMapOfLe_refl]
  exact (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map_id _

/-- Closed subgroup morphisms compose contravariantly along inclusions $`I \le J \le K`. -/
@[simp]
lemma quotientSpecMapOfLe_comp (H : _root_.CommHopfAlgCat.{u} R)
    {I J K : HopfIdeal R H} (hIJ : I ≤ J) (hJK : J ≤ K) :
    quotientSpecMapOfLe H hJK ≫ quotientSpecMapOfLe H hIJ =
      quotientSpecMapOfLe H (hIJ.trans hJK) := by
  rw [quotientSpecMapOfLe_def, quotientSpecMapOfLe_def, quotientSpecMapOfLe_def,
    ← (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map_comp,
    ← op_comp, quotientMapOfLe_comp]

section RelativeQuotient

/-! ### Quotients of quotients

For Hopf ideals $`I \le J` of $`H`, the closed subgroup scheme cut out by the image of $`J` in
$`\operatorname{Spec} (H / I)` is the one cut out by $`J` in $`\operatorname{Spec} H`. As for
{name}`CommHopfAlgCat.Hom.quotientIsoQuotientQuotient`, the statements take the quotient morphism
$`q : H \longrightarrow H / I` together with $`hq : q = ` {name}`mkQuotient` applied to $`H` and
$`I`, so that they apply verbatim to a coordinate map that is only propositionally the quotient
morphism. -/

variable {H : _root_.CommHopfAlgCat.{u} R} {I J : HopfIdeal R H}

/-- The closed subgroup scheme of $`\operatorname{Spec} (H / I)` cut out by the image of {lean}`J`
is the one cut out by {lean}`J` in $`\operatorname{Spec} H`. -/
noncomputable def _root_.CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec
    (q : H ⟶ CommHopfAlgCat.quotient H I) (hq : q = CommHopfAlgCat.mkQuotient H I)
    (hIJ : I ≤ J) :
    quotientSpec (CommHopfAlgCat.quotient H I) (J.map q.hom) ≅ quotientSpec H J :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (q.quotientIsoQuotientQuotient hq hIJ).op

/-- {name}`CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec` is the image under
{name (full := AlgebraicGeometry.hopfSpec)}`hopfSpec` of the opposite of the third isomorphism
{name}`CommHopfAlgCat.Hom.quotientIsoQuotientQuotient`. -/
lemma _root_.CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec_def
    (q : H ⟶ CommHopfAlgCat.quotient H I) (hq : q = CommHopfAlgCat.mkQuotient H I)
    (hIJ : I ≤ J) :
    q.quotientSpecQuotientIsoQuotientSpec hq hIJ =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
        (q.quotientIsoQuotientQuotient hq hIJ).op :=
  (rfl)

/-- Under {name}`CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec`, the inclusion of the
subgroup scheme of {lean}`J` into that of {lean}`I` is the inclusion of the subgroup scheme of the
image of {lean}`J` into $`\operatorname{Spec} (H / I)`. -/
@[reassoc (attr := simp)]
theorem _root_.CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec_hom_comp_quotientSpecMapOfLe
    (q : H ⟶ CommHopfAlgCat.quotient H I) (hq : q = CommHopfAlgCat.mkQuotient H I)
    (hIJ : I ≤ J) :
    (q.quotientSpecQuotientIsoQuotientSpec hq hIJ).hom ≫ quotientSpecMapOfLe H hIJ =
      quotientSpecι (CommHopfAlgCat.quotient H I) (J.map q.hom) := by
  rw [CommHopfAlgCat.Hom.quotientSpecQuotientIsoQuotientSpec_def, quotientSpecMapOfLe_def,
    quotientSpecι_def, Functor.mapIso_hom, Iso.op_hom,
    ← (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map_comp, ← op_comp]
  congr 2
  rw [← cancel_epi (CommHopfAlgCat.mkQuotient H I),
    CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc,
    CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoQuotientQuotient_hom, hq]

end RelativeQuotient

end CommHopfAlgCat

end TauCeti

namespace CommHopfAlgCat

open AlgebraicGeometry TauCeti TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R]

/-- If the commutative Hopf algebra {lean}`H` is of finite type, then the group scheme represented
by $`H / I` is locally of finite type over $`\operatorname{Spec} R`. No finite-generation hypothesis
on {lean}`I` is needed. -/
instance locallyOfFiniteType_quotientSpec (H : _root_.CommHopfAlgCat.{u} R)
    [Algebra.FiniteType R H] (I : HopfIdeal R H) :
    LocallyOfFiniteType (quotientSpec H I).X.hom := by
  -- Mathlib's `specOverSpec` has a documented `OverClass` instance diamond. A standalone
  -- rewrite lemma for this structural morphism selects the other instance path, after which
  -- typeclass search cannot use the finite-type instance of `H ⧸ I`; `change` keeps it usable.
  change LocallyOfFiniteType
    (Spec (CommRingCat.of (H ⧸ I.toIdeal)) ↘ Spec (CommRingCat.of R))
  infer_instance

end CommHopfAlgCat
