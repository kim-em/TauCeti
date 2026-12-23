/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.AlgebraicGeometry.GroupAction.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Decomposition and inertia groups of a group acting on a scheme

Let a group $`G` act on a scheme $`Y` by automorphisms, a monoid homomorphism $`\sigma` from $`G` to
$`\operatorname{Aut}(Y)`. For a point $`y` of $`Y`, the _decomposition group_
$`D_y = \operatorname{decomposition}(\sigma, y)` is the stabilizer of $`y`, and the _inertia group_
$`I_y = \operatorname{inertia}(\sigma, y)` is the subgroup of $`D_y` acting trivially on the residue
field $`\kappa(y)`. These are the groups attached to a point of a Galois cover, such as the
normalization of a normal scheme in a finite Galois extension of its function field.

The inertia group is defined as the stabilizer of the canonical morphism
$`\operatorname{Spec} \kappa(y) \longrightarrow Y` under post-composition. Since a morphism from the
spectrum of a field is a point together with an embedding of its residue field, this is the subgroup
of elements fixing $`y` whose residue field map at $`y` is the identity
({forward (full := TauCeti.SchemeInertia.mem_inertia_iff_residueFieldMap)}`mem_inertia_iff_residueFieldMap`).
More generally, for every field $`K`, the elements fixing a $`K`-valued point lying over $`y` are
exactly those of $`I_y`
({forward (full := TauCeti.SchemeInertia.comp_eq_self_iff_mem_inertia)}`comp_eq_self_iff_mem_inertia`):
the stabilizer of a geometric point over $`y` is the inertia group, not the decomposition group.

The decomposition group acts on $`\kappa(y)` through
{forward (full := TauCeti.SchemeInertia.residueAction)}`residueAction` of σ and y, whose kernel is
the inertia group ({forward (full := TauCeti.SchemeInertia.ker_residueAction)}`ker_residueAction`);
if $`G` acts by automorphisms over a scheme $`X`, this action fixes the residue field of the image
of $`y` in $`X`. Moving the point by $`g` conjugates both groups by $`g`
({forward (full := TauCeti.SchemeInertia.decomposition_apply_eq_map_conj)}`decomposition_apply_eq_map_conj`,
{forward (full := TauCeti.SchemeInertia.inertia_apply_eq_map_conj)}`inertia_apply_eq_map_conj`).

On values of global functions,
{forward (full := TauCeti.SchemeInertia.residueAction)}`residueAction` of σ and y agrees with the
action $`g \cdot a = (\sigma(g^{-1}))^*(a)` of $`G` on $`\Gamma(Y, \top)`
({name}`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`), evaluated at $`y`
({forward (full := TauCeti.SchemeInertia.residueAction_Γevaluation)}`residueAction_Γevaluation`).
Using the $`G`-equivariance of $`Y \longrightarrow \operatorname{Spec} \Gamma(Y, \top)`
({name}`AlgebraicGeometry.Scheme.toSpecΓ_equivariant` in
{module}`TauCeti.AlgebraicGeometry.GroupAction.GlobalSections`), comparing with the prime ideal
$`P` of global functions vanishing at $`y` (the image of $`y` in
$`\operatorname{Spec} \Gamma(Y, \top)`), $`D_y` lies in the stabilizer of $`P` and $`I_y` lies
in the group {name}`Ideal.inertia` of $`P` for $`G`
({forward (full := TauCeti.SchemeInertia.decomposition_le_stabilizer)}`decomposition_le_stabilizer`,
{forward (full := TauCeti.SchemeInertia.inertia_le_ideal_inertia)}`inertia_le_ideal_inertia`); when
{name}`AlgebraicGeometry.Scheme.toSpecΓ` of $`Y` is a monomorphism (in particular when $`Y` is
quasi-affine), both inclusions are equalities
({forward (full := TauCeti.SchemeInertia.decomposition_eq_stabilizer)}`decomposition_eq_stabilizer`,
{forward (full := TauCeti.SchemeInertia.inertia_eq_ideal_inertia)}`inertia_eq_ideal_inertia`).

Let $`\pi : Y \longrightarrow X` be a $`G`-invariant morphism and $`x = \pi y`. Then $`D_y` acts on
$`\kappa(y)` by automorphisms over $`\kappa(x)`
({forward (full := TauCeti.SchemeInertia.residueAlgAction)}`residueAlgAction` applied to σ, π, hπ
and y). Suppose moreover that any two points of $`Y` with values in a field and the same image in
$`X` differ by an element of $`G`, as for the projection to the quotient by a finite group with an
invariant affine open cover
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic")}`TauCeti.InvariantQuotient.asIso_hom_projection`,
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic")}`TauCeti.InvariantQuotient.exists_comp_eq_of_comp_projection_eq`).
Then every automorphism of $`\kappa(y)` over $`\kappa(x)` comes from $`D_y`
({forward (full := TauCeti.SchemeInertia.residueAlgAction_surjective)}`residueAlgAction_surjective`):
if $`\tau` is one, the point $`\operatorname{Spec} \kappa(y) \longrightarrow Y` and its twist by
$`\tau` have the same image in $`X`, so they differ by an element of $`G`, which then fixes $`y` and
acts on $`\kappa(y)` by $`\tau`. Hence $`D_y / I_y \cong \operatorname{Aut}(\kappa(y)/\kappa(x))`
({forward (full := TauCeti.SchemeInertia.decompositionQuotientInertiaEquiv)}`decompositionQuotientInertiaEquiv`).

For a group acting on a commutative ring $`A`, and so on $`\operatorname{Spec} A` by
{name}`TauCeti.AffineInvariantQuotient.specAction`, the decomposition and inertia groups of a prime
$`\mathfrak{p}` are Mathlib's $`\operatorname{stabilizer}(G, \mathfrak{p})`
({name}`MulAction.stabilizer`) and $`\operatorname{inertia}(G, \mathfrak{p})`
({name}`Ideal.inertia`)
({forward (full := TauCeti.SchemeInertia.decomposition_specAction)}`decomposition_specAction`,
{forward (full := TauCeti.SchemeInertia.inertia_specAction)}`inertia_specAction`). This makes
Mathlib's ramification theory of Galois extensions of rings available for affine Galois covers.

## Main definitions

* {forward (full := TauCeti.SchemeInertia.pointMulAction)}`pointMulAction` of σ,
  {forward (full := TauCeti.SchemeInertia.homMulAction)}`homMulAction` of σ and X: the actions of
  $`G` on the points of $`Y` and, by post-composition, on morphisms $`X \longrightarrow Y`.
* {forward (full := TauCeti.SchemeInertia.decomposition)}`decomposition` of σ and y: the
  decomposition group of $`y`.
* {forward (full := TauCeti.SchemeInertia.inertia)}`inertia` of σ and y: the inertia group of $`y`.
* $`\operatorname{residueAction}(\sigma, y)`: the action of the decomposition group on $`\kappa(y)`.
* {forward (full := TauCeti.SchemeInertia.residueAlgAction)}`residueAlgAction` applied to σ, π, hπ
  and y: for $`G` acting over $`X`, the action of the decomposition group on $`\kappa(y)` by
  automorphisms over $`\kappa(\pi y)`.
* {forward (full := TauCeti.SchemeInertia.decompositionQuotientInertiaEquiv)}`decompositionQuotientInertiaEquiv`
  applied to σ, π, hπ, horb and y: if points of $`Y` with values in a field and the same image in
  $`X` differ by an element of $`G`, the isomorphism
  $`D_y / I_y \simeq_{*} \operatorname{Aut}(\kappa(y)/\kappa(\pi(y)))`.

## Main results

* {forward (full := TauCeti.SchemeInertia.comp_eq_self_iff_mem_inertia)}`comp_eq_self_iff_mem_inertia`:
  the stabilizer of a point with values in a field is the inertia group of its image point.
* {forward (full := TauCeti.SchemeInertia.inertia_apply_of_mono)}`inertia_apply_of_mono`: an
  equivariant monomorphism, such as the inclusion of an invariant open, preserves inertia groups.
* {forward (full := TauCeti.SchemeInertia.range_equalizer_ι)}`range_equalizer_ι`: the points of the
  scheme-theoretic fixed locus of $`g`, the equalizer of $`\sigma g` and the identity, are the
  points whose inertia group contains $`g`.
* {forward (full := TauCeti.SchemeInertia.ker_residueAction)}`ker_residueAction`,
  {forward (full := TauCeti.SchemeInertia.ker_residueAlgAction)}`ker_residueAlgAction`: the inertia
  group is the kernel of the action on the residue field.
* {forward (full := TauCeti.SchemeInertia.residueAction_Γevaluation)}`residueAction_Γevaluation`:
  evaluation of global functions at $`y` is equivariant for the decomposition group.
* {forward (full := TauCeti.SchemeInertia.decomposition_eq_stabilizer)}`decomposition_eq_stabilizer`,
  {forward (full := TauCeti.SchemeInertia.inertia_eq_ideal_inertia)}`inertia_eq_ideal_inertia`: when
  {name}`AlgebraicGeometry.Scheme.toSpecΓ` of $`Y` is a monomorphism (in particular on a
  quasi-affine scheme), the decomposition and inertia groups of $`y` are the stabilizer and the
  inertia group of the prime ideal of global functions vanishing at $`y`.
* {forward (full := TauCeti.SchemeInertia.residueAlgAction_surjective)}`residueAlgAction_surjective`:
  if points of $`Y` with values in a field and the same image in $`X` differ by an element of $`G`,
  the decomposition group surjects onto the automorphisms of $`\kappa(y)` over $`\kappa(\pi y)`.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental (SGA 1)_, Exposé V, §2,
  Proposition 2.2.
* N. Bourbaki, _Commutative Algebra_, Chapter V, §2, no. 2.
* J.-P. Serre, _Local Fields_, Chapter I, §7.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Pointwise

namespace TauCeti.SchemeInertia

universe u v

variable {Y : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut Y)

/-- The action of {lean}`G` on the points of {lean}`Y` through {lean}`σ`. It is not an instance,
since {lean}`σ` is data; install it locally to select this action. -/
@[instance_reducible]
def pointMulAction : MulAction G Y where
  smul g y := (σ g).asIso.hom y
  -- The `•` in these goals is the `smul` field under construction, which `simp` cannot unfold
  -- (plain `by simp` makes no progress); `show` restates each law through that field's
  -- definition, where `simp` closes it since `σ` is a monoid homomorphism.
  one_smul y := show (σ 1).asIso.hom y = y by simp
  mul_smul a b y := show (σ (a * b)).asIso.hom y = (σ a).asIso.hom ((σ b).asIso.hom y) by simp

/-- An element acts on the points of {lean}`Y` through its automorphism. -/
theorem pointMulAction_smul (g : G) (y : Y) :
    letI := pointMulAction σ
    g • y = (σ g).asIso.hom y :=
  (rfl)

/-- The action of {lean}`G` on morphisms $`X \longrightarrow Y` by post-composition with {lean}`σ`,
induced from Mathlib's action of {lean}`End Y`. It is not an instance, since {lean}`σ` is data;
install it locally to select this action. -/
@[instance_reducible]
def homMulAction (X : Scheme.{u}) : MulAction G (X ⟶ Y) :=
  MulAction.compHom _ (Aut.toEnd.comp σ)

/-- An element acts on morphisms into {lean}`Y` by post-composition with its automorphism. -/
theorem homMulAction_smul {X : Scheme.{u}} (g : G) (f : X ⟶ Y) :
    letI := homMulAction σ X
    g • f = f ≫ (σ g).asIso.hom :=
  (rfl)

/-- The *decomposition group* of a point {lean}`y` of a scheme with an action of {lean}`G`: the
stabilizer of {lean}`y`. -/
def decomposition (y : Y) : Subgroup G :=
  letI := pointMulAction σ
  MulAction.stabilizer G y

/-- An element lies in the decomposition group of {lean}`y` exactly when it fixes {lean}`y`. -/
@[simp]
theorem mem_decomposition {y : Y} {g : G} :
    g ∈ decomposition σ y ↔ (σ g).asIso.hom y = y :=
  Iff.rfl

/-- The *inertia group* of a point {lean}`y` of a scheme with an action of {lean}`G`: the subgroup
of elements fixing the canonical morphism $`\operatorname{Spec} \kappa(y) \longrightarrow Y`, that
is, fixing {lean}`y` and acting trivially on its residue field
({forward}`mem_inertia_iff_residueFieldMap`). -/
noncomputable def inertia (y : Y) : Subgroup G :=
  letI := homMulAction σ (Spec (Y.residueField y))
  MulAction.stabilizer G (Y.fromSpecResidueField y)

/-- An element lies in the inertia group of {lean}`y` exactly when it fixes the canonical morphism
$`\operatorname{Spec} \kappa(y) \longrightarrow Y`. -/
@[simp]
theorem mem_inertia {y : Y} {g : G} :
    g ∈ inertia σ y ↔ Y.fromSpecResidueField y ≫ (σ g).asIso.hom = Y.fromSpecResidueField y :=
  Iff.rfl

/-- The inertia group of a point is contained in its decomposition group. -/
theorem inertia_le_decomposition (y : Y) : inertia σ y ≤ decomposition σ y := fun g hg ↦ by
  obtain ⟨s⟩ : Nonempty (Spec (Y.residueField y)) := inferInstance
  have := Scheme.Hom.comp_apply (Y.fromSpecResidueField y) (σ g).asIso.hom s
  rw [(mem_inertia σ).mp hg, Scheme.fromSpecResidueField_apply] at this
  exact this.symm

/-- An element lies in the inertia group of {lean}`y` exactly when it fixes {lean}`y` and its
residue field map at {lean}`y` is the identity of $`\kappa(y)`. -/
theorem mem_inertia_iff_residueFieldMap {y : Y} {g : G} :
    g ∈ inertia σ y ↔ ∃ h : (σ g).asIso.hom y = y,
      (σ g).asIso.hom.residueFieldMap y = (Y.residueFieldCongr h).hom := by
  refine ⟨fun hg ↦ ⟨(mem_decomposition σ).mp (inertia_le_decomposition σ y hg), ?_⟩,
    fun ⟨h, hres⟩ ↦ ?_⟩
  · apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecResidueField ((σ g).asIso.hom y)),
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Scheme.residueFieldCongr_fromSpecResidueField]
    exact hg
  · rw [mem_inertia, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, hres,
      Scheme.residueFieldCongr_fromSpecResidueField]

/-- *Stabilizers of geometric points.* For a field {lean}`K`, an element of {lean}`G` fixes a
{lean}`K`-valued point {lean}`f` of {lean}`Y` exactly when it lies in the inertia group of the image
point of {lean}`f`. -/
theorem comp_eq_self_iff_mem_inertia {K : Type u} [Field K] (f : Spec (.of K) ⟶ Y) {g : G} :
    f ≫ (σ g).asIso.hom = f ↔ g ∈ inertia σ (f (closedPoint K)) := by
  set y := f (closedPoint K)
  set φ := Y.descResidueField (Scheme.stalkClosedPointTo f)
  have hf : Spec.map φ ≫ Y.fromSpecResidueField y = f :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y f
  refine ⟨fun h ↦ ?_, fun hg ↦ by rw [← hf, Category.assoc, (mem_inertia σ).mp hg]⟩
  have hy : (σ g).asIso.hom y = y := by
    have := Scheme.Hom.comp_apply f (σ g).asIso.hom (closedPoint K)
    rw [h] at this
    exact this.symm
  refine (mem_inertia_iff_residueFieldMap σ).mpr ⟨hy, ?_⟩
  have : Mono φ := ConcreteCategory.mono_of_injective φ φ.hom.injective
  rw [← cancel_mono φ]
  apply Spec.map_injective
  rw [← cancel_mono (Y.fromSpecResidueField ((σ g).asIso.hom y)), Spec.map_comp,
    Spec.map_comp, Category.assoc, Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    Scheme.residueFieldCongr_fromSpecResidueField, reassoc_of% hf, hf, h]

/-- {name}`comp_eq_self_iff_mem_inertia` for the point
$`\operatorname{Spec} \kappa(y') \longrightarrow Y` induced by a morphism
$`f : Y' \longrightarrow Y` at a point {lean}`y'` of {lean}`Y'`, whose image point is {lean}`f y'`.
-/
private theorem comp_eq_self_iff_mem_inertia_of_residueField {Y' : Scheme.{u}} (f : Y' ⟶ Y)
    (y' : Y') {g : G} :
    (Y'.fromSpecResidueField y' ≫ f) ≫ (σ g).asIso.hom = Y'.fromSpecResidueField y' ≫ f ↔
      g ∈ inertia σ (f y') :=
  have hy : (Y'.fromSpecResidueField y' ≫ f) (closedPoint (Y'.residueField y')) = f y' :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg f (Scheme.fromSpecResidueField_apply y' _))
  hy ▸ comp_eq_self_iff_mem_inertia σ _

/-- Moving a point by {lean}`g` conjugates its decomposition group by {lean}`g`. -/
theorem decomposition_apply_eq_map_conj (g : G) (y : Y) :
    decomposition σ ((σ g).asIso.hom y) = (decomposition σ y).map (MulAut.conj g).toMonoidHom :=
  letI := pointMulAction σ
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g y

/-- Moving a point by {lean}`g` conjugates its inertia group by {lean}`g`. -/
theorem inertia_apply_eq_map_conj (g : G) (y : Y) :
    inertia σ ((σ g).asIso.hom y) = (inertia σ y).map (MulAut.conj g).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_inertia, mem_inertia, map_mul, map_mul,
    map_inv, Aut.mul_asIso, Aut.mul_asIso, Aut.inv_asIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (σ g).asIso.hom y, Category.assoc,
    cancel_epi]

/-- *Inertia along an equivariant monomorphism.* If a monomorphism $`f : Y' \longrightarrow Y`, for
instance an open immersion, intertwines actions {lean}`σ'` on {lean}`Y'` and {lean}`σ` on {lean}`Y`,
then the inertia group of {lean}`f y` for {lean}`σ` is the inertia group of {lean}`y` for
{lean}`σ'`. -/
theorem inertia_apply_of_mono {Y' : Scheme.{u}} (σ' : G →* Aut Y') (f : Y' ⟶ Y) [Mono f]
    (hf : ∀ g : G, (σ' g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (y : Y') :
    inertia σ (f y) = inertia σ' y := by
  ext g
  rw [← comp_eq_self_iff_mem_inertia_of_residueField σ f y, mem_inertia, ← cancel_mono f]
  simp only [Category.assoc, hf]

/-- *The fixed locus of an element.* A point $`y` lies in the image of the scheme-theoretic
equalizer of {lean}`σ g` and the identity exactly when {lean}`g` lies in its inertia group, that is,
when {lean}`g` fixes the canonical point $`\operatorname{Spec} \kappa(y) \longrightarrow Y`. -/
theorem range_equalizer_ι (g : G) :
    Set.range (Limits.equalizer.ι (σ g).asIso.hom (𝟙 Y)) = {y | g ∈ inertia σ y} := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact (comp_eq_self_iff_mem_inertia_of_residueField σ _ z).mp
      (by rw [Category.assoc, Limits.equalizer.condition, Category.comp_id])
  · refine ⟨Limits.equalizer.lift (Y.fromSpecResidueField y)
      (((mem_inertia σ).mp hy).trans (Category.comp_id _).symm) (closedPoint _), ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (by rw [Limits.equalizer.lift_ι]; exact Scheme.fromSpecResidueField_apply y _)

/-- The residue field automorphism underlying {forward}`residueAction`. -/
private noncomputable def residueIso {y : Y} {g : G} (hg : g ∈ decomposition σ y) :
    Y.residueField y ≅ Y.residueField y :=
  (Y.residueFieldCongr ((mem_decomposition σ).mp (inv_mem hg))).symm ≪≫
    asIso ((σ g⁻¹).asIso.hom.residueFieldMap y)

private lemma SpecMap_residueIso_fromSpecResidueField {y : Y} {g : G}
    (hg : g ∈ decomposition σ y) :
    Spec.map (residueIso σ hg).hom ≫ Y.fromSpecResidueField y =
      Y.fromSpecResidueField y ≫ (σ g⁻¹).asIso.hom := by
  rw [residueIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Scheme.Hom.SpecMap_residueFieldCongr_inv_residueFieldMap_fromSpecResidueField]

/-- The *action of the decomposition group on the residue field* $`\kappa(y)`: an element $`g` acts
by the residue field map of $`g^{-1}` at {lean}`y`, which makes this a left action. It is
characterized by {forward}`SpecMap_residueAction_fromSpecResidueField`, and its kernel is the
inertia group ({forward}`ker_residueAction`). -/
noncomputable def residueAction (y : Y) : decomposition σ y →* Aut (Y.residueField y) where
  toFun g := .of (residueIso σ g.property)
  map_one' := by
    ext1
    refine Iso.ext (Scheme.eq_of_SpecMap_comp_fromSpecResidueField ?_)
    simp [SpecMap_residueIso_fromSpecResidueField]
  map_mul' g h := by
    ext1
    refine Iso.ext (Scheme.eq_of_SpecMap_comp_fromSpecResidueField ?_)
    simp [SpecMap_residueIso_fromSpecResidueField]

/-- The automorphism of $`\kappa(y)` induced by {lean}`g` is the residue field map of $`g^{-1}`: on
spectra, it is compatible with the canonical morphism
$`\operatorname{Spec} \kappa(y) \longrightarrow Y` and the action of $`g^{-1}` on {lean}`Y`. -/
@[reassoc (attr := simp)]
theorem SpecMap_residueAction_fromSpecResidueField (y : Y) (g : decomposition σ y) :
    Spec.map (residueAction σ y g).asIso.hom ≫ Y.fromSpecResidueField y =
      Y.fromSpecResidueField y ≫ (σ (g : G)⁻¹).asIso.hom :=
  SpecMap_residueIso_fromSpecResidueField σ g.property

/-- The underlying ring homomorphism of {lean}`residueAction σ y g` is the residue field map of
{lean}`σ g⁻¹`, with its source $`\kappa(\sigma g^{-1} y)` identified with $`\kappa(y)`. -/
theorem residueAction_asIso_hom (y : Y) (g : decomposition σ y) :
    (residueAction σ y g).asIso.hom =
      (Y.residueFieldCongr ((mem_decomposition σ).mp (inv_mem g.property))).inv ≫
        (σ (g : G)⁻¹).asIso.hom.residueFieldMap y :=
  Scheme.eq_of_SpecMap_comp_fromSpecResidueField (by
    rw [SpecMap_residueAction_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldCongr_inv_residueFieldMap_fromSpecResidueField])

/-- The inertia group is the kernel of the action of the decomposition group on the residue
field. -/
theorem ker_residueAction (y : Y) :
    (residueAction σ y).ker = (inertia σ y).subgroupOf (decomposition σ y) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← inv_mem_iff, mem_inertia,
    ← SpecMap_residueAction_fromSpecResidueField, Aut.ext_iff, Aut.one_asIso]
  refine ⟨fun h ↦ by rw [h, Iso.refl_hom, Spec.map_id, Category.id_comp], fun h ↦ ?_⟩
  exact Iso.ext (Scheme.eq_of_SpecMap_comp_fromSpecResidueField
    (by rw [h, Iso.refl_hom, Spec.map_id, Category.id_comp]))

/-- The inertia group is normal in the decomposition group. -/
instance normal_inertia_subgroupOf (y : Y) :
    ((inertia σ y).subgroupOf (decomposition σ y)).Normal :=
  ker_residueAction σ y ▸ (residueAction σ y).normal_ker

/-- Evaluation of global functions at {lean}`y` is equivariant for the decomposition group acting on
$`\Gamma(Y, \top)` by $`g \cdot a = (\sigma(g^{-1}))^*(a)` and on $`\kappa(y)` through
{name}`residueAction`. -/
theorem residueAction_Γevaluation (y : Y) (g : decomposition σ y) (a : Γ(Y, ⊤)) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (residueAction σ y g).asIso.hom (Y.Γevaluation y a) = Y.Γevaluation y ((g : G) • a) := by
  rw [residueAction_asIso_hom, Scheme.Hom.residueFieldCongr_inv_residueFieldMap_Γevaluation,
    Scheme.globalSectionsMulSemiringAction_smul_def]

/-- If an element {lean}`g` of the decomposition group of {lean}`y` acts by an automorphism over a
scheme {lean}`X`, for instance if {lean}`G` acts by automorphisms over {lean}`X`, then its action on
$`\kappa(y)` fixes the residue field of the image of {lean}`y` in {lean}`X`. -/
@[reassoc]
theorem residueFieldMap_comp_residueAction {X : Scheme.{u}} (π : Y ⟶ X) (y : Y)
    (g : decomposition σ y) (hπ : (σ (g : G)).asIso.hom ≫ π = π) :
    π.residueFieldMap y ≫ (residueAction σ y g).asIso.hom = π.residueFieldMap y := by
  have hπ' : (σ (g : G)⁻¹).asIso.hom ≫ π = π := by
    rw [map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.inv_comp_eq, hπ]
  apply Spec.map_injective
  rw [← cancel_mono (X.fromSpecResidueField (π y)), Spec.map_comp, Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    SpecMap_residueAction_fromSpecResidueField_assoc, hπ']

section Quotient

variable {X : Scheme.{u}} (π : Y ⟶ X)

/-- *Automorphisms of the residue extension come from the decomposition group.* Suppose that any two
points of {lean}`Y` with values in a field and the same image in {lean}`X` differ by the action of
an element of {lean}`G`, as for the projection to the quotient by a finite group
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic")}`TauCeti.InvariantQuotient.exists_comp_eq_of_comp_projection_eq`).
Then every automorphism of $`\kappa(y)` fixing the residue field of the image of {lean}`y` in
{lean}`X` is induced by an element of the decomposition group of {lean}`y`. -/
theorem exists_residueAction_eq
    (horb : ∀ {K : Type u} [Field K] {x₁ x₂ : Spec (.of K) ⟶ Y}, x₁ ≫ π = x₂ ≫ π →
      ∃ g : G, x₁ ≫ (σ g).asIso.hom = x₂)
    (y : Y) (τ : Aut (Y.residueField y))
    (hτ : π.residueFieldMap y ≫ τ.asIso.hom = π.residueFieldMap y) :
    ∃ g : decomposition σ y, residueAction σ y g = τ := by
  -- The point `Spec κ(y) ⟶ Y` and its twist by `τ` have the same image in `X`.
  have h : Y.fromSpecResidueField y ≫ π =
      (Spec.map τ.asIso.hom ≫ Y.fromSpecResidueField y) ≫ π := by
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc, hτ]
  obtain ⟨g, hg⟩ := horb (K := Y.residueField y) h
  -- `horb` is stated for spectra `Spec (.of K)`; restate `hg` for `Spec κ(y)`, which is the same
  -- scheme since `CommRingCat.of κ(y)` is `κ(y)` by structure eta.
  replace hg : Y.fromSpecResidueField y ≫ (σ g).asIso.hom =
      Spec.map τ.asIso.hom ≫ Y.fromSpecResidueField y := hg
  have hgy : g⁻¹ ∈ decomposition σ y := by
    obtain ⟨s⟩ : Nonempty (Spec (Y.residueField y)) := inferInstance
    have := congr(($hg) s)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply,
      Scheme.fromSpecResidueField_apply] at this
    exact inv_mem ((mem_decomposition σ).mpr this)
  refine ⟨⟨g⁻¹, hgy⟩, Aut.ext (Iso.ext (Scheme.eq_of_SpecMap_comp_fromSpecResidueField ?_))⟩
  rw [SpecMap_residueAction_fromSpecResidueField, inv_inv, hg]

/-- The *action of the decomposition group on the residue extension*. If {lean}`G` acts by
automorphisms over {lean}`X`, the decomposition group of {lean}`y` acts on $`\kappa(y)` by
automorphisms over the residue field of the image of {lean}`y` in {lean}`X`, of which $`\kappa(y)`
is an algebra through the residue field map of {lean}`π`. This is {lean}`residueAction σ y`
({forward}`residueAlgAction_apply`). -/
noncomputable def residueAlgAction (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π) (y : Y) :
    letI := (π.residueFieldMap y).hom.toAlgebra
    decomposition σ y →* (Y.residueField y ≃ₐ[X.residueField (π y)] Y.residueField y) :=
  letI := (π.residueFieldMap y).hom.toAlgebra
  { toFun g := AlgEquiv.ofCommutes (e := (residueAction σ y g).asIso.commRingCatIsoToRingEquiv)
      fun a ↦ congr(($(residueFieldMap_comp_residueAction σ π y g (hπ g))).hom a)
    map_one' := by ext; simp [Iso.commRingCatIsoToRingEquiv]
    map_mul' g h := by ext; simp [Iso.commRingCatIsoToRingEquiv] }

/-- An element of the decomposition group acts on the residue extension through
{name}`residueAction`. -/
@[simp]
theorem residueAlgAction_apply (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π) (y : Y)
    (g : decomposition σ y) (a : Y.residueField y) :
    residueAlgAction σ π hπ y g a = (residueAction σ y g).asIso.hom a :=
  (rfl)

/-- The inertia group is the kernel of the action of the decomposition group on the residue
extension. -/
theorem ker_residueAlgAction (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π) (y : Y) :
    (residueAlgAction σ π hπ y).ker = (inertia σ y).subgroupOf (decomposition σ y) := by
  rw [← ker_residueAction]
  ext g
  simp [MonoidHom.mem_ker, AlgEquiv.ext_iff, Aut.ext_iff, Iso.ext_iff, CommRingCat.hom_ext_iff,
    RingHom.ext_iff]

/-- *The decomposition group surjects onto the automorphisms of the residue extension*, when
{lean}`G` acts by automorphisms over {lean}`X` and any two points of {lean}`Y` with values in a
field and the same image in {lean}`X` differ by the action of an element of {lean}`G`. -/
theorem residueAlgAction_surjective (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π)
    (horb : ∀ {K : Type u} [Field K] {x₁ x₂ : Spec (.of K) ⟶ Y}, x₁ ≫ π = x₂ ≫ π →
      ∃ g : G, x₁ ≫ (σ g).asIso.hom = x₂)
    (y : Y) : Function.Surjective (residueAlgAction σ π hπ y) := by
  let := (π.residueFieldMap y).hom.toAlgebra
  intro τ
  obtain ⟨g, hg⟩ := exists_residueAction_eq σ π horb y (.of τ.toRingEquiv.toCommRingCatIso)
    (by ext a; exact τ.commutes a)
  exact ⟨g, AlgEquiv.ext fun a ↦ by rw [residueAlgAction_apply, hg]; rfl⟩

/-- *The decomposition group modulo the inertia group is the automorphism group of the residue
extension*, when {lean}`G` acts by automorphisms over {lean}`X` and any two points of {lean}`Y` with
values in a field and the same image in {lean}`X` differ by the action of an element of {lean}`G`.
-/
noncomputable def decompositionQuotientInertiaEquiv (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π)
    (horb : ∀ {K : Type u} [Field K] {x₁ x₂ : Spec (.of K) ⟶ Y}, x₁ ≫ π = x₂ ≫ π →
      ∃ g : G, x₁ ≫ (σ g).asIso.hom = x₂)
    (y : Y) :
    letI := (π.residueFieldMap y).hom.toAlgebra
    decomposition σ y ⧸ (inertia σ y).subgroupOf (decomposition σ y) ≃*
      (Y.residueField y ≃ₐ[X.residueField (π y)] Y.residueField y) :=
  QuotientGroup.liftEquiv _ (residueAlgAction_surjective σ π hπ horb y)
    (ker_residueAlgAction σ π hπ y).symm

/-- The isomorphism {name}`decompositionQuotientInertiaEquiv` sends the class of {lean}`g` to the
action of {lean}`g` on the residue extension. -/
@[simp]
theorem decompositionQuotientInertiaEquiv_mk (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π)
    (horb : ∀ {K : Type u} [Field K] {x₁ x₂ : Spec (.of K) ⟶ Y}, x₁ ≫ π = x₂ ≫ π →
      ∃ g : G, x₁ ≫ (σ g).asIso.hom = x₂)
    (y : Y) (g : decomposition σ y) :
    decompositionQuotientInertiaEquiv σ π hπ horb y g = residueAlgAction σ π hπ y g := by
  rw [decompositionQuotientInertiaEquiv, QuotientGroup.liftEquiv_mk]

end Quotient

section Affine

open AffineInvariantQuotient

variable (A : Type u) (G) [CommRing A] [MulSemiringAction G A]

/-- For a group acting on a commutative ring {lean}`A`, the decomposition group of a prime ideal
$`\mathfrak{p}` of {lean}`A`, as a point of $`\operatorname{Spec} A`, is the stabilizer of
$`\mathfrak{p}`. -/
@[simp]
theorem decomposition_specAction (P : Spec (.of A)) :
    decomposition (specAction A G) P = MulAction.stabilizer G P.asIdeal := by
  ext g
  -- `P` as a prime ideal, on which `G` acts
  let Q : PrimeSpectrum A := P
  have e : (specAction A G g).asIso.hom P = g • Q := specAction_apply A G g Q
  refine (mem_decomposition _).trans ⟨fun h ↦ ?_, fun h ↦ e.trans (PrimeSpectrum.ext ?_)⟩
  · exact (PrimeSpectrum.asIdeal_smul g Q).symm.trans
      (congrArg PrimeSpectrum.asIdeal (e.symm.trans h))
  · exact (PrimeSpectrum.asIdeal_smul g Q).trans h

/-- For a group acting on a commutative ring {lean}`A`, the inertia group of a prime ideal
$`\mathfrak{p}` of {lean}`A`, as a point of $`\operatorname{Spec} A`, is Mathlib's inertia group
$`\operatorname{inertia}(G, \mathfrak{p})` ({name}`Ideal.inertia`) of elements acting trivially on
$`A / \mathfrak{p}`. -/
@[simp]
theorem inertia_specAction (P : Spec (.of A)) :
    inertia (specAction A G) P = P.asIdeal.inertia G := by
  ext g
  refine (mem_inertia _).trans ?_
  simp only [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    specAction_asIso_hom, specComap_def, ← Spec.map_comp, Spec.map_inj, ← Category.assoc,
    cancel_mono, CommRingCat.hom_ext_iff, RingHom.ext_iff, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply, MulSemiringAction.toRingHom_apply]
  -- both sides say that `g⁻¹` acts trivially on `A` modulo `𝔭`
  rw [← inv_mem_iff, Ideal.mem_inertia]
  have : P.asIdeal.IsPrime := PrimeSpectrum.isPrime P
  refine forall_congr' fun a ↦ ?_
  rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]

end Affine

section GlobalSections

/-- The decomposition group of {lean}`y` stabilizes the prime ideal of global functions vanishing at
{lean}`y`. -/
theorem decomposition_le_stabilizer (y : Y) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    decomposition σ y ≤ MulAction.stabilizer G (Y.toSpecΓ y).asIdeal := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  intro g hg
  rw [MulAction.mem_stabilizer_iff, ← Scheme.toSpecΓ_apply_asIdeal_eq_smul,
    (mem_decomposition σ).mp hg]

/-- When {lean}`Y.toSpecΓ` is a monomorphism (in particular on a quasi-affine scheme), the
decomposition group of {lean}`y` is the stabilizer of the prime ideal of global functions vanishing
at {lean}`y`. -/
theorem decomposition_eq_stabilizer [Mono Y.toSpecΓ] (y : Y) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    decomposition σ y = MulAction.stabilizer G (Y.toSpecΓ y).asIdeal := by
  refine le_antisymm (decomposition_le_stabilizer σ y) fun g hg ↦ (mem_decomposition σ).mpr ?_
  -- A point of `Y` is determined by its image in `Spec Γ(Y, ⊤)`.
  exact Y.toSpecΓ.injective
    (PrimeSpectrum.ext ((Scheme.toSpecΓ_apply_asIdeal_eq_smul σ g y).trans hg))

/-- The inertia group of {lean}`y` acts trivially modulo the prime ideal of global functions
vanishing at {lean}`y`. -/
theorem inertia_le_ideal_inertia (y : Y) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    inertia σ y ≤ (Y.toSpecΓ y).asIdeal.inertia G := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  rw [← inertia_specAction G Γ(Y, ⊤) (Y.toSpecΓ y)]
  intro g hg
  rw [← comp_eq_self_iff_mem_inertia_of_residueField _ Y.toSpecΓ y, Category.assoc,
    ← Scheme.toSpecΓ_equivariant, ← Category.assoc, (mem_inertia σ).mp hg]

/-- When {lean}`Y.toSpecΓ` is a monomorphism (in particular on a quasi-affine scheme), the inertia
group of {lean}`y` is the inertia group of the prime ideal of global functions vanishing at
{lean}`y`: the elements acting trivially modulo this prime. -/
theorem inertia_eq_ideal_inertia [Mono Y.toSpecΓ] (y : Y) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    inertia σ y = (Y.toSpecΓ y).asIdeal.inertia G := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  rw [← inertia_specAction G Γ(Y, ⊤) (Y.toSpecΓ y)]
  exact (inertia_apply_of_mono _ σ Y.toSpecΓ (Scheme.toSpecΓ_equivariant σ) y).symm

end GlobalSections

end TauCeti.SchemeInertia
