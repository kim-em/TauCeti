/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Cover
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Fiberwise
public import TauCeti.Topology.VectorBundle.Thom.QuotientCovering.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation double cover as a quotient by $`\mathbb{Z}^x`

Let $`E \to B` be a real vector bundle with model fibre $`F`, and let $`\iota` have cardinality the
rank of $`E`. The units $`\mathbb{Z}^\times = \{1, -1\}` act on the orientation double cover $`B'`
of $`E`, with $`-1` reversing the orientation and fixing the base point, so that $`-1` acts by the
deck involution ({forward}`TauCeti.VectorBundleOrientationCover.neg_one_smul_eq_deck`), a continuous
action since the deck involution is continuous. The projection $`B' \to B` is then the quotient map
of this action in the strong sense of Mathlib's {name}`IsQuotientCoveringMap`: its fibres are the
orbits, and every point has a neighbourhood disjoint from its image under the deck involution,
namely its sheet in a trivialization
({forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_proj`). The map of orientation
double covers induced by a fibrewise isomorphism of bundles
({name}`TauCeti.VectorBundleOrientationCover.map`) commutes with the deck involutions, so it is
equivariant for these actions ({forward}`TauCeti.VectorBundleOrientationCover.map_units_smul`).

Pull $`E` back to $`B'`. A point of the total space $`E'` of the pullback is a point $`p` of the
cover and a vector of the fibre of $`E` over the base point of $`p`; since the action fixes base
points, $`\mathbb{Z}^x` acts on $`E'` by acting on $`p` and keeping the vector
({forward}`TauCeti.VectorBundleOrientationCover.pullbackMulAction`). This action covers the action
on $`B'` and fixes the image of each point in the total space of $`E`, so the canonical map
$`E' \to E` is again the quotient map of a free action of $`\mathbb{Z}^x`
({forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_lift`), by the general
statement for pullbacks of quotient covering maps
({name}`Bundle.Pullback.isQuotientCoveringMap_lift`), in the form of
{name}`Bundle.Pullback.totalSpaceMulAction_isQuotientCoveringMap_lift`. This map preserves vectors,
so the preimage of the nonzero vectors $`E_0` of $`E` is the set of nonzero vectors $`E'_0` of $`E'`
({name}`TauCeti.preimage_pullbackLift_zeroSectionCompl`). So the Thom pair $`(E', E'_0)` of the
pulled-back bundle is a double cover of the Thom pair $`(E, E_0)` of $`E`, as the quotient of a free
action of $`\mathbb{Z}^x` preserving $`E'_0`. In the form of a quotient of topological pairs:
$`\mathbb{Z}^x` acts on both spaces of the Thom pair $`(E', E'_0)`
({forward}`TauCeti.VectorBundleOrientationCover.thomPairFstMulAction`,
{forward}`TauCeti.VectorBundleOrientationCover.thomPairSndMulAction`), continuously
({forward}`TauCeti.VectorBundleOrientationCover.thomPairFstMulAction_continuousConstSMul`,
{forward}`TauCeti.VectorBundleOrientationCover.thomPairSndMulAction_continuousConstSMul`), the
embedding $`E'_0 \to E'` and the projection $`E' \to B'` commute with the actions
({forward}`TauCeti.VectorBundleOrientationCover.thomPair_map_smul`,
{forward}`TauCeti.VectorBundleOrientationCover.thomPairProj_smul`), and both maps underlying the map
of Thom pairs $`(E', E'_0) \longrightarrow (E, E_0)` ({name}`TauCeti.pullbackThomPairMap`) are
quotient covering maps
({forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_pullbackThomPairMap_fst` and
{forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_pullbackThomPairMap_snd`, the
second by restricting the first, {name}`IsQuotientCoveringMap.restrict`). These are the hypotheses
under which the relative chains of $`(E', E'_0)`, as a complex of representations of
$`\mathbb{Z}^x`, compute the homology of $`(E, E_0)` with coefficients in the local system
associated to any representation
({name (scope := "TauCeti.AlgebraicTopology.Singular.Twisted.QuotientCovering")}`TopPair.twistedHomologyIsoHomologyCoinvariantsTensorObj`).
As in {name}`TauCeti.pullbackThomPairMap`, the zeros of the fibres of the pull-back are read through
{name}`TauCeti.pullbackFiberZero`, so that the Thom pair $`(E', E'_0)` here is the source of that
map.

The pulled-back bundle carries the tautological orientation
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Tautological")}`TauCeti.VectorBundleOrientationCover.tautologicalOrientation`),
which the action of $`-1` reverses. This is the shape in which a non-orientable bundle is handled
through its orientation cover: with coefficients in which $`2` is invertible, the homology of the
pair $`(E, E_0)` is the part of the homology of $`(E', E'_0)` fixed by $`\mathbb{Z}^x`, by the
transfer of a finite quotient covering.

## Main results

* {forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_proj`: the orientation double
  cover is the quotient of a free action of $`\mathbb{Z}^x` by deck transformations.
* {forward}`TauCeti.VectorBundleOrientationCover.map_units_smul`: the map of orientation double
  covers induced by a fibrewise isomorphism is equivariant.
* {name}`Bundle.Pullback.isQuotientCoveringMap_lift` (in
  {module}`TauCeti.Topology.FiberBundle.Pullback`): the pullback of a quotient covering map along
  the projection of a bundle is a quotient covering map.
* {forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_lift`: the total space of the
  bundle pulled back to the orientation double cover is the quotient of the free action of
  $`\mathbb{Z}^x` lifted from the cover.
* {name}`TauCeti.preimage_pullbackLift_zeroSectionCompl` (in
  {module}`TauCeti.Topology.VectorBundle.EulerClass`): the canonical map of a pullback bundle sends
  exactly the nonzero vectors to nonzero vectors.
* {forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_pullbackThomPairMap_fst`,
  {forward}`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_pullbackThomPairMap_snd`: the
  Thom pair of the pulled-back bundle is the quotient of a free action of $`\mathbb{Z}^x` on both of
  its spaces, over the Thom pair of the original bundle.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §1.3 (covering spaces as
  quotients of covering space actions) and §3.H (the orientation double cover of a bundle).
* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §12.
-/

public section

open Bundle Module Set Topology

universe u

namespace TauCeti

namespace VectorBundleOrientationCover

variable {B : Type*} {F : Type*} {E : B → Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] {ι : Type*}

/-- The units $`\mathbb{Z}^\times = \{1, -1\}` act on the orientation double cover: a unit $`u`
multiplies the orientation of the fibre by the sign $`u`, fixing the base point, so that $`-1`
reverses it. -/
instance : MulAction ℤˣ (VectorBundleOrientationCover F E ι) where
  smul u p := ⟨p.proj, Units.map (Int.castRingHom ℝ : ℤ →* ℝ) u • p.orientation⟩
  one_smul p := congrArg (mk p.proj) (by rw [map_one, one_smul])
  -- The orientation of `v • p` is `v • p.orientation`, by definition of the action.
  mul_smul u v p := congrArg (mk p.proj) (by rw [map_mul, mul_smul]; rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- A unit {lean}`u` keeps the base point of a point of the orientation double cover and multiplies
its orientation by the sign {lean}`u`. -/
theorem smul_def (u : ℤˣ) (p : VectorBundleOrientationCover F E ι) :
    u • p = ⟨p.proj, Units.map (Int.castRingHom ℝ : ℤ →* ℝ) u • p.orientation⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- The action of $`\mathbb{Z}^x` on the orientation double cover fixes the base point. -/
@[simp]
theorem proj_smul (u : ℤˣ) (p : VectorBundleOrientationCover F E ι) : (u • p).proj = p.proj :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] in
/-- A unit {lean}`u` multiplies the orientation of each point of the orientation double cover by the
sign {lean}`u`. -/
@[simp]
theorem orientation_smul (u : ℤˣ) (p : VectorBundleOrientationCover F E ι) :
    (proj_smul u p) ▸ (u • p).orientation =
      Units.map (Int.castRingHom ℝ : ℤ →* ℝ) u • p.orientation :=
  (rfl)

variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The unit $`-1` acts on the orientation double cover by the deck involution. -/
theorem neg_one_smul_eq_deck (p : VectorBundleOrientationCover F E ι) : (-1 : ℤˣ) • p = deck p := by
  rw [smul_def, deck_apply]
  refine congrArg (mk p.proj) (Module.Ray.units_smul_of_neg _ ?_ _)
  simp

/-- The action of $`\mathbb{Z}^x` on the orientation double cover is continuous: $`-1` acts by the
deck involution. -/
instance : ContinuousConstSMul ℤˣ (VectorBundleOrientationCover F E ι) where
  continuous_const_smul u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp_rw [one_smul]
      exact continuous_id
    · simp_rw [neg_one_smul_eq_deck]
      exact (deck (F := F) (E := E) (ι := ι)).continuous

/-- *The orientation double cover is the quotient by its deck transformations.* If {lean}`ι` has
cardinality the rank of the bundle, the projection of the orientation double cover is the quotient
map of the action of $`\mathbb{Z}^x`, whose element $`-1` acts by the deck involution: the fibres of
the projection are the orbits, and every point has a neighbourhood disjoint from its image under the
deck involution. -/
theorem isQuotientCoveringMap_proj [Fintype ι] [FiniteDimensional ℝ F]
    (hι : Fintype.card ι = finrank ℝ F) :
    IsQuotientCoveringMap (proj : VectorBundleOrientationCover F E ι → B) ℤˣ := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ ℤˣ).2
    ⟨isCoveringMap_proj hι, surjective_proj hι, inferInstance,
      isCancelSMul_iff_eq_one_of_smul_eq.2 fun u p h ↦ ?_, fun {p q} ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · -- The unit `-1` acts by the deck involution, which fixes no point.
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · exact absurd ((neg_one_smul_eq_deck p).symm.trans h) (deck_ne_self p)
  · rcases eq_or_eq_deck hι h with rfl | rfl
    exacts [⟨1, one_smul ℤˣ _⟩, ⟨-1, neg_one_smul_eq_deck _⟩]
  · rintro ⟨u, rfl⟩
    exact proj_smul u q

section Map

variable {B' : Type*} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [Fintype ι] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')} (hι : Fintype.card ι = finrank ℝ F')
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

/-- The map of orientation double covers induced by a fibrewise isomorphism is equivariant for the
actions of $`\mathbb{Z}^x`: it commutes with the deck involutions ({name}`map_deck`). -/
@[simp]
theorem map_units_smul (u : ℤˣ) (p : VectorBundleOrientationCover F' E' ι) :
    map hι hφ (u • p) = u • map hι hφ p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_smul_eq_deck, neg_one_smul_eq_deck, map_deck]

end Map

/-- The units $`\mathbb{Z}^x` act on the total space of the bundle pulled back to the orientation
double cover through their action on the cover, keeping the vector: the fibre over $`u \cdot p` is
the fibre over $`p`, since both are the fibre of the original bundle over the base point of $`p`.

This is not a global instance: when the fibres are additive groups, the total space already carries
the fibrewise action
{name (scope := "TauCeti.Algebra.Group.Action.TotalSpace")}`Bundle.TotalSpace.instMulAction` of
$`\mathbb{Z}^x` by $`v \mapsto \pm v`, which keeps the base point instead. The statements below use
this action as a local instance. It is the action {name}`Bundle.Pullback.totalSpaceMulAction` of the
invariant projection. -/
abbrev pullbackMulAction :
    MulAction ℤˣ (TotalSpace F ((projection : VectorBundleOrientationCover F E ι → B) *ᵖ E)) :=
  Pullback.totalSpaceMulAction proj_smul

attribute [local instance] pullbackMulAction

-- Not a simp lemma: simp proves it with `Bundle.Pullback.totalSpaceMulAction_proj_smul`.
/-- The action {name}`pullbackMulAction` of $`\mathbb{Z}^x` on the total space of the pulled-back
bundle covers its action on the orientation double cover. -/
theorem proj_smul_totalSpace (u : ℤˣ)
    (z : TotalSpace F ((projection : VectorBundleOrientationCover F E ι → B) *ᵖ E)) :
    (u • z).proj = u • z.proj :=
  Pullback.totalSpaceMulAction_proj_smul proj_smul u z

-- Not a simp lemma: simplifying the coercion of the bundled projection rewrites the left-hand
-- side, as for `TauCeti.VectorBundleOrientationCover.tautologicalOrientation_apply`.
/-- The action {name}`pullbackMulAction` of $`\mathbb{Z}^x` on the total space of the pulled-back
bundle fixes the image of each point in the total space of the original bundle. -/
theorem lift_smul (u : ℤˣ)
    (z : TotalSpace F ((projection : VectorBundleOrientationCover F E ι → B) *ᵖ E)) :
    Pullback.lift (projection : VectorBundleOrientationCover F E ι → B) (u • z) =
      Pullback.lift (projection : VectorBundleOrientationCover F E ι → B) z :=
  Pullback.totalSpaceMulAction_lift_smul proj_smul u z

/-- *The pulled-back total space is a double cover of the original one.* If {lean}`ι` has
cardinality the rank of the bundle, the canonical map from the total space of the bundle pulled back
to its orientation double cover to the total space of the bundle is the quotient map of the action
{name}`pullbackMulAction` of $`\mathbb{Z}^x` lifted from the cover. By
{name}`TauCeti.preimage_pullbackLift_zeroSectionCompl`, the preimage of the nonzero vectors is the
set of nonzero vectors of the pulled-back bundle. -/
theorem isQuotientCoveringMap_lift [Fintype ι] [FiniteDimensional ℝ F]
    (hι : Fintype.card ι = finrank ℝ F) :
    IsQuotientCoveringMap (Pullback.lift (projection : VectorBundleOrientationCover F E ι → B) :
      TotalSpace F ((projection : VectorBundleOrientationCover F E ι → B) *ᵖ E) →
        TotalSpace F E) ℤˣ :=
  Pullback.totalSpaceMulAction_isQuotientCoveringMap_lift (isQuotientCoveringMap_proj hι)
    (FiberBundle.continuous_proj F E)

section ThomPair

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type}

-- The zeros of the fibres of the pull-back are read as in `TauCeti.pullbackThomPairMap`, so that
-- the Thom pair of the pull-back below is the source of that map.
attribute [local instance] pullbackFiberZero

/-- The action {name}`pullbackMulAction` of $`\mathbb{Z}^x`, on the total space of the Thom pair
$`(E', E'_0)` of the bundle pulled back to the orientation double cover.

Like {name}`pullbackMulAction`, it is not a global instance; the statements below use it as a local
instance. -/
abbrev thomPairFstMulAction :
    MulAction ℤˣ (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  pullbackThomPairFstMulAction F E projection ℤˣ

/-- The action {name}`pullbackMulAction` of $`\mathbb{Z}^x` keeps the vector, so it preserves the
nonzero vectors $`E'_0` of the bundle pulled back to the orientation double cover, the subspace of
its Thom pair: this is the restricted action ({name}`TauCeti.pullbackThomPairSndMulAction`).

Like {name}`pullbackMulAction`, it is not a global instance; the statements below use it as a local
instance. -/
abbrev thomPairSndMulAction :
    MulAction ℤˣ (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  pullbackThomPairSndMulAction (E := E) lift_smul

attribute [local instance] thomPairFstMulAction thomPairSndMulAction

/-- The action {name}`thomPairSndMulAction` of $`\mathbb{Z}^x` on the nonzero vectors $`E'_0` of the
bundle pulled back to the orientation double cover is the action {name}`pullbackMulAction` on the
underlying vectors. -/
@[simp]
theorem coe_thomPairSnd_smul (u : ℤˣ)
    (v : (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd) :
    (u • v).val = u • v.val :=
  pullbackThomPairSndMulAction_coe_smul (E := E) lift_smul u v

/-- The embedding $`E'_0 \to E'` of the Thom pair of the bundle pulled back to the orientation
double cover commutes with the actions {name}`thomPairSndMulAction` and {name}`thomPairFstMulAction`
of $`\mathbb{Z}^x`. -/
theorem thomPair_map_smul (u : ℤˣ)
    (v : (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd) :
    (thomPair F _).map (u • v) = u • (thomPair F _).map v :=
  pullbackThomPairSndMulAction_thomPair_map_smul (E := E) lift_smul u v

/-- The projection $`E' \to B'` of the bundle pulled back to the orientation double cover commutes
with the action {name}`thomPairFstMulAction` of $`\mathbb{Z}^x` on the total space of its Thom pair
and the action on the cover. -/
theorem thomPairProj_smul (u : ℤˣ)
    (v : (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst) :
    thomPairProj F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) (u • v) =
      u • thomPairProj F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) v :=
  pullbackThomPairFstMulAction_thomPairProj_smul (E := E) proj_smul_totalSpace u v

/-- The action {name}`thomPairFstMulAction` of $`\mathbb{Z}^x` on the total space of the Thom pair
of the bundle pulled back to the orientation double cover is continuous: it acts continuously on the
cover and fixes the image of each point in the total space of the original bundle.

Like {name}`thomPairFstMulAction`, it is not a global instance; statements using the action use it
as a local instance. -/
theorem thomPairFstMulAction_continuousConstSMul : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).fst :=
  haveI := Pullback.totalSpaceMulAction_continuousConstSMul (F := F) (E := E)
    (proj_smul (F := F) (E := E) (ι := ι))
  pullbackThomPairFstMulAction_continuousConstSMul

/-- The action {name}`thomPairSndMulAction` of $`\mathbb{Z}^x` on the nonzero vectors of the Thom
pair of the bundle pulled back to the orientation double cover is continuous, as on the total space.

Like {name}`thomPairSndMulAction`, it is not a global instance; statements using the action use it
as a local instance. -/
theorem thomPairSndMulAction_continuousConstSMul : ContinuousConstSMul ℤˣ
    (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)).snd :=
  haveI := Pullback.totalSpaceMulAction_continuousConstSMul (F := F) (E := E)
    (proj_smul (F := F) (E := E) (ι := ι))
  pullbackThomPairSndMulAction_continuousConstSMul (E := E) lift_smul

variable [Fintype ι] [FiniteDimensional ℝ F] (hι : Fintype.card ι = finrank ℝ F)

include hι

/-- *The Thom pair of the pulled-back bundle covers the Thom pair: total spaces.* If {lean}`ι` has
cardinality the rank of the bundle, the map of total spaces underlying the map of Thom pairs
$`(E', E'_0) \longrightarrow (E, E_0)` from the bundle pulled back to the orientation double cover
is the quotient covering map of the action {name}`thomPairFstMulAction` of $`\mathbb{Z}^x`. -/
theorem isQuotientCoveringMap_pullbackThomPairMap_fst :
    IsQuotientCoveringMap
      (TopPair.Hom.fst (pullbackThomPairMap F E (projection (F := F) (E := E) (ι := ι)))) ℤˣ :=
  TauCeti.isQuotientCoveringMap_pullbackThomPairMap_fst (E := E) (isQuotientCoveringMap_proj hι)
    proj_smul_totalSpace lift_smul

/-- *The Thom pair of the pulled-back bundle covers the Thom pair: nonzero vectors.* If {lean}`ι`
has cardinality the rank of the bundle, the map of nonzero vectors underlying the map of Thom pairs
$`(E', E'_0) \longrightarrow (E, E_0)` from the bundle pulled back to the orientation double cover
is the quotient covering map of the action {name}`thomPairSndMulAction` of $`\mathbb{Z}^x`. With
{name}`isQuotientCoveringMap_pullbackThomPairMap_fst` and {name}`thomPair_map_smul`, this presents
the Thom pair $`(E, E_0)` as the quotient of the pair $`(E', E'_0)` by a free action of
$`\mathbb{Z}^x`. -/
theorem isQuotientCoveringMap_pullbackThomPairMap_snd :
    IsQuotientCoveringMap
      (TopPair.Hom.snd (pullbackThomPairMap F E (projection (F := F) (E := E) (ι := ι)))) ℤˣ :=
  TauCeti.isQuotientCoveringMap_pullbackThomPairMap_snd (E := E) (isQuotientCoveringMap_proj hι)
    proj_smul_totalSpace lift_smul

end ThomPair

end VectorBundleOrientationCover

end TauCeti
