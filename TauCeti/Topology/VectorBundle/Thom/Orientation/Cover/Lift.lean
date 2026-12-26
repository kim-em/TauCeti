/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiberCast
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Orientation.TwistedLift
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism of a cover lifting to the orientation cover

Let $`E \to B` be a real vector bundle of rank $`r`, $`B'` its orientation double cover, whose
points are the pairs of a point of $`B` and an orientation of the fibre there, and let
$`f : X \to B` be a continuous map with a continuous lift $`s : X \to B'`, so that $`s(x)` is an
orientation of the fibre of $`E` over $`f(x)`. Equivalently, $`s` is an orientation of the pull-back
$`f^*E`. Then $`f^*E` maps to the pull-back $`E'` of $`E` to the orientation cover, by the identity
of each fibre $`E_{f x}`, read as the fibre of $`E'` over $`s(x)`
({forward}`TauCeti.VectorBundleOrientationCover.thomPairMapOfLift`). This is a map of Thom pairs
$`(f^*E, (f^*E)_0) \longrightarrow (E', E'_0)` over $`s`, and followed by the projection
$`(E', E'_0) \longrightarrow (E, E_0)` it is the canonical map of the pull-back
({forward}`TauCeti.VectorBundleOrientationCover.thomPairMapOfLift_comp_coverThomPairMap`).

Now let a group $`G` act on $`X` and on the Thom pair of $`f^*E`, compatibly with the projection and
keeping the underlying vectors of $`E`, and suppose that $`s` is equivariant for a homomorphism
$`\rho : G \to \mathbb{Z}^x`: $`s(g \cdot x) = \rho(g) \cdot s(x)`, where $`-1` reverses the
orientation. Then the map of Thom pairs over $`s` is equivariant along $`\rho`
({forward}`TauCeti.VectorBundleOrientationCover.thomPairMapOfLift_fst_smul`), so it pulls the Thom
cocycle of $`E'` which the deck involution negates
({name}`TauCeti.VectorBundleOrientationCover.exists_isSemiInvariantCocycle_isThomClass`) back to a
Thom cocycle of $`f^*E` which is semi-invariant for the character $`\chi = \rho` of $`G` with values
in $`k^x`
({forward}`TauCeti.VectorBundleOrientationCover.exists_isSemiInvariantCocycle_isThomClass_of_lift`).
If moreover $`(f^*E, (f^*E)_0) \longrightarrow (E, E_0)` and $`f : X \to B` are quotient covering
maps for $`G`, the equivariant descent of the Thom isomorphism
({name}`TauCeti.quotientTwistedHomologyThomIso`) gives, for every commutative ring $`k` and every
representation $`D` of $`G`,

$`H_{q + r}(E, E_0; L_D) \cong H_q(B; L_{D \otimes k_{\chi}})`,

where $`L_D` and $`L_{D \otimes k_{\chi}}` are the local systems associated to $`D` and
$`D \otimes k_{\chi}` through the covers $`f^*E \to E` and $`X \to B`
({forward}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_iso_twistedHomology_of_lift`,
stated for any quotient $`(Q, Q_0)` of the Thom pair of $`f^*E` and any quotient $`Z` of $`X`). No
orientation of $`E` and no hypothesis on $`2` in $`k` are needed.

The orientation double cover itself is the case $`X = B'` with $`s` the identity. Since the acting
group must lie in the universe of $`B`, there $`G` is the copy {lean}`ULift ℤˣ` of $`\mathbb{Z}^x`
and $`\rho` is {name}`MulEquiv.ulift`, so $`L_{k_{\chi}}` is the local system of the sign
representation, which is the orientation local system $`o(E)`
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Cover.SignRepresentation")}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`).
That case, the Thom isomorphism $`H_{q + r}(E, E_0; k) \cong H_q(B; o(E) \otimes k)`, is proved in
{module -checked}`TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent")}`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomology`)
and is not restated here. For the universal cover of a locally path-connected, semilocally simply
connected base, $`G = \pi_1(B)` acts by deck transformations, and since the universal cover is
simply connected its projection lifts to the orientation cover, equivariantly along the orientation
character $`w_1 : \pi_1(B) \to \mathbb{Z}^x` of $`E`
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic")}`TauCeti.VectorBundleOrientationCover.orientationCharacter`),
which records whether a deck transformation preserves or reverses the lifted orientations
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Cover.UniversalCover")}`TauCeti.VectorBundleOrientationCover.exists_lift_universalCover`,
in {module -checked}`TauCeti.Topology.VectorBundle.Orientation.Cover.UniversalCover`). Since every
local system on a path-connected such base is associated to its monodromy representation
({name (scope := "TauCeti.AlgebraicTopology.LocalCoefficient.UniversalCover")}`TauCeti.UniversalCover.associatedLocalSystemMonodromyIso`),
one can take for $`D` the monodromy of a local system $`L` on $`B`. Identifying $`L_D` with
$`\pi^*L` and $`L_{D \otimes k_{\chi}}` with $`o(E) \otimes L` would then turn this case into the
Thom isomorphism $`H_{q + r}(E, E_0; \pi^*L) \cong H_q(B; o(E) \otimes L)`. Those identifications,
and the deck action on the Thom pair of the pull-back of $`E` to the universal cover, are carried
out in {module -checked}`TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.UniversalCover`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.UniversalCover")}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology`).

## Main definitions and results

In the namespace {name}`TauCeti.VectorBundleOrientationCover`:

* {forward (full := TauCeti.VectorBundleOrientationCover.thomPairMapOfLift)}`thomPairMapOfLift`: the
  map of Thom pairs $`(f^*E, (f^*E)_0) \longrightarrow (E', E'_0)` over a lift $`s` of $`f` to the
  orientation cover.
* {forward (full := TauCeti.VectorBundleOrientationCover.thomPairMapOfLift_fst_apply)}`thomPairMapOfLift_fst_apply`:
  its value on a vector.
* {forward}`TauCeti.IsThomClass.thomPairMapOfLift`: it pulls Thom classes back to Thom classes.
* {forward (full := TauCeti.VectorBundleOrientationCover.thomPairMapOfLift_fst_smul)}`thomPairMapOfLift_fst_smul`:
  it is equivariant along $`\rho` when $`s` is.
* {forward (full := TauCeti.VectorBundleOrientationCover.exists_isSemiInvariantCocycle_isThomClass_of_lift)}`exists_isSemiInvariantCocycle_isThomClass_of_lift`:
  $`f^*E` has a Thom cocycle which is semi-invariant for the character $`\rho`.
* {forward (full := TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_iso_twistedHomology_of_lift)}`nonempty_twistedHomology_iso_twistedHomology_of_lift`:
  the Thom isomorphism $`H_{q + r}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})` for quotients
  $`(Q, Q_0)` of the Thom pair of $`f^*E` and $`Z` of $`X` by quotient covering maps for $`G`; the
  intended case is $`(Q, Q_0) = (E, E_0)` and $`Z = B`, once the caller supplies a $`G`-action under
  which the canonical maps are such maps.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism) and §12 (the orientation double cover and twisted
  coefficients).
* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory

namespace TauCeti.VectorBundleOrientationCover

universe u

variable {B : Type u} [TopologicalSpace B] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type u} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type} {X : Type u} [TopologicalSpace X] {f : C(X, B)}
  {s : C(X, VectorBundleOrientationCover F E ι)}

-- The action `thomPairFstMulAction` of `ℤˣ` on the total space of the Thom pair of the pull-back
-- of `E` to the orientation cover, `-1` acting by the lift of the deck involution, and its
-- continuity.
attribute [local instance] instMulActionUnitsIntThomPairFst
  instContinuousConstSMulUnitsIntThomPairFst

/-! ### The map of Thom pairs over a lift to the orientation cover -/

section Map

/-- The identity of the fibres of {lean}`E`, from the pull-back $`f^*E` to the pull-back of
{lean}`E` to the orientation cover over a lift {lean}`s` of {lean}`f`, is continuous on total
spaces. -/
private theorem continuous_mk_fiberCast (hs : ∀ x, (s x).proj = f x) :
    Continuous fun v : TotalSpace F ((⇑f) *ᵖ E) ↦
      TotalSpace.mk' F (E := (projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
        (s v.proj) (fiberCast (R := ℝ) (E := E) (hs v.proj).symm v.snd) := by
  refine Pullback.continuous_iff.2 ⟨s.continuous.comp (Pullback.continuous_proj F E f), ?_⟩
  -- the image in the total space of `E` keeps each vector
  convert Pullback.continuous_lift F E f using 1
  funext v
  exact mk_fiberCast (hs v.proj).symm v.snd

variable (F E) in
/-- *The map of Thom pairs over a lift to the orientation cover.* For a continuous map
$`f : X \to B` with a continuous lift $`s : X \to B'` to the orientation double cover of {lean}`E`,
the map of Thom pairs $`(f^*E, (f^*E)_0) \longrightarrow (E', E'_0)` from the pull-back of {lean}`E`
along {lean}`f` to its pull-back $`E'` to the orientation cover, which sends a vector of the fibre
$`E_{f x}` over $`x` to the same vector of the fibre $`E_{f x}` of $`E'` over $`s(x)`. -/
def thomPairMapOfLift (hs : ∀ x, (s x).proj = f x) :
    thomPair F ((⇑f) *ᵖ E) ⟶
      thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) :=
  thomPairMapOfFiberwise (g := s) (φ := fun x ↦ fiberCast (hs x).symm) (continuous_mk_fiberCast hs)

-- Not a simp lemma, as for `deckThomPairMap_fst_apply`: simplifying the coercion of the bundled
-- projection changes the implicit pull-back bundle in the right-hand side.
/-- The map of Thom pairs over a lift {lean}`s` sends a vector of the fibre $`E_{f x}` over $`x` to
the same vector, read as a vector of the fibre of $`E'` over $`s(x)`. -/
theorem thomPairMapOfLift_fst_apply (hs : ∀ x, (s x).proj = f x)
    (v : TotalSpace F ((⇑f) *ᵖ E)) :
    TopPair.Hom.fst (thomPairMapOfLift F E hs) v =
      TotalSpace.mk' F (E := (projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
        (s v.proj) (fiberCast (R := ℝ) (E := E) (hs v.proj).symm v.snd) :=
  thomPairMapOfFiberwise_fst_apply _ v

-- Not a simp lemma, as for `deckThomPairMap_fst_proj`: simplifying the coercion of the bundled
-- projection changes the implicit pull-back bundle in the left-hand side.
/-- The map of Thom pairs over a lift {lean}`s` covers {lean}`s`. -/
theorem thomPairMapOfLift_fst_proj (hs : ∀ x, (s x).proj = f x)
    (v : TotalSpace F ((⇑f) *ᵖ E)) :
    (TopPair.Hom.fst (thomPairMapOfLift F E hs) v).proj = s v.proj :=
  congrArg TotalSpace.proj (thomPairMapOfLift_fst_apply hs v)

-- Not a simp lemma, for the same reason as `thomPairMapOfLift_fst_proj`.
/-- The map of Thom pairs over a lift keeps the underlying vectors of {lean}`E`. -/
theorem lift_thomPairMapOfLift_fst (hs : ∀ x, (s x).proj = f x)
    (v : TotalSpace F ((⇑f) *ᵖ E)) :
    Pullback.lift (projection : C(VectorBundleOrientationCover F E ι, B))
        (TopPair.Hom.fst (thomPairMapOfLift F E hs) v) = Pullback.lift f v :=
  (congrArg (Pullback.lift _) (thomPairMapOfLift_fst_apply hs v)).trans
    (mk_fiberCast (hs v.proj).symm v.snd)

/-- *The map of Thom pairs over a lift pulls Thom classes back to Thom classes.* The pull-back of a
Thom class of the pull-back $`E'` of {lean}`E` to the orientation cover along the map of Thom pairs
over a lift {lean}`s` of {lean}`f` is a Thom class of $`f^*E`: the map is the identity of each fibre
$`E_{f x}`. -/
theorem _root_.TauCeti.IsThomClass.thomPairMapOfLift {C : Type*} [Category C]
    [Limits.HasCoproducts.{u} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {u : TopPair.singularCohomology
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) R k M
      (finrank ℝ F)}
    (hu : IsThomClass F _ u) (hs : ∀ x, (s x).proj = f x) :
    IsThomClass F ((⇑f) *ᵖ E) (TopPair.singularCohomologyMap (thomPairMapOfLift F E hs) _ u) :=
  hu.thomPairMapOfFiberwise (continuous_mk_fiberCast hs)

/-- Followed by the projection $`(E', E'_0) \longrightarrow (E, E_0)` of the orientation cover, the
map of Thom pairs over a lift of {lean}`f` is the canonical map
$`(f^*E, (f^*E)_0) \longrightarrow (E, E_0)` of the pull-back. -/
theorem thomPairMapOfLift_comp_coverThomPairMap (hs : ∀ x, (s x).proj = f x) :
    thomPairMapOfLift F E hs ≫ coverThomPairMap F E ι = pullbackThomPairMap F E f := by
  rw [coverThomPairMap_eq_pullbackThomPairMap]
  -- the composite is evaluated by `exact`: its source reads the zeros of the fibres of `E'`
  -- through `TauCeti.pullbackFiberZero` and the target of `thomPairMapOfLift` through the module
  -- structure, so the composition lemmas do not rewrite it
  exact TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦
    (pullbackThomPairMap_fst_apply F E projection _).trans
      ((lift_thomPairMapOfLift_fst hs v).trans (pullbackThomPairMap_fst_apply F E f v).symm))

/-- *The map of Thom pairs over an equivariant lift is equivariant.* Let {lean}`G` act on {lean}`X`
and on the total space of $`f^*E`, compatibly with the projection and so that the canonical map to
the total space of {lean}`E` is invariant. If the lift {lean}`s` satisfies
$`s(g \cdot x) = \rho(g) \cdot s(x)` for a homomorphism {lean}`ρ : G →* ℤˣ`, then so does the map of
Thom pairs over {lean}`s`, for the action of $`\mathbb{Z}^x` on the Thom pair of the orientation
cover. -/
theorem thomPairMapOfLift_fst_smul {G : Type*} [Monoid G] [MulAction G (TopCat.of X)]
    [MulAction G (thomPair F ((⇑f) *ᵖ E)).fst] (hs : ∀ x, (s x).proj = f x) (ρ : G →* ℤˣ)
    (hρ : ∀ (g : G) (x : TopCat.of X), s (g • x) = ρ g • s x)
    (hp₀ : ∀ (g : G) x,
      thomPairProj F ((⇑f) *ᵖ E) (g • x) = g • thomPairProj F ((⇑f) *ᵖ E) x)
    (hlift : ∀ (g : G) (v : (thomPair F ((⇑f) *ᵖ E)).fst),
      Pullback.lift f (g • v : TotalSpace F ((⇑f) *ᵖ E)) = Pullback.lift f v)
    (g : G) (v : (thomPair F ((⇑f) *ᵖ E)).fst) :
    TopPair.Hom.fst (thomPairMapOfLift F E hs) (g • v) =
      ρ g • TopPair.Hom.fst (thomPairMapOfLift F E hs) v := by
  -- A point of the total space of `E'` is determined by its projection to the orientation cover
  -- and its image in the total space of `E`, both of which `ℤˣ` acts on by definition
  -- (`proj_smul_totalSpace`, `lift_smul`); the points of the Thom pair are those of the total
  -- spaces only after unfolding `thomPair`, so the chains are closed by `exact`.
  refine Pullback.totalSpace_ext ?_ ?_
  · have hv : (g • v : TotalSpace F ((⇑f) *ᵖ E)).proj = g • (v : TotalSpace F ((⇑f) *ᵖ E)).proj :=
      (thomPairProj_apply F _ (g • v)).symm.trans
        ((hp₀ g v).trans (congrArg (g • ·) (thomPairProj_apply F _ v)))
    exact (thomPairMapOfLift_fst_proj hs (g • v)).trans <| (congrArg s hv).trans <|
      (hρ g _).trans <| congrArg (ρ g • ·) (thomPairMapOfLift_fst_proj hs v).symm
  · exact (lift_thomPairMapOfLift_fst hs (g • v)).trans <| (hlift g v).trans
      (lift_thomPairMapOfLift_fst hs v).symm

end Map

/-! ### A semi-invariant Thom cocycle and the Thom isomorphism -/

section ThomIsomorphism

variable [Fintype ι] [FiniteDimensional ℝ F] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type u) [CommRing k]

include hι in
/-- *A semi-invariant Thom cocycle from an equivariant lift to the orientation cover.* Let {lean}`G`
act on {lean}`X` and on the total space of $`f^*E`, compatibly with the projection and so that the
canonical map to the total space of {lean}`E` is invariant, and let the lift {lean}`s` of {lean}`f`
to the orientation cover satisfy $`s(g \cdot x) = \rho(g) \cdot s(x)` for a homomorphism
{lean}`ρ : G →* ℤˣ`. Then, for every commutative ring {lean}`k`, the Thom pair of $`f^*E` has a
relative cocycle of degree $`r` whose class is a Thom class of $`f^*E` and which is semi-invariant
for the character {lean}`ρ` with values in $`k^x`: the pull-back along the map of Thom pairs over
{lean}`s` of a Thom cocycle of the orientation cover which the deck involution negates. -/
theorem exists_isSemiInvariantCocycle_isThomClass_of_lift {G : Type u} [Monoid G]
    [MulAction G (TopCat.of X)] [MulAction G (thomPair F ((⇑f) *ᵖ E)).fst]
    [ContinuousConstSMul G (thomPair F ((⇑f) *ᵖ E)).fst] (hs : ∀ x, (s x).proj = f x)
    (ρ : G →* ℤˣ) (hρ : ∀ (g : G) (x : TopCat.of X), s (g • x) = ρ g • s x)
    (hp₀ : ∀ (g : G) x,
      thomPairProj F ((⇑f) *ᵖ E) (g • x) = g • thomPairProj F ((⇑f) *ᵖ E) x)
    (hlift : ∀ (g : G) (v : (thomPair F ((⇑f) *ᵖ E)).fst),
      Pullback.lift f (g • v : TotalSpace F ((⇑f) *ᵖ E)) = Pullback.lift f v) :
    ∃ φ : ((thomPair F ((⇑f) *ᵖ E)).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).cycles (finrank ℝ F),
      TopPair.IsSemiInvariantCocycle ((Units.map (Int.castRingHom k).toMonoidHom).comp ρ) φ ∧
      IsThomClass F ((⇑f) *ᵖ E)
        ((TopPair.singularCochainComplex _ (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
          (finrank ℝ F) φ) := by
  obtain ⟨φ, hφ, hu⟩ := exists_isSemiInvariantCocycle_isThomClass (F := F) (E := E) hι k
  -- `ℤˣ` acts on the Thom pair of the orientation cover through its copy `ULift ℤˣ`, whose sign
  -- character read along `ρ` is `ρ` with values in `kˣ`
  have hχ : (uliftIntUnitsSign k).comp (MulEquiv.ulift.symm.toMonoidHom.comp ρ) =
      (Units.map (Int.castRingHom k).toMonoidHom).comp ρ :=
    MonoidHom.ext fun g ↦ Units.ext (uliftIntUnitsSign_apply k _)
  refine ⟨HomologicalComplex.cyclesMap
    (TopPair.singularCochainComplexMap (thomPairMapOfLift F E hs)) (finrank ℝ F) φ,
    hχ ▸ hφ.cyclesMap_singularCochainComplexMap _ (MulEquiv.ulift.symm.toMonoidHom.comp ρ)
      (thomPairMapOfLift_fst_smul hs ρ hρ hp₀ hlift), ?_⟩
  -- the map of Thom pairs over `s` is a fibrewise isomorphism, so it pulls Thom classes back to
  -- Thom classes, and the class of the pulled-back cocycle is the pulled-back class
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (TopPair.singularCochainComplexMap (thomPairMapOfLift F E hs)) (finrank ℝ F)) φ
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  have hu' : IsThomClass F ((⇑f) *ᵖ E) (TopPair.singularCohomologyMap (thomPairMapOfLift F E hs)
      (finrank ℝ F) ((TopPair.singularCochainComplex _ (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ (finrank ℝ F) φ)) :=
    hu.thomPairMapOfLift hs
  exact (congrArg (IsThomClass F _) h).mp hu'

include hι in
/-- *The Thom isomorphism of a cover lifting to the orientation cover.* Let {lean}`G` act on
{lean}`X` and on the Thom pair of $`f^*E`, compatibly with its inclusion and projection and keeping
the underlying vectors of {lean}`E`, and let the lift {lean}`s` of {lean}`f` to the orientation
cover satisfy $`s(g \cdot x) = \rho(g) \cdot s(x)` for a homomorphism {lean}`ρ : G →* ℤˣ`. Let the
Thom pair of $`f^*E` map to a pair $`(Q, Q_0)` by quotient covering maps for {lean}`G` and {lean}`X`
map to a space {lean}`Z` by a quotient covering map. Then for every commutative ring {lean}`k`,
every representation {lean}`D` of {lean}`G` and every {lean}`q`,
$`H_{q + r}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})`, where $`\chi : G \to k^x` is
{lean}`ρ` with values in $`k^x` and $`L_D`, $`L_{D \otimes k_{\chi}}` are the associated local
systems. The intended case is $`(Q, Q_0) = (E, E_0)` and $`Z = B`, with the canonical maps
$`f^*E \to E` and $`f : X \to B` as the quotient maps; this theorem does not construct that case,
which requires the caller to supply a {lean}`G`-action on the Thom pair of $`f^*E` under which these
canonical maps are quotient covering maps for {lean}`G`. -/
theorem nonempty_twistedHomology_iso_twistedHomology_of_lift {G : Type u} [Group G]
    [MulAction G (TopCat.of X)] [ContinuousConstSMul G (TopCat.of X)]
    [MulAction G (thomPair F ((⇑f) *ᵖ E)).fst]
    [ContinuousConstSMul G (thomPair F ((⇑f) *ᵖ E)).fst]
    [MulAction G (thomPair F ((⇑f) *ᵖ E)).snd]
    [ContinuousConstSMul G (thomPair F ((⇑f) *ᵖ E)).snd] {P : TopPair.{u}}
    {ψ : thomPair F ((⇑f) *ᵖ E) ⟶ P} (hfst : IsQuotientCoveringMap (TopPair.Hom.fst ψ) G)
    (hsnd : IsQuotientCoveringMap (TopPair.Hom.snd ψ) G) {Z : TopCat.{u}} {p : TopCat.of X ⟶ Z}
    (hp : IsQuotientCoveringMap p G)
    (hP : ∀ (g : G) x,
      (thomPair F ((⇑f) *ᵖ E)).map (g • x) = g • (thomPair F ((⇑f) *ᵖ E)).map x)
    (hp₀ : ∀ (g : G) x,
      thomPairProj F ((⇑f) *ᵖ E) (g • x) = g • thomPairProj F ((⇑f) *ᵖ E) x)
    (hlift : ∀ (g : G) (v : (thomPair F ((⇑f) *ᵖ E)).fst),
      Pullback.lift f (g • v : TotalSpace F ((⇑f) *ᵖ E)) = Pullback.lift f v)
    (hs : ∀ x, (s x).proj = f x) (ρ : G →* ℤˣ)
    (hρ : ∀ (g : G) (x : TopCat.of X), s (g • x) = ρ g • s x) (D : Rep.{u} k G) (q : ℕ) :
    Nonempty (P.twistedHomology (hfst.associatedLocalSystem k D) (q + finrank ℝ F) ≅
      LocalCoefficientSystem.twistedHomology (hp.associatedLocalSystem k
        (D ⊗ Rep.of (Representation.ofLinearCharacter
          ((Units.map (Int.castRingHom k).toMonoidHom).comp ρ)))) q) := by
  obtain ⟨φ, hφ, hu⟩ :=
    exists_isSemiInvariantCocycle_isThomClass_of_lift hι k hs ρ hρ hp₀ hlift
  exact ⟨quotientTwistedHomologyThomIso hfst hsnd hp hP hp₀ _ hφ hu D q⟩

end ThomIsomorphism

end TauCeti.VectorBundleOrientationCover
