/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
public import TauCeti.Topology.VectorBundle.ModelFiber
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Twist
public import TauCeti.Topology.VectorBundle.Orientation.Cover.UniversalCover
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Lift
public import TauCeti.Topology.VectorBundle.Thom.QuotientCovering.LocalSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism with coefficients in an arbitrary local system

Let $`E \to B` be a real vector bundle of rank $`r` over a path-connected, locally path-connected
and semilocally simply connected base $`B`, with Thom pair $`(E, E_0)`, projection $`\pi : E \to B`
and orientation local system $`o(E)` ({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`).
For every commutative ring $`k` and every local system $`L` of $`k`-modules on $`B`, this file
proves the Thom isomorphism with local coefficients

$`H_{q + r}(E, E_0; \pi^*L) \cong H_q(B; L \otimes o(E))`

({forward}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology`).
No orientation of $`E` and no hypothesis on $`2` in $`k` is needed, $`\mathbb{Z}` included. For
constant $`L` the two sides are those of the Thom isomorphism with orientation-twisted coefficients
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent")}`TauCeti.VectorBundleOrientationCover.nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem`,
in the same namespace), which holds over every base. For an oriented bundle $`o(E)` is trivial
({name}`TauCeti.VectorBundleOrientation.signLocalSystemIso`), and the right-hand side is
$`H_q(B; L)`.

The proof descends an equivariant Thom isomorphism along the universal cover $`p : U \to B`, on
which the fundamental group $`\pi_1(B, b_0)` acts by deck transformations.

* The group $`\pi_1(B, b_0)` acts on the total space of the pull-back $`p^*E` by moving base points
  and keeping vectors ({name}`Bundle.Pullback.totalSpaceMulAction`), and the Thom pair $`(E, E_0)`
  is the quotient of the Thom pair of $`p^*E` by this free action
  ({name}`TauCeti.isQuotientCoveringMap_pullbackThomPairMap_fst`,
  {name}`TauCeti.isQuotientCoveringMap_pullbackThomPairMap_snd`).
* Since $`U` is simply connected, $`p` lifts to the orientation double cover of $`E`, equivariantly
  along the orientation character $`w_1`, a monoid homomorphism from $`\pi_1(B, b_0)` to
  $`\mathbb{Z}^\times` ({name}`TauCeti.VectorBundleOrientationCover.exists_lift_universalCover`). So
  $`p^*E` has a Thom cocycle that the deck transformations multiply by $`w_1`, and for every
  representation $`D` of $`\pi_1(B, b_0)` the equivariant Thom isomorphism descends to
  $`H_{q + r}(E, E_0; L_D) \cong H_q(B; L_{D \otimes k_{w_1}})`
  ({name}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_iso_twistedHomology_of_lift`),
  where $`L_D` and $`L_{D \otimes k_{w_1}}` are the associated local systems on $`E` and on $`B`.
* For $`D` the monodromy representation of $`L` at $`b_0`, the local system $`L_D` on $`E` is
  $`\pi^*L` ({name}`TauCeti.UniversalCover.thomPairAssociatedLocalSystemMonodromyIso`) and
  $`L_{D \otimes k_{w_1}}` is $`L \otimes o(E)`
  ({name}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemTensorOrientationCharacterIso`).

The hypotheses on $`B` are those of the universal cover. The base, the fibres, the ring and the
local system lie in one universe, as representations of $`\pi_1(B, b_0)` and their associated local
systems require. The model fibre may lie in any universe: the bundle is first read with the model
fibre $`\operatorname{ULift}(\iota \to \mathbb{R})` in the universe of $`B`
({name}`VectorBundle.exists_modelFiber_of_continuousLinearEquiv`), which changes neither its Thom
pair ({name}`TauCeti.thomPairModelFiberIso`) nor its orientation local system
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`).

## Main results

* {forward}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology`:
  $`H_{q + r}(E, E_0; \pi^*L) \cong H_q(B; L \otimes o(E))` for every local system $`L` on $`B`.

## References

* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press (2002), Section 3.H (local
  coefficient systems and modules over the group ring of $`\pi_1`).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory

namespace TauCeti.VectorBundleOrientationCover

universe u

variable {B : Type u} [TopologicalSpace B] {E : B → Type u} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] {ι : Type} [Fintype ι]
  [LocallyPathConnectedSpace B] [PathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

/-- The Thom isomorphism with local coefficients for a model fibre in the universe of the base,
which the acting group $`\pi_1(B, b_0)` and its representations require. -/
private theorem nonempty_twistedHomology_thomPair_iso_twistedHomology_aux {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hι : Fintype.card ι = finrank ℝ F) (k : Type u) [CommRing k]
    (L : LocalCoefficientSystem.{u, u, u} k (TopCat.of B)) (q : ℕ) :
    Nonempty ((thomPair F E).twistedHomology
        ((LocalCoefficientSystem.pullback (thomPairProj F E).hom).obj L) (q + finrank ℝ F) ≅
      LocalCoefficientSystem.twistedHomology (L ⊗ signLocalSystem F E k hι) q) := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨s, hs, hsg⟩ := exists_lift_universalCover (F := F) (E := E) hι b₀
  obtain ⟨o⟩ : Nonempty (Orientation ℝ (E b₀) ι) := by
    obtain ⟨e, he⟩ := surjective_proj (F := F) (E := E) hι b₀
    exact ⟨he ▸ e.orientation⟩
  let p := UniversalCover.projTopHom (X := TopCat.of B) b₀
  have hp := UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b₀
  -- The deck transformations act on the total space of the pull-back of `E` to the universal
  -- cover by moving base points and keeping vectors, and so on its Thom pair.
  have hf (g : FundamentalGroup B b₀) (x : TopCat.of (UniversalCover b₀)) : p (g • x) = p x :=
    UniversalCover.proj_smul g x
  let := Pullback.totalSpaceMulAction (F := F) (E := E) hf
  have hproj := Pullback.totalSpaceMulAction_proj_smul (F := F) (E := E) hf
  have hlift := Pullback.totalSpaceMulAction_lift_smul (F := F) (E := E) hf
  -- The ascriptions read the zeros of the fibres of the pull-back through their module structure,
  -- as in the statement of `nonempty_twistedHomology_iso_twistedHomology_of_lift`, rather than
  -- through `TauCeti.pullbackFiberZero`.
  let : MulAction (FundamentalGroup B b₀) (thomPair F ((⇑p.hom) *ᵖ E)).fst :=
    pullbackThomPairFstMulAction F E p.hom (FundamentalGroup B b₀)
  let : MulAction (FundamentalGroup B b₀) (thomPair F ((⇑p.hom) *ᵖ E)).snd :=
    pullbackThomPairSndMulAction hlift
  have : ContinuousConstSMul (FundamentalGroup B b₀) (TotalSpace F ((⇑p.hom) *ᵖ E)) :=
    Pullback.totalSpaceMulAction_continuousConstSMul (F := F) (E := E) hf
  have : ContinuousConstSMul (FundamentalGroup B b₀) (thomPair F ((⇑p.hom) *ᵖ E)).fst :=
    pullbackThomPairFstMulAction_continuousConstSMul
  have : ContinuousConstSMul (FundamentalGroup B b₀) (thomPair F ((⇑p.hom) *ᵖ E)).snd :=
    pullbackThomPairSndMulAction_continuousConstSMul hlift
  obtain ⟨e⟩ := nonempty_twistedHomology_iso_twistedHomology_of_lift hι k (f := p.hom) (s := s)
    (TauCeti.isQuotientCoveringMap_pullbackThomPairMap_fst hp hproj hlift)
    (TauCeti.isQuotientCoveringMap_pullbackThomPairMap_snd hp hproj hlift) hp
    (pullbackThomPairSndMulAction_thomPair_map_smul hlift)
    (pullbackThomPairFstMulAction_thomPairProj_smul hproj) hlift hs
    (orientationCharacter F E hι b₀) hsg
    ((LocalCoefficientSystem.monodromyFunctor k (TopCat.of B) b₀).obj L) q
  exact ⟨TopPair.twistedHomologyCoefficientIso
      (UniversalCover.thomPairAssociatedLocalSystemMonodromyIso (B := TopCat.of B) b₀ k L).symm _ ≪≫
    e ≪≫ LocalCoefficientSystem.twistedHomologyCoefficientIso
      (associatedLocalSystemTensorOrientationCharacterIso hι k o L) q⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *The Thom isomorphism with coefficients in an arbitrary local system.* Let $`E \to B` be a real
vector bundle of rank $`r` over a path-connected, locally path-connected and semilocally simply
connected base {lean}`B`, with projection $`\pi`, Thom pair $`(E, E_0)` and orientation local system
$`o(E)`, and let {lean}`k` be a commutative ring, $`\mathbb{Z}` included. For every local system
{lean}`L` of {lean}`k`-modules on {lean}`B` and every {lean}`q`,
$`H_{q + r}(E, E_0; \pi^*L) \cong H_q(B; L \otimes o(E))`. No orientation of {lean}`E` is needed,
and the model fibre may lie in any universe. -/
theorem nonempty_twistedHomology_thomPair_iso_twistedHomology
    (hι : Fintype.card ι = finrank ℝ F) (k : Type u) [CommRing k]
    (L : LocalCoefficientSystem.{u, u, u} k (TopCat.of B)) (q : ℕ) :
    Nonempty ((thomPair F E).twistedHomology
        ((LocalCoefficientSystem.pullback (thomPairProj F E).hom).obj L) (q + finrank ℝ F) ≅
      LocalCoefficientSystem.twistedHomology (L ⊗ signLocalSystem F E k hι) q) := by
  classical
  -- Read `E` with the model fibre `F' = ULift (ι → ℝ)`, which lies in the universe of `B`, with the
  -- topology on its total space induced along the identity of points.
  let e : F ≃L[ℝ] ULift.{u} (ι → ℝ) :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hι])).trans ContinuousLinearEquiv.ulift.symm
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_of_continuousLinearEquiv F (E := E) e
  have hι' : Fintype.card ι = finrank ℝ (ULift.{u} (ι → ℝ)) := hι.trans e.toLinearEquiv.finrank_eq
  obtain ⟨i⟩ := nonempty_twistedHomology_thomPair_iso_twistedHomology_aux (E := E) hι' k L q
  -- The identity of points identifies the Thom pairs, over the identity of `B`, and the orientation
  -- systems of the two readings of `E`.
  let φ := (thomPairModelFiberIso (F := F) (E := E) h_ind).inv
  have hφ : (thomPairProj (ULift.{u} (ι → ℝ)) E).hom.comp (TopPair.Hom.fst φ).hom =
      (thomPairProj F E).hom :=
    congrArg TopCat.Hom.hom (thomPairModelFiberIso_inv_fst_comp_thomPairProj h_ind)
  exact ⟨TopPair.twistedHomologyCoefficientIso
      (eqToIso (by rw [← hφ]) ≪≫
        (LocalCoefficientSystem.pullbackCompIso (TopPair.Hom.fst φ).hom
          (thomPairProj (ULift.{u} (ι → ℝ)) E).hom).app L) _ ≪≫
    asIso (TopPair.twistedHomologyMap φ _ _) ≪≫ eqToIso (by rw [e.toLinearEquiv.finrank_eq]) ≪≫
    i ≪≫ LocalCoefficientSystem.twistedHomologyCoefficientIso
      (whiskerLeftIso L (signLocalSystemIsoOfFiberwise k hι hι' (φ := fun b ↦ .refl ℝ (E b))
        (by simpa using h_ind.continuous)).symm) q⟩

end TauCeti.VectorBundleOrientationCover
