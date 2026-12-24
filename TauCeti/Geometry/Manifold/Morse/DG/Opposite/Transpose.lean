/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted complex of $`-f` is the transposed twisted complex of $`f`

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, $`X` a pseudo-gradient adapted
to $`f`, $`S` a twisting chain system on the trajectory spaces of $`X`, graded by
$`\operatorname{ind}`, and $`m = \operatorname{BC}(S)` its Barraud–Cornea cocycle over the chain
algebra $`A = C_*(\Omega_{y_0} Y; R)`. Reading $`S` backwards gives the twisting chain system
$`\operatorname{negTwistingChainSystem}(S)` on the trajectory spaces of $`-X`, graded by
$`-\operatorname{ind}` ({name}`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem`).

This file identifies the twisted complex of $`-f` built from this chain system with the cochain side
of the twisted complex of $`f`. Let $`\mathcal{F}` be a DG local system, a DG right module over
$`A`.

* *The cocycle.* The Barraud–Cornea cocycle of $`\operatorname{negTwistingChainSystem}(S)` is, entry
  by entry, the transpose $`m^T` ({name}`TauCeti.TwistingCocycle.transpose`), a twisting cocycle
  over the graded opposite $`A^{\mathrm{op}}`, carried to $`A` by the reversal of loops
  $`\operatorname{rev} : A^{\mathrm{op}} \to A` ({name}`TauCeti.loopChainOpReversal`), on the
  critical points of $`f`, which are those of $`-f`
  ({name}`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`). So the
  bijection $`\operatorname{Crit}(-f) \simeq \operatorname{Crit}(f)` identifies the two twisted
  complexes ({name}`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfEquiv`).
* *The complexes.* Hence the twisted complex
  $`\mathcal{F} \otimes \langle \operatorname{Crit}(-f), -\operatorname{ind} \rangle` of that
  cocycle is isomorphic to the twisted complex of $`m^T` with coefficients in the restriction
  $`\operatorname{rev}^* \mathcal{F}` of $`\mathcal{F}` along the reversal of loops, a DG right
  module over $`A^{\mathrm{op}}`, that is a DG left module over $`A`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedCochainComplexIso`). The
  isomorphism and its inverse are the identity on coefficients, read on the critical points of $`f`
  and of $`-f` respectively
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_hom_f)}`twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_hom_f`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_inv_f)}`twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_inv_f`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).
* *Naturality.* The isomorphism is natural in the DG local system: a morphism
  $`\varphi : \mathcal{F} \longrightarrow \mathcal{G}`, applied coefficientwise, corresponds to its
  restriction along the reversal of loops
  ({forward}`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedCochainComplexIso_hom_naturality`).

The twisted complex of the transpose with coefficients in a left module is the complex of cochains
on $`m` with values in that module
({name}`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`, and
{name (scope := "TauCeti.Algebra.Homology.DG.Twisted.HomDual")}`TauCeti.TwistingCocycle.dgRightModuleHomComplexIso`
for its Hom-complex form): its differential runs against the trajectories of $`f`, raising the Morse
index. So this is the chain-level comparison between the DG Morse chains of $`-f` with coefficients
in $`\mathcal{F}` and the DG Morse cochains of $`f` with coefficients in $`\mathcal{F}` read through
the reversal of loops, on which Poincaré duality for DG Morse homology and the Umkehr maps built
from it rest (Barraud, Damian, Humilière and Oancea, Chapter 9). The grading here is
$`-\operatorname{ind}`; the DG Morse complex of $`-f` is graded by the Morse index
$`\dim M - \operatorname{ind}` of $`-f`, which shifts the complex by $`\dim M` and is not treated
here.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedCochainComplexIso`: the
  twisted complex of $`\operatorname{negTwistingChainSystem}(S)` with coefficients in $`\mathcal{F}`
  is the transposed twisted complex of $`S` with coefficients in
  $`\operatorname{rev}^* \mathcal{F}`.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedCochainComplexIso_hom_naturality`:
  the isomorphism is natural in $`\mathcal{F}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 9.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- *The twisted complex of $`-f` is the transposed twisted complex of {lean}`f`.* For a DG local
system {lean}`𝓕`, the twisted complex of the Barraud–Cornea cocycle of
$`\operatorname{negTwistingChainSystem}(S)`, on the critical points of $`-f` graded by {lean}`-ind`,
is isomorphic to the twisted complex of the transposed Barraud–Cornea cocycle of {lean}`S` with
coefficients in the restriction of {lean}`𝓕` along the reversal of loops
$`C_*(\Omega_{y_0} Y)^{\mathrm{op}} \to C_*(\Omega_{y_0} Y)`. -/
noncomputable def negTwistingChainSystemTwistedCochainComplexIso (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule ≅
      (TwistingCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplex
        (IsDGRightModule.restrictScalarsDifferential (dM := 𝓕.differential)
          (loopChainOpReversal Y y₀ R))
        (𝓕.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) := by
  classical
  exact TwistingCocycle.twistedCochainComplexIsoOfEquiv (Set.equivOfEq criticalPoints_neg)
      (fun _ ↦ rfl)
      (fun x y ↦ (TwistingCocycle.map_m _ _ _ _).trans
        (hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S x y).symm)
      𝓕.isDGRightModule ≪≫
    (TwistingCocycle.twistedCochainComplexRestrictScalarsIso _ _ _).symm

/-- The isomorphism {name}`negTwistingChainSystemTwistedCochainComplexIso` is the identity on
coefficients: a family {lean}`g` on the critical points of $`-f` is sent to the family on the
critical points of {lean}`f` with the same coefficients, read in the restriction of {lean}`𝓕` along
the reversal of loops. -/
@[simp]
theorem twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_hom_f
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (g : (((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule).X n) :
    restrictScalarsPiEquiv (loopChainOpReversal Y y₀ R)
        (twistedCochainComplexXEquiv _ _ _ n
          (((hX.negTwistingChainSystemTwistedCochainComplexIso hf hdense hθ hc S 𝓕).hom.f n).hom
            g)) =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n g :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) ∘
        (Set.equivOfEq criticalPoints_neg).symm := by
  classical
  simp only [negTwistingChainSystemTwistedCochainComplexIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexRestrictScalarsIso_inv_f_apply]
  rw [← TwistingCocycle.twistedCochainComplexXEquiv_restrictScalarsXEquiv
      (hM := 𝓕.isDGRightModule), LinearEquiv.apply_symm_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply]

/-- The inverse of {name}`negTwistingChainSystemTwistedCochainComplexIso` is the identity on
coefficients: a family {lean}`g` on the critical points of {lean}`f`, with values in the restriction
of {lean}`𝓕` along the reversal of loops, is sent to the family on the critical points of $`-f` with
the same coefficients. -/
@[simp]
theorem twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_inv_f
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (g : ((TwistingCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplex
        (IsDGRightModule.restrictScalarsDifferential (dM := 𝓕.differential)
          (loopChainOpReversal Y y₀ R))
        (𝓕.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R))).X n) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n
        (((hX.negTwistingChainSystemTwistedCochainComplexIso hf hdense hθ hc S 𝓕).inv.f n).hom g) :
        criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) =
      restrictScalarsPiEquiv (loopChainOpReversal Y y₀ R) (twistedCochainComplexXEquiv _ _ _ n g) ∘
        Set.equivOfEq criticalPoints_neg := by
  classical
  simp only [negTwistingChainSystemTwistedCochainComplexIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexRestrictScalarsIso_hom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_restrictScalarsXEquiv]

/-- *Naturality in the coefficients.* For a morphism
$`\varphi : \mathcal{F} \longrightarrow \mathcal{G}` of DG local systems, applied coefficientwise to
the twisted complexes, the isomorphism {name}`negTwistingChainSystemTwistedCochainComplexIso`
commutes with {lean}`φ` on the side of $`-f` and with its restriction along the reversal of loops on
the transposed side. -/
theorem negTwistingChainSystemTwistedCochainComplexIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    TwistingCocycle.twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule _ φ ≫
        (hX.negTwistingChainSystemTwistedCochainComplexIso hf hdense hθ hc S 𝓖).hom =
      (hX.negTwistingChainSystemTwistedCochainComplexIso hf hdense hθ hc S 𝓕).hom ≫
        TwistingCocycle.twistedCochainComplexMap
          (𝓕.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R))
          (𝓖.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) _
          (DGRightModuleHom.restrictScalars (loopChainOpReversal Y y₀ R) φ) :=
  TwistingCocycle.twistedCochainComplex_hom_ext
      (hN := 𝓖.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) _ fun n g ↦
    (restrictScalarsPiEquiv (M := 𝓖) (P := criticalPoints 𝓘(ℝ, E) f)
      (loopChainOpReversal Y y₀ R)).injective <| by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_hom_f,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
    funext x
    have h := congrFun
      (hX.twistedCochainComplexXEquiv_negTwistingChainSystemTwistedCochainComplexIso_hom_f hf hdense
        hθ hc S 𝓕 n g) x
    simp only [restrictScalarsPiEquiv_apply, Function.comp_apply] at h ⊢
    rw [DGRightModuleHom.val_restrictScalars, h]

end IsAdaptedPseudoGradient

end TauCeti
