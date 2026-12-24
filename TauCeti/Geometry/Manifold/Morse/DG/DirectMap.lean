/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The direct map of DG Morse complexes with pulled-back coefficients

Let $`\varphi : M \to M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions $`f_0` and $`f_1` with Morse–Smale adapted pseudo-gradients. Barraud, Damian, Humilière
and Oancea define the direct map

$`\varphi_* : H_*(M; \varphi^* \mathcal{F}) \to H_*(M'; \mathcal{F})`

for a DG local system $`\mathcal{F}` on $`M'`. Its source is DG Morse homology of $`M` with
coefficients in the pullback of $`\mathcal{F}`, a DG local system on $`M`. This file builds the
chain-level map with this source
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`), in the following generality.

The DG Morse complex of $`M` evaluates the trajectories of $`f_0` into the Moore loops of a space
$`Y_0` at $`x_0` through a map $`\theta_0 : M \to Y_0` sending every critical point of $`f_0` to
$`x_0`, and takes coefficients in DG local systems on $`(Y_0, x_0)`; that of $`M'` does the same
through $`\theta : M' \to Y` at $`y_0`. A based map $`g : (Y_0, x_0) \to (Y, y_0)` pulls a DG local
system $`\mathcal{F}` on $`(Y, y_0)` back to $`g^* \mathcal{F}` on $`(Y_0, x_0)`, and a homotopy
$`H` from $`g \circ \theta_0` to $`\theta \circ \varphi` compares the two evaluations. For
$`Y_0 = M`, $`Y = M'`, $`g = \varphi` and collapse maps $`\theta_0`, $`\theta` homotopic to the
identities, such a homotopy exists
($`\varphi \circ \theta_0 \simeq \varphi \simeq \theta \circ \varphi`), and the source is the DG
Morse complex of $`M` with coefficients in $`\varphi^* \mathcal{F}`. The direct map is the composite
of three maps:

* the isomorphism $`\mathcal{F} \otimes_{\theta_0} \langle \operatorname{Crit} f_0 \rangle` with
  coefficients $`g^* \mathcal{F}` $`\cong`
  $`\mathcal{F} \otimes_{g \circ \theta_0} \langle \operatorname{Crit} f_0 \rangle` which reads the
  pulled-back coefficients through the pushed-forward cocycle
  ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso`);
* the change of collapse map along $`H`, from $`g \circ \theta_0` to $`\theta \circ \varphi`
  ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`), a quasi-isomorphism;
* the continuation map along $`\varphi` of a continuation chain system $`T` on the continuation
  spaces of the pair of Morse functions
  ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`), which counts the
  trajectories of $`f_0` followed by $`\varphi` and trajectories of $`f_1`. When $`T` is given by
  fundamental chains of the continuation spaces, which these files do not construct, the composite
  models $`\varphi_*`.

The direct map is natural in the coefficients
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`,
{forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctorDirectHom`): it retains every
morphism of DG local systems, pulled back on the source. Since the first two factors are
quasi-isomorphisms, it is a quasi-isomorphism exactly when the continuation map along $`\varphi` is
one ({forward}`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`).

The two continuation maps compose to the continuation map of a single continuation cocycle
({forward}`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`), the matrix product of the cocycle
of the homotopy of collapse maps and of the cocycle along $`\varphi`, from the Barraud–Cornea
cocycle of $`M` for $`g \circ \theta_0` to that of $`M'` for $`\theta`. So the direct map is the
isomorphism with pulled-back coefficients followed by one continuation map
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_comp_continuationHom`).

The first two factors form the comparison
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`) of the DG Morse
complex for $`\theta_0` with coefficients $`g^* \mathcal{F}` with the one for any map homotopic to
$`g \circ \theta_0`, with coefficients $`\mathcal{F}`; it is a quasi-isomorphism under the
Morse–Smale condition, natural in $`\mathcal{F}`, and induces an isomorphism of DG Morse homology
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyPullbackCollapseIso`).

More generally, the *direct map with coefficient morphism*
$`\alpha : \mathcal{G} \to g^* \mathcal{F}`, for a DG local system $`\mathcal{G}` on $`(Y_0, x_0)`
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`), is the map induced by
$`\alpha` followed by the direct map. It is natural in both coefficients, and when $`\alpha` is a
quasi-isomorphism, it is a quasi-isomorphism exactly when the continuation map along $`\varphi` is
({forward}`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectMap_iff`).

The direct map is also natural in the target: for a based map $`g' : (Y, y_0) \to (Y', y_1)` and a
DG local system $`\mathcal{G}` on $`(Y', y_1)`, the direct map for $`\theta` and $`g` with
coefficients in $`g'^* \mathcal{G}` is the direct map for $`g' \circ \theta` and $`g' \circ g` with
coefficients in $`\mathcal{G}`, up to the pullback isomorphism on $`M'` and the composition
isomorphism of pullbacks on $`M`
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom`).
This rests on the naturality in the target of the continuation cocycle along $`\varphi` and of the
continuation cocycle of a homotopy of collapse maps: their entries for $`g' \circ \theta` are the
images of their entries for $`\theta` under $`C_*(\Omega g')`.

The continuation chain system along $`\varphi` and the marked homotopy of the chain system of $`f_0`
are inputs, as for {name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` and
{name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`. The manifolds lie in one
universe, as the continuation map along $`\varphi` requires, and the target space and the ground
ring in another, as the change of collapse map requires.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`: the direct map
  $`\mathcal{F} \otimes \langle \operatorname{Crit} f_0 \rangle` with coefficients
  $`g^* \mathcal{F}` $`\longrightarrow`
  $`\mathcal{F} \otimes \langle \operatorname{Crit} f_1 \rangle`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctorDirectHom`: the direct maps as a
  natural transformation between the DG Morse complex functors.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`: the comparison of
  the DG Morse complex for $`\theta_0` with coefficients $`g^* \mathcal{F}` with the one for a map
  homotopic to $`g \circ \theta_0`, with coefficients $`\mathcal{F}`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyPullbackCollapseIso`: the induced
  isomorphism of DG Morse homology.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`: the direct map with a
  coefficient morphism $`\mathcal{G} \to g^* \mathcal{F}`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`: the continuation cocycle of the
  direct map.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_comp_continuationHom`: the
  direct map is the isomorphism with pulled-back coefficients followed by the continuation map of
  {forward (full := TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle)}`morseDirectCocycle`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`: the direct map is
  natural in the coefficients.
* {forward}`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexPullbackCollapseHom` and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom)}`dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom`
  (in the same namespace): the comparison is a quasi-isomorphism, natural in the coefficients.
* {forward}`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`: the direct map is
  a quasi-isomorphism exactly when the continuation map along $`\varphi` is.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap`
  and
  {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map`:
  the direct map with a coefficient morphism is natural in both coefficients.
* {forward}`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectMap_iff`: for a
  quasi-isomorphism of coefficients, it is a quasi-isomorphism exactly when the continuation map
  along $`\varphi` is.
* {forward}`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseDirectCocycle_ν`: in degree
  zero, the continuation cocycle of the direct map has the augmentations of the continuation cocycle
  along $`\varphi`.
* {forward}`TauCeti.IsAdaptedPseudoGradient.loopChainMap_morseContinuationCocycle_ν` and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.loopChainMap_barraudCorneaCollapseCocycle_ν)}`loopChainMap_barraudCorneaCollapseCocycle_ν`
  (in the same namespace): the continuation cocycle along $`\varphi` and the continuation cocycle of
  a homotopy of collapse maps are natural in the target.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom)}`dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom`
  (in the same namespace): their continuation maps commute with the pulled-back DG Morse complexes.
* {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom`:
  the direct map is natural in the target.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
* J.-F. Barraud, O. Cornea, _Lagrangian intersections and the Serre spectral sequence_, Ann. of
  Math. 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.1.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v uM

/-! ### The source of the direct map -/

section Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {Z : Type*} [TopologicalSpace Z] {θ : C(M, Z)} {z₀ : Z}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = z₀)
  {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (g : C(Z, Y)) (hg : g z₀ = y₀)
  {ψ : C(M, Y)} (hψ : ∀ x : criticalPoints 𝓘(ℝ, E) f, ψ x = y₀) (H : (g.comp θ).Homotopy ψ)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- *The DG Morse complex with pulled-back coefficients, compared with a homotopic evaluation.* For
a based map $`g : (Z, z_0) \to (Y, y_0)` and a homotopy {lean}`H` from $`g \circ \theta` to a map
$`\psi : M \to Y` sending every critical point to {lean}`y₀`, the isomorphism
{name}`dgMorseComplexPullbackIso` from the DG Morse complex for {lean}`θ` with coefficients
$`g^* \mathcal{F}` to the one for $`g \circ \theta` with coefficients {lean}`𝓕`, followed by the
continuation map {name}`dgMorseComplexCollapseHom` of {lean}`H` to the one for {lean}`ψ`. -/
def dgMorseComplexPullbackCollapseHom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ hc S ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX.dgMorseComplex hf hdense hψ hc S 𝓕 :=
  (hX.dgMorseComplexPullbackIso hf hdense hθ g hg hc S 𝓕).hom ≫
    hX.dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T 𝓕

/-- The comparison {name}`dgMorseComplexPullbackCollapseHom` is the isomorphism with pulled-back
coefficients followed by the continuation map of the homotopy. -/
@[simp]
theorem dgMorseComplexPullbackCollapseHom_def
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕 =
      (hX.dgMorseComplexPullbackIso hf hdense hθ g hg hc S 𝓕).hom ≫
        hX.dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T
          𝓕 :=
  (rfl)

/-- *The comparison with pulled-back coefficients is a quasi-isomorphism*, under the Morse–Smale
condition: it is an isomorphism followed by the continuation map of a homotopy of collapse maps
({name}`quasiIso_dgMorseComplexCollapseHom`). -/
theorem quasiIso_dgMorseComplexPullbackCollapseHom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) :=
  have := hX.quasiIso_dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg)
    hψ hc H hMS T 𝓕
  quasiIso_comp _ _

/-- *The comparison with pulled-back coefficients is natural in the coefficients*: for a morphism
$`\beta : \mathcal{F} \to \mathcal{F}'` of DG local systems on $`(Y, y_0)`, it intertwines the map
induced by the pullback $`g^* \beta` with the map induced by {lean}`β`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (β : 𝓕 ⟶ 𝓕') :
    (hX.dgMorseComplexFunctor hf hdense hθ hc S).map ((DGLocalSystem.pullback R g hg).map β) ≫
        hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕' =
      hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕 ≫
        (hX.dgMorseComplexFunctor hf hdense hψ hc S).map β := by
  have hP := hX.dgMorseComplexPullbackIso_hom_naturality hf hdense hθ g hg hc S β
  have hC := hX.dgMorseComplexCollapseHom_naturality hf hdense
    (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T β
  rw [dgMorseComplexPullbackCollapseHom_def, dgMorseComplexPullbackCollapseHom_def]
  -- The objects of `hP` and `hC` are stated through `dgMorseComplexFunctor.obj`, those of the goal
  -- through `dgMorseComplex`, so the squares are pasted as terms, as in
  -- `dgMorseComplexDirectHom_naturality`.
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hP _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hC).trans (Category.assoc _ _ _).symm)))

/-- *The isomorphism of DG Morse homology with pulled-back coefficients*, under the Morse–Smale
condition: the DG Morse homology for {lean}`θ` with coefficients $`g^* \mathcal{F}` is the DG Morse
homology for any map {lean}`ψ` homotopic to $`g \circ \theta`, with coefficients {lean}`𝓕`, through
the map induced by the quasi-isomorphism {name}`dgMorseComplexPullbackCollapseHom`. -/
def dgMorseHomologyPullbackCollapseIso (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S ((DGLocalSystem.pullback R g hg).obj 𝓕)).homology n ≅
      (hX.dgMorseComplex hf hdense hψ hc S 𝓕).homology n :=
  have := hX.quasiIso_dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H hMS T 𝓕
  asIso (HomologicalComplex.homologyMap
    (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) n)

/-- The isomorphism of DG Morse homology with pulled-back coefficients is the map induced by the
comparison {name}`dgMorseComplexPullbackCollapseHom`. -/
@[simp]
theorem dgMorseHomologyPullbackCollapseIso_hom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    (hX.dgMorseHomologyPullbackCollapseIso hf hdense hc hθ g hg hψ H hMS T 𝓕 n).hom =
      HomologicalComplex.homologyMap
        (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) n :=
  (rfl)

end Source

/-! ### The direct map -/

section DirectMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- *The direct map of DG Morse complexes along {lean}`φ`*, from the DG Morse complex of {lean}`S₀`
for {lean}`θ₀` with coefficients in the pullback $`g^* \mathcal{F}` to the DG Morse complex of
{lean}`S₁` for {lean}`θ` with coefficients in {lean}`𝓕`: read the pulled-back coefficients through
the cocycle pushed forward by {lean}`g` ({name}`dgMorseComplexPullbackIso`), change the collapse map
from $`g \circ \theta_0` to $`\theta \circ \varphi` along the homotopy {lean}`H`
({name}`dgMorseComplexCollapseHom`), these two steps forming the comparison
{name}`dgMorseComplexPullbackCollapseHom`, and apply the continuation map along {lean}`φ` of the
continuation chain system {lean}`T` ({name}`dgMorseComplexContinuationHom`). For $`Y_0 = M`,
$`Y = M'`, $`g = \varphi` and {lean}`T` given by fundamental chains of the continuation spaces, it
models the chain-level direct map
$`\varphi_* : H_*(M; \varphi^* \mathcal{F}) \to H_*(M'; \mathcal{F})`. -/
def dgMorseComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕 ≫
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓕

/-- The direct map is the pulled-back coefficient isomorphism, followed by the change of collapse
map and the continuation map along {lean}`φ`. -/
theorem dgMorseComplexDirectHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
          H Tm 𝓕 ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          𝓕 :=
  (rfl)

/-- The direct map is the comparison with pulled-back coefficients
({name}`dgMorseComplexPullbackCollapseHom`) followed by the continuation map along {lean}`φ`. -/
theorem dgMorseComplexDirectHom_eq_comp (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕 ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          𝓕 := by
  rw [dgMorseComplexDirectHom_def, dgMorseComplexPullbackCollapseHom_def, Category.assoc]

/-- *The continuation cocycle of the direct map*: the composite of the continuation cocycle of the
homotopy {lean}`H` of collapse maps, from the Barraud–Cornea cocycle of {lean}`S₀` for
$`g \circ \theta_0` to the one for $`\theta \circ \varphi`, with the continuation cocycle along
{lean}`φ`, to the Barraud–Cornea cocycle of {lean}`S₁` for {lean}`θ`. After reading the pulled-back
coefficients through {name}`dgMorseComplexPullbackIso`, the direct map is its continuation map
({forward}`dgMorseComplexDirectHom_eq_comp_continuationHom`). -/
def morseDirectCocycle :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁) :=
  (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
      H Tm).comp (loopChain_isDGAlgebra Y y₀ R)
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
      (fun _ ↦ rfl) T)

/-- The continuation cocycle of the direct map is the composite of the continuation cocycle of the
homotopy of collapse maps with the continuation cocycle along {lean}`φ`. -/
theorem morseDirectCocycle_def :
    hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
          H Tm).comp (loopChain_isDGAlgebra Y y₀ R)
        (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
          (fun _ ↦ rfl) T) :=
  (rfl)

/-- The entries of the continuation cocycle of the direct map are the matrix products of the
entries of the continuation cocycle of the homotopy of collapse maps and of the continuation
cocycle along {lean}`φ`. -/
@[simp]
theorem morseDirectCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).ν x z =
      ∑ y, (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg)
          hθφ hc₀ H Tm).ν x y *
        (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
          (fun _ ↦ rfl) T).ν y z := by
  simp [morseDirectCocycle, Matrix.mul_apply]

/-- *The augmentations of the entries of the continuation cocycle of the direct map* are those of
the continuation cocycle along {lean}`φ`: the continuation cocycle of the homotopy of collapse maps
has Kronecker augmentation ({name}`loopChainAugmentation_barraudCorneaCollapseCocycle_ν`), so in
degree zero the direct map counts what the continuation map along {lean}`φ` counts. -/
theorem loopChainAugmentation_morseDirectCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).ν x z) =
      loopChainAugmentation Y y₀ R
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
          (θ.comp φ) (fun _ ↦ rfl) T).ν x z) :=
  hX₀.loopChainAugmentation_barraudCorneaCollapseCocycle_comp_ν hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H h₀ Tm _ x z

/-- *The direct map is a single continuation map*: after the isomorphism
{name}`dgMorseComplexPullbackIso` reading the pulled-back coefficients through the pushed-forward
cocycle, the direct map is the continuation map of the continuation cocycle of the direct map. -/
theorem dgMorseComplexDirectHom_eq_comp_continuationHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).continuationHom 𝓕.isDGRightModule := by
  rw [dgMorseComplexDirectHom_def, dgMorseComplexCollapseHom_def, dgMorseComplexContinuationHom_def]
  -- The composite of the two continuation maps is stated through `dgMorseComplex`, the
  -- composition rule through the twisted complexes it unfolds to, so the rule is applied as a
  -- term rather than by `rw`.
  exact congrArg ((hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫ ·)
    (ContinuationCocycle.continuationHom_comp
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ
        hc₀ H Tm)
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
        (fun _ ↦ rfl) T) 𝓕.isDGRightModule).symm

/-- *The direct map is natural in the coefficients*: for a morphism
$`\psi : \mathcal{F} \longrightarrow \mathcal{G}` of DG local systems on $`(Y, y_0)`, the direct map
commutes with the morphism of DG Morse complexes induced by {lean}`ψ` on the target and by its
pullback $`g^* \psi` on the source. -/
@[reassoc]
theorem dgMorseComplexDirectHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map ψ) ≫
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓖 =
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 ≫
      (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map ψ := by
  have hP := hX₀.dgMorseComplexPullbackIso_hom_naturality hf₀ hdense₀ hθ₀ g hg hc₀ S₀ ψ
  have hC := hX₀.dgMorseComplexCollapseHom_naturality hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H Tm ψ
  have hK := hX₀.dgMorseComplexContinuationHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθφ hθ T ψ
  -- The objects of `hP`, `hC` and `hK` are stated through `dgMorseComplexFunctor.obj`, those of the
  -- goal through `dgMorseComplex`; the two agree only after unfolding the functor, so `rw` and
  -- `simp` cannot rewrite with them in the goal, and the steps are chained as terms.
  have hCK := (Category.assoc _ _ _).symm.trans ((eq_whisker hC _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hK).trans (Category.assoc _ _ _).symm)))
  rw [dgMorseComplexDirectHom_def, dgMorseComplexDirectHom_def]
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hP _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hCK).trans (Category.assoc _ _ _).symm)))

/-- *The direct maps as a natural transformation*: the direct maps form a natural transformation
from the DG Morse complex functor of {lean}`S₀` for {lean}`θ₀`, precomposed with the pullback along
{lean}`g`, to the DG Morse complex functor of {lean}`S₁` for {lean}`θ`. -/
def dgMorseComplexFunctorDirectHom :
    DGLocalSystem.pullback R g hg ⋙ hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ ⟶
      hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ where
  app 𝓕 :=
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T 𝓕
  naturality _ _ ψ :=
    hX₀.dgMorseComplexDirectHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
      g hg H Tm T ψ

/-- The components of {name}`dgMorseComplexFunctorDirectHom` are the direct maps. -/
@[simp]
theorem dgMorseComplexFunctorDirectHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseComplexFunctorDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).app 𝓕 =
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕 :=
  (rfl)

/-- *The direct map is a quasi-isomorphism exactly when the continuation map along {lean}`φ` is*:
the pulled-back coefficient isomorphism and the change of collapse map, the first two factors of the
direct map, are quasi-isomorphisms under the Morse–Smale condition. -/
theorem quasiIso_dgMorseComplexDirectHom_iff (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T 𝓕) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
        hθ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexCollapseHom hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H h₀ Tm 𝓕
  rw [dgMorseComplexDirectHom_def, quasiIso_iff_comp_left, quasiIso_iff_comp_left]

/-- *The direct map of DG Morse complexes along {lean}`φ` with coefficient morphism {lean}`α`.* For
a DG local system {lean}`𝓖` on $`(Y_0, x_0)`, a DG local system {lean}`𝓕` on $`(Y, y_0)` and a
morphism $`\alpha : \mathcal{G} \to g^* \mathcal{F}`, the map induced by {lean}`α` followed by the
direct map {name}`dgMorseComplexDirectHom`. It goes from the DG Morse complex of {lean}`M`,
evaluated through {lean}`θ₀`, with coefficients {lean}`𝓖`, to the DG Morse complex of {lean}`M'`,
evaluated through {lean}`θ`, with coefficients {lean}`𝓕`. -/
def dgMorseComplexDirectMap {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓖 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T 𝓕

/-- The direct map with coefficient morphism {lean}`α` is the map induced by {lean}`α`, followed by
the direct map. -/
@[simp]
theorem dgMorseComplexDirectMap_def {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
        hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕 :=
  (rfl)

/-- *The direct map is natural in the source coefficients*: precomposing the coefficient morphism
with $`\gamma : \mathcal{G}' \to \mathcal{G}` precomposes the direct map with the map induced by
{lean}`γ`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap {𝓖 𝓖' : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} (γ : 𝓖' ⟶ 𝓖) (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map γ ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T α =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (γ ≫ α) :=
  (Category.assoc _ _ _).symm.trans
    (eq_whisker ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map_comp γ α).symm _)

/-- *The direct map is natural in the target coefficients*: composing the coefficient morphism with
the pullback $`g^* \beta` of a morphism $`\beta : \mathcal{F} \to \mathcal{F}'` composes the direct
map with the map induced by {lean}`β`. -/
@[reassoc]
theorem dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) (β : 𝓕 ⟶ 𝓕') :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α ≫ (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map β =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (α ≫ (DGLocalSystem.pullback R g hg).map β) :=
  -- The objects of the naturality square are stated through `dgMorseComplexFunctor.obj`, those of
  -- the direct maps through `dgMorseComplex`, so the steps are chained as terms.
  (Category.assoc _ _ _).trans ((whisker_eq _ (hX₀.dgMorseComplexDirectHom_naturality φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T β).symm).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀
      S₀).map_comp α ((DGLocalSystem.pullback R g hg).map β)).symm _)))

/-- *The direct map with a quasi-isomorphism of coefficients is a quasi-isomorphism exactly when
the continuation map along {lean}`φ` is*: the map induced by {lean}`α` is then a quasi-isomorphism
({name}`quasiIso_dgMorseComplexFunctor_map`), and so is the comparison with pulled-back coefficients
under the Morse–Smale condition ({name}`quasiIso_dgMorseComplexDirectHom_iff`). -/
theorem quasiIso_dgMorseComplexDirectMap_iff {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} {α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕}
    (hα : DGRightModuleCat.IsQuasiIso α) :
    QuasiIso (hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T α) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
        hθ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexFunctor_map hf₀ hdense₀ hθ₀ hc₀ S₀ hα
  rw [dgMorseComplexDirectMap_def]
  exact (quasiIso_iff_comp_left ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α) _).trans
    (hX₀.quasiIso_dgMorseComplexDirectHom_iff φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm T 𝓕)

/-! ### Naturality of the continuation maps in the target -/

section Target

variable {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'} (g' : C(Y, Y')) (hg' : g' y₀ = y₁)

omit [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- *The evaluation of the continuation spaces is natural in the target*: evaluating the
continuation configurations along {lean}`φ` through $`g' \circ \theta` is evaluating them through
{lean}`θ` and then applying $`\Omega g'`. -/
theorem morseContinuationEvaluation_comp (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g'.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
        (comp_apply_criticalPoints_eq hθ g' hg') p r =
      (MooreLoopSpace.map g' hg').toContinuousMap.comp
        (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ p r) :=
  ContinuousMap.ext fun _ ↦ MooreLoopSpace.ext <| by
    rw [ContinuousMap.comp_apply, ContinuousMonoidHom.coe_toContinuousMap,
      MooreLoopSpace.toMoorePath_map, toMoorePath_morseContinuationEvaluation,
      toMoorePath_morseContinuationEvaluation, MoorePath.map_map]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- *The continuation cocycle along {lean}`φ` is natural in the target*: its entries for
$`g' \circ \theta` are the images of its entries for {lean}`θ` under $`C_*(\Omega g')`. -/
theorem loopChainMap_morseContinuationCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainMap R g' hg'
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
          (θ.comp φ) (fun _ ↦ rfl) T).ν x y) =
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g'.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
        (comp_apply_criticalPoints_eq hθ g' hg') ((g'.comp θ).comp φ) (fun _ ↦ rfl) T).ν x y := by
  rw [morseContinuationCocycle_ν, morseContinuationCocycle_ν, loopChainMap_cubicalChainSumMap,
    hX₀.morseContinuationEvaluation_comp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ g' hg']

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- *The continuation map along {lean}`φ` commutes with the pulled-back DG Morse complexes*: the
continuation maps along {lean}`φ` for {lean}`θ`, with coefficients in $`g'^* \mathcal{G}`, and for
$`g' \circ \theta`, with coefficients in {lean}`𝓖`, correspond under
{name}`dgMorseComplexPullbackIso` on {lean}`M` and on {lean}`M'`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ (θ := θ.comp φ) hθφ g' hg' hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (θ := g'.comp θ) (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
          (comp_apply_criticalPoints_eq hθ g' hg') T 𝓖 =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ g' hg' hc₁ S₁ 𝓖).hom := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ (θ := θ.comp φ) hθφ g'
    hg' hc₀ S₀ hX₁ hf₁ hdense₁ hθ hc₁ S₁ _ _
    (hX₀.loopChainMap_morseContinuationCocycle_ν φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
      T g' hg') 𝓖

end Target

/-! ### Naturality of the direct map in the target -/

section Target

variable {Y' : Type v} [TopologicalSpace Y'] {y₁ : Y'} (g' : C(Y, Y')) (hg' : g' y₀ = y₁)

omit [Countable ι] in
/-- *The continuation cocycle of a homotopy of collapse maps is natural in the target*: if the
homotopy {lean}`K'` is {lean}`K` followed by {lean}`g'`, the entries of the continuation cocycle of
{lean}`K'` are the images of those of {lean}`K` under $`C_*(\Omega g')`. -/
theorem loopChainMap_barraudCorneaCollapseCocycle_ν {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁) {ψ₀' ψ₁' : C(M, Y')}
    (hψ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀' x = y₁)
    (hψ₁' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁' x = y₁) {K' : ψ₀'.Homotopy ψ₁'}
    (hK : ∀ p, K' p = g' (K p)) (x y : criticalPoints 𝓘(ℝ, E) f₀) :
    loopChainMap R g' hg'
        ((hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀ hψ₁ hc₀ K Tm).ν x y) =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀' hψ₁' hc₀ K' Tm).ν x y := by
  rw [barraudCorneaCollapseCocycle_ν, barraudCorneaCollapseCocycle_ν, map_add,
    loopChainMap_cubicalChainSumMap, markedLoopEvaluation_comp _ _ hψ₀ hψ₁ K g' hg' hψ₀' hψ₁' hK,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hxy
  · subst hxy
    rw [loopChainMap_cubicalChainPoint, K.map_mooreTrackLoop g' hK hg']
  · rw [map_zero]

omit [Countable ι] in
/-- *The continuation map of a homotopy of collapse maps commutes with the pulled-back DG Morse
complexes*: if the homotopy {lean}`K'` from $`g' \circ \psi_0` to $`g' \circ \psi_1` is {lean}`K`
followed by {lean}`g'`, the continuation maps of {lean}`K`, with coefficients in
$`g'^* \mathcal{G}`, and of {lean}`K'`, with coefficients in {lean}`𝓖`, correspond under
{name}`dgMorseComplexPullbackIso`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁)
    {K' : (g'.comp ψ₀).Homotopy (g'.comp ψ₁)} (hK : ∀ p, K' p = g' (K p))
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₀ g' hg' hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hψ₀ g' hg')
          (comp_apply_criticalPoints_eq hψ₁ g' hg') hc₀ K' Tm 𝓖 =
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ hψ₀ hψ₁ hc₀ K Tm
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₁ g' hg' hc₀ S₀ 𝓖).hom := by
  rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ hψ₀ g' hg' hc₀ S₀ hX₀
    hf₀ hdense₀ hψ₁ hc₀ S₀ _ _
    (hX₀.loopChainMap_barraudCorneaCollapseCocycle_ν hf₀ hc₀ hdense₀ Tm g' hg' hψ₀ hψ₁ K _ _ hK) 𝓖

/-- *The direct map is natural in the target*: for a based map $`g' : (Y, y_0) \to (Y', y_1)`, a DG
local system {lean}`𝓖` on $`(Y', y_1)` and a homotopy {lean}`H'` from $`g' \circ g \circ \theta_0`
to $`g' \circ \theta \circ \varphi` that is {lean}`H` followed by {lean}`g'`, the direct map along
{lean}`φ` for {lean}`θ` and {lean}`g`, with coefficients in $`g'^* \mathcal{G}`, followed by the
pullback isomorphism on {lean}`M'`, is the direct map along {lean}`φ` for $`g' \circ \theta` and
$`g' \circ g`, with coefficients in {lean}`𝓖`, preceded by the composition isomorphism of the
pullbacks along {lean}`g` and {lean}`g'`. -/
theorem dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom
    {H' : ((g'.comp g).comp θ₀).Homotopy ((g'.comp θ).comp φ)} (hH : ∀ p, H' p = g' (H p))
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ g' hg' hc₁ S₁ 𝓖).hom =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓖) ≫
        hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          (θ := g'.comp θ) (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
          (comp_apply_criticalPoints_eq hθ g' hg') (g'.comp g)
          (by rw [ContinuousMap.comp_apply, hg, hg']) H' Tm T 𝓖 := by
  have hK := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T g' hg' 𝓖
  have hC := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom hf₀ hc₀ hdense₀ Tm g'
    hg' (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ H (K' := H') hH 𝓖
  have hP := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexPullbackIso_hom hf₀ hdense₀ hθ₀
    g hg hc₀ S₀ g' hg' 𝓖
  rw [dgMorseComplexDirectHom_def, dgMorseComplexDirectHom_def, Category.assoc, Category.assoc,
    ← hK, ← reassoc_of% hC, reassoc_of% hP]
  -- The two sides differ in the bracketing and in writing `(g' ∘ θ) ∘ φ` for `g' ∘ (θ ∘ φ)`.
  exact Category.assoc _ _ _

end Target

end DirectMap

end IsAdaptedPseudoGradient

end TauCeti
