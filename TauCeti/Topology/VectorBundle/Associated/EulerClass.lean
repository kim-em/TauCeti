/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.Topology.VectorBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
public import TauCeti.Topology.VectorBundle.Associated.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler classes of associated bundles and of sums of weight lines

Let $`P \to B` be a principal $`G`-bundle for a topological group $`G`, and let $`G` act
continuously and complex linearly on finite-dimensional complex normed spaces $`V`, $`V_1` and
$`V_2`. This file computes Euler classes ({name}`TauCeti.complexEulerClass`) of the associated
complex vector bundles $`P \times_G V`.

*Naturality.* A map $`\varphi` of principal $`G`-bundles $`P \to Q` over a continuous map
$`f : B \to B'`, continuous on total spaces, identifies $`P \times_G V` with the pullback of
$`Q \times_G V` ({name}`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`), so
$`e(P \times_G V) = f^* e(Q \times_G V)`
({forward}`TauCeti.complexEulerClass_associatedBundle_eq_singularCohomologyMap`). For instance, the
classes of a representation on a sequence of finite approximations $`P_0 \to P_1 \to \cdots` of a
universal bundle are compatible.

*Isomorphic representations.* A $`G`-equivariant complex-linear isomorphism $`V \cong W` descends to
an isomorphism $`P \times_G V \cong P \times_G W`, so the two bundles have the same Euler class
({forward}`TauCeti.complexEulerClass_associatedBundle_congr`).

*Direct sums.* The bundle associated with the direct sum $`V_1 \times V_2` is the direct sum of the
bundles associated with $`V_1` and $`V_2`
({name}`TauCeti.AssociatedBundle.prodContinuousLinearEquiv`), so by the Whitney product formula
({name}`TauCeti.complexEulerClass_prod`) its Euler class is the cup product

$`e(P \times_G (V_1 \times V_2)) = e(P \times_G V_1) \smile e(P \times_G V_2)`

({forward}`TauCeti.complexEulerClass_associatedBundle_prod`).

*Weight lines.* For a continuous character $`\chi : G \to U(1)`, the weight line
$`\mathbb{C}_{\chi}` ($`\operatorname{CharacterLine}(\chi)`) has the bundle
$`P \times_{\chi} \mathbb{C}`, whose Euler class is its first Chern class
$`c_1(P \times_{\chi} \mathbb{C})` ({name}`TauCeti.PrincipalBundle.characterFirstChernClass`). So
adding a weight line to a representation multiplies the Euler class by the first Chern class of its
line:

$`e(P \times_G (\mathbb{C}_{\chi} \times V)) = c_1(P \times_{\chi} \mathbb{C}) \smile e(P \times_G V)`

({forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine_prod`). By
induction, the bundle associated with the diagonal representation
$`\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r}` of $`G` on
$`\prod_{j \in \operatorname{Fin}(r + 1)} \operatorname{CharacterLine}(\chi(j))` has the Euler class

$`e(P \times_G (\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r})) = c_1(P \times_{\chi_0} \mathbb{C}) \smile \cdots \smile c_1(P \times_{\chi_r} \mathbb{C})`,

the iterated cup product {name}`TopCat.degreeTwoCupMultilinear` of the first Chern classes of its
lines ({forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine`). In
particular it vanishes as soon as one of the characters is trivial
({forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine_eq_zero`).
When $`G` is a torus and $`P` a finite stage $`ET_n \to BT_n` of its universal bundle,
$`P \times_G V` is the Borel construction of the representation $`V` over a point, and this is the
equivariant Euler class of $`V` as the product of its weights; see
{module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass`.

## Main results

* {forward}`TauCeti.complexEulerClass_associatedBundle_eq_singularCohomologyMap`: the Euler class of
  an associated bundle is natural under maps of principal bundles.
* {forward}`TauCeti.complexEulerClass_associatedBundle_congr`: isomorphic representations have
  associated bundles with the same Euler class.
* {forward}`TauCeti.complexEulerClass_associatedBundle_prod`: the Euler class of the bundle
  associated with a direct sum of representations is the cup product of the Euler classes of the
  summands.
* {forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine`: the Euler
  class of the line of a character is the first Chern class of that line.
* {forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine_prod`: adding
  the weight line of a character multiplies the Euler class by the first Chern class of its line.
* {forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine`: the Euler
  class of a sum of weight lines is the iterated cup product of the first Chern classes of the
  lines.
* {forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine_eq_zero`: it
  vanishes when one of the characters is trivial.

## References

* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

section BaseMap

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {B' : Type} [TopologicalSpace B'] (Q : B' → Type) [TopologicalSpace (TotalSpace G Q)]
  [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
  [PrincipalBundle G Q] {r : ℕ}

/-- *Naturality of the Euler classes of associated bundles.* For a map {lean}`φ` of principal
{lean}`G`-bundles $`P \to Q` over a continuous map $`f : B \to B'`, equivariant and continuous on
total spaces, and a complex representation {lean}`V` of {lean}`G` of complex dimension $`r + 1`, the
Euler class of $`P \times_G V` is the pull-back along {lean}`f` of the Euler class of
$`Q \times_G V`. -/
theorem complexEulerClass_associatedBundle_eq_singularCohomologyMap (f : C(B, B'))
    (φ : ∀ b, P b → Q (f b))
    (hφ : ∀ b (p : P b) (g : G), φ b (MulOpposite.op g • p) = MulOpposite.op g • φ b p)
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd))
    (hV : finrank ℂ V = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * r + 2)
        (complexEulerClass V (AssociatedBundle G Q V) hV) :=
  complexEulerClass_eq_singularCohomologyMap_of_fiberwise hV hV
    (AssociatedBundle.continuous_baseMapContinuousLinearEquiv (𝕜 := ℂ) f φ hφ hφc)

end BaseMap

section Congr

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W] {r : ℕ}

/-- *Isomorphic representations have associated bundles with the same Euler class.* For a
{lean}`G`-equivariant complex-linear isomorphism $`L : V \simeq W` of complex representations of
{lean}`G` of complex dimension $`r + 1`, the Euler classes of $`P \times_G V` and $`P \times_G W`
agree: {lean}`L` descends to the fibrewise isomorphism $`[p, v] \mapsto [p, L v]`
({name}`TauCeti.AssociatedBundle.continuousLinearEquiv`). -/
theorem complexEulerClass_associatedBundle_congr (L : V ≃L[ℂ] W)
    (hL : ∀ (g : G) v, L (g • v) = g • L v) (hV : finrank ℂ V = r + 1)
    (hW : finrank ℂ W = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      complexEulerClass W (AssociatedBundle G P W) hW := by
  have hL₀ : ∀ (g : G) v, (L : V →L[ℂ] W) (g • v) = g • (L : V →L[ℂ] W) v := hL
  refine complexEulerClass_eq_of_fiberwise hW hV
    (φ := AssociatedBundle.continuousLinearEquiv L hL) ?_
  refine (AssociatedBundle.continuous_totalSpaceMap (P := P)
    (⟨(L : V →L[ℂ] W), hL₀⟩ : V →[G] W) L.continuous).congr fun v ↦ ?_
  rw [← ContinuousLinearEquiv.coe_coe, AssociatedBundle.coe_continuousLinearEquiv]
  exact AssociatedBundle.totalSpaceMap_eq_continuousLinearMap (L : V →L[ℂ] W) hL₀ v.snd

end Congr

section Prod

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  [NormedSpace ℝ V₁] [IsScalarTower ℝ ℂ V₁]
  [DistribMulAction G V₁] [SMulCommClass G ℂ V₁] [ContinuousSMul G V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  [NormedSpace ℝ V₂] [IsScalarTower ℝ ℂ V₂]
  [DistribMulAction G V₂] [SMulCommClass G ℂ V₂] [ContinuousSMul G V₂]
  {r₁ r₂ r : ℕ}

/-- *The Euler class of the bundle associated with a direct sum of representations.* For complex
representations {lean}`V₁` and {lean}`V₂` of {lean}`G` of complex dimensions $`r_1 + 1` and
$`r_2 + 1`, the Euler class of $`P \times_G (V_1 \times V_2)` is the cup product of the Euler
classes of $`P \times_G V_1` and $`P \times_G V_2`. -/
theorem complexEulerClass_associatedBundle_prod (hV₁ : finrank ℂ V₁ = r₁ + 1)
    (hV₂ : finrank ℂ V₂ = r₂ + 1) (hV : finrank ℂ (V₁ × V₂) = r + 1) :
    complexEulerClass (V₁ × V₂) (AssociatedBundle G P (V₁ × V₂)) hV =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (2 * r₁ + 2) (2 * r₂ + 2) (2 * r + 2)
        (by rw [finrank_prod, hV₁, hV₂] at hV; omega)
        (complexEulerClass V₁ (AssociatedBundle G P V₁) hV₁)
        (complexEulerClass V₂ (AssociatedBundle G P V₂) hV₂) := by
  rw [complexEulerClass_eq_of_fiberwise hV hV
    (AssociatedBundle.continuous_prodContinuousLinearEquiv (𝕜 := ℂ) (P := P)),
    complexEulerClass_prod hV₁ hV₂]

end Prod

namespace PrincipalBundle

/-- *The Euler class of the line of a character is its first Chern class*: for a continuous
character $`\chi : G \to U(1)`, the Euler class of the complex line bundle
$`P \times_{\chi} \mathbb{C}` is $`c_1(P \times_{\chi} \mathbb{C})`. -/
theorem complexEulerClass_associatedBundle_characterLine (χ : G →ₜ* Circle)
    (h : finrank ℂ (CharacterLine χ) = 0 + 1) :
    complexEulerClass (CharacterLine χ) (AssociatedBundle G P (CharacterLine χ)) h =
      characterFirstChernClass P χ := by
  rw [characterFirstChernClass_def, lineFirstChernClass_def]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {r' r : ℕ}

/-- *Adding a weight line multiplies the Euler class by its first Chern class.* For a continuous
character $`\chi : G \to U(1)` and a complex representation {lean}`V` of {lean}`G` of complex
dimension $`r' + 1`, the Euler class of the bundle associated with $`\mathbb{C}_{\chi} \times V` is
$`e(P \times_G (\mathbb{C}_{\chi} \times V)) = c_1(P \times_{\chi} \mathbb{C}) \smile e(P \times_G V)`.
-/
theorem complexEulerClass_associatedBundle_characterLine_prod (χ : G →ₜ* Circle)
    (hV' : finrank ℂ V = r' + 1) (hV : finrank ℂ (CharacterLine χ × V) = r + 1) :
    complexEulerClass (CharacterLine χ × V) (AssociatedBundle G P (CharacterLine χ × V)) hV =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * r' + 2) (2 * r + 2)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one, hV'] at hV; omega)
        (characterFirstChernClass P χ) (complexEulerClass V (AssociatedBundle G P V) hV') :=
  (complexEulerClass_associatedBundle_prod (G := G) P (r₁ := 0) (CharacterLine.finrank_eq_one χ)
    hV' hV).trans (by rw [complexEulerClass_associatedBundle_characterLine])

/-- *The Euler class of a sum of weight lines is the product of their first Chern classes.* For
continuous characters $`\chi_0, \ldots, \chi_r : G \to U(1)`, the bundle associated with the
representation $`\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r}`, on which {lean}`G`
acts diagonally, has Euler class
$`e(P \times_G (\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r})) = c_1(P \times_{\chi_0} \mathbb{C}) \smile \cdots \smile c_1(P \times_{\chi_r} \mathbb{C})`.
-/
theorem complexEulerClass_associatedBundle_pi_characterLine :
    ∀ {r : ℕ} (χ : Fin (r + 1) → G →ₜ* Circle)
      (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j)) = r + 1),
      complexEulerClass ((j : Fin (r + 1)) → CharacterLine (χ j))
          (AssociatedBundle G P ((j : Fin (r + 1)) → CharacterLine (χ j))) h =
        (TopCat.of B).degreeTwoCupMultilinear r (fun j ↦ characterFirstChernClass P (χ j))
  | 0, χ, h => by
    rw [complexEulerClass_associatedBundle_congr P
      (ContinuousLinearEquiv.piUnique ℂ fun j : Fin 1 ↦ CharacterLine (χ j)) (fun _ _ ↦ rfl) h
      (CharacterLine.finrank_eq_one (χ 0)), complexEulerClass_associatedBundle_characterLine,
      TopCat.degreeTwoCupMultilinear_zero_apply]
    rfl
  | r + 1, χ, h => by
    have hr : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j.succ)) = r + 1 := by
      simp [Module.finrank_pi_fintype, CharacterLine.finrank_eq_one]
    have hp : finrank ℂ (CharacterLine (χ 0) × ((j : Fin (r + 1)) → CharacterLine (χ j.succ))) =
        r + 1 + 1 := by
      rw [finrank_prod, CharacterLine.finrank_eq_one, hr, add_comm]
    -- Split off the first weight line, `ℂ_{χ₀} × ⋯ × ℂ_{χ_{r+1}} ≅ ℂ_{χ₀} × (ℂ_{χ₁} × ⋯)`.
    rw [← complexEulerClass_associatedBundle_congr P
      (Fin.consEquivL ℂ fun j ↦ CharacterLine (χ j)) (fun g x ↦ by
        ext j
        cases j using Fin.cases <;> rfl) hp h,
      complexEulerClass_associatedBundle_characterLine_prod P (χ 0) hr hp,
      complexEulerClass_associatedBundle_pi_characterLine (fun j ↦ χ j.succ) hr,
      TopCat.degreeTwoCupMultilinear_succ_apply]
    rfl

/-- *A trivial weight line kills the Euler class.* If one of the characters $`\chi_j` is trivial,
the bundle associated with $`\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r}` has Euler
class zero. -/
theorem complexEulerClass_associatedBundle_pi_characterLine_eq_zero {r : ℕ}
    (χ : Fin (r + 1) → G →ₜ* Circle) {j : Fin (r + 1)} (hj : χ j = 1)
    (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j)) = r + 1) :
    complexEulerClass ((j : Fin (r + 1)) → CharacterLine (χ j))
      (AssociatedBundle G P ((j : Fin (r + 1)) → CharacterLine (χ j))) h = 0 := by
  rw [complexEulerClass_associatedBundle_pi_characterLine]
  exact MultilinearMap.map_coord_zero _ j (by rw [hj, characterFirstChernClass_one])

end PrincipalBundle

end TauCeti
