/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import scripts.DocRoles

set_option doc.verso true

/-!
# Oriented local homology generators are natural in the coefficients

Let $`\varphi : M \rightharpoonup E` be a chart of a space $`M` at a point $`x`, into a real inner
product space $`E` of dimension $`n + 1`, and let $`o` be an orientation of $`E`. For every
coefficient object $`R`, the chart and the orientation identify the local homology
$`H_{n+1}(M, M \setminus \{x\}; R)` with $`R`
({name}`TauCeti.singularHomologyComplSingletonIsoOfOrientation`): through excision onto the chart,
the connecting morphism onto the reduced homology of a sphere about $`\varphi x`, and the generator
of that homology selected by $`o`. This identification is natural in the coefficients: a morphism
$`\psi : R \longrightarrow R'` induces on local homology the map corresponding to $`\psi`
({forward}`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`).
Equivalently, the inverse identifications $`R \cong H_{n+1}(M, M \setminus \{x\}; R)` and
$`R' \cong H_{n+1}(M, M \setminus \{x\}; R')` carry $`\psi` to the coefficient map
({forward}`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality`): for
module coefficients, the class corresponding to $`r : R` goes to the class corresponding to
$`\psi r`.

The same holds for a chart into a real normed space of dimension $`0`, where the identification
$`H_0(M, M \setminus \{x\}; R) \cong R` is the augmentation
({forward}`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`,
{forward}`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality`).
Hence for a finite-dimensional real normed space $`F` of every dimension $`d`, including $`0`, the
identification $`H_d(F, F \setminus \{0\}; R) \cong R` selected by an orientation of $`F` is natural
in the coefficients ({forward}`Orientation.localHomologyIso_hom_coefficient_naturality`,
{forward}`Orientation.localHomologyIso_inv_coefficient_naturality`).

The integral local orientations of Tau Ceti are generators of local homology with coefficients
{lean}`ULift ℤ`, while homology with coefficients in the ring $`\mathbb{Z}` is the setting of cross
products and of the Künneth theorem. The two are compared by
{name}`TopPair.uliftIntSingularHomologyIso`, which is the coefficient map of
{name}`TauCeti.uliftIntIso`. By naturality, it carries the local orientation selected by an oriented
chart to the generator selected by the same oriented chart with coefficients $`\mathbb{Z}`
({forward}`OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`),
and the local orientation selected by an orientation of an inner product space to the generator
selected by that orientation in the identity chart
({forward}`Orientation.uliftIntSingularHomologyIso_hom_localOrientation`). So signs computed with
coefficients $`\mathbb{Z}`, for instance for cross products of generators, apply to local
orientations.

For a module $`N` over $`\mathbb{Z}`, an element $`a : N` and an integral class $`c` of
$`H_k(M, M \setminus S; \operatorname{ULift}(\mathbb{Z}))` give the class of
$`H_k(M, M \setminus S; N)` obtained by multiplying the chains of $`c` by $`a`, the image of $`c`
under the coefficient map $`\mathbb{Z} \longrightarrow N`, $`1 \mapsto a`
({name}`TauCeti.uliftIntHom`). This is the coefficient extension
$`N \otimes H_k(M, M \setminus S; \mathbb{Z}) \longrightarrow H_k(M, M \setminus S; N)`
({forward}`TauCeti.localHomologyCoefficientExtension`). Since the oriented local homology
isomorphism is natural in the coefficients, the coefficient extension is bijective in the top degree
of a manifold ({forward}`TauCeti.bijective_localHomologyCoefficientExtension`).

## Main results

* {forward}`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the
  oriented local homology isomorphism is natural in the coefficients.
* {forward}`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`:
  the augmentation isomorphism of the local homology of a zero-dimensional chart is natural in the
  coefficients.
* {forward}`Orientation.localHomologyIso_hom_coefficient_naturality`: the local homology isomorphism
  selected by an orientation of a finite-dimensional real normed space is natural in the
  coefficients, in every dimension.
* {forward}`OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`:
  read with coefficients $`\mathbb{Z}`, the local orientation selected by an oriented chart is the
  generator selected by it.
* {forward}`Orientation.uliftIntSingularHomologyIso_hom_localOrientation`: read with coefficients
  $`\mathbb{Z}`, the local orientation selected by an orientation of an inner product space is the
  generator it selects in the identity chart.
* {forward}`TauCeti.bijective_localHomologyCoefficientExtension`: on a manifold of dimension $`d`,
  the coefficient extension
  $`N \otimes H_d(M, M \setminus \{x\}; \mathbb{Z}) \longrightarrow H_d(M, M \setminus \{x\}; N)` is
  bijective.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.3 (local orientations, with coefficients in a
  commutative ring).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (ψ : R ⟶ R')

/-- *The generator of the homology of a sphere selected by an orientation is natural in the
coefficients.* -/
@[reassoc]
theorem reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (o : Orientation ℝ E (Fin (n + 1)))
    (hE : finrank ℝ E = n + 1) :
    (reducedSingularHomologyCoefficientMap ψ n).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIsoOfOrientation R' o hE).hom =
      (reducedSingularHomologySphereIsoOfOrientation R o hE).hom ≫ ψ := by
  rw [reducedSingularHomologySphereIsoOfOrientation_eq R o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE),
    reducedSingularHomologySphereIsoOfOrientation_eq R' o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE)]
  exact reducedSingularHomologySphereIso_hom_coefficient_naturality ψ _

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- *The oriented local homology isomorphism is natural in the coefficients.* For a chart {lean}`φ`
at {lean}`x` into a real inner product space {lean}`E` of dimension $`n + 1` with an orientation
{lean}`o`, the identification $`H_{n+1}(M, M \setminus \{x\}; R) \cong R` selected by {lean}`o`
carries the map induced by a morphism of coefficients $`\psi : R \longrightarrow R'` to {lean}`ψ`.
-/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) ≫
        (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).hom =
      (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).hom ≫ ψ := by
  rw [singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIso_hom_coefficient_naturality_assoc, Category.assoc,
    reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality]

/-- *The oriented local generator is natural in the coefficients*: the generator of
$`H_{n+1}(M, M \setminus \{x\}; R)` corresponding to an element of {lean}`R` goes, under the map
induced by a morphism of coefficients {lean}`ψ`, to the generator corresponding to its image under
{lean}`ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) =
      ψ ≫ (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

section NormedSpace

variable {N F : Type w} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- *The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients*: the class corresponding to $`r` goes, under the map induced by a morphism of
coefficients {lean}`ψ`, to the class corresponding to $`\psi r`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      ψ ≫ (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).inv := by
  rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    localHomologyPointClass_coefficient_naturality]

/-- *The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients*: the identification $`H_0(M, M \setminus \{x\}; R) \cong R` carries the map
induced by a morphism of coefficients $`\psi : R \longrightarrow R'` to {lean}`ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 ≫
        (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).hom =
      (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom ≫ ψ := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality]

/-- *The local homology isomorphism selected by an orientation is natural in the coefficients.* For
an orientation {lean}`ω` of {lean}`F` of dimension {lean}`d`, the identification
$`H_d(F, F \setminus \{0\}; R) \cong R` selected by {lean}`ω` carries the map induced by a morphism
of coefficients $`\psi : R \longrightarrow R'` to {lean}`ψ`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_hom_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d ≫
        (Orientation.localHomologyIso R' ω hF).hom =
      (Orientation.localHomologyIso R ω hF).hom ≫ ψ := by
  match d, ω, hF with
  | 0, ω, hF =>
    -- In dimension `0` both orientations select the augmentation, up to sign.
    have hpos : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ 0 ≫
        (Orientation.localHomologyIso R' positiveOrientation hF).hom =
        (Orientation.localHomologyIso R positiveOrientation hF).hom ≫ ψ := by
      rw [Orientation.localHomologyIso_positiveOrientation,
        Orientation.localHomologyIso_positiveOrientation,
        singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality]
    have hcard : Nat.card (Fin 0) = finrank ℝ F := by simp [hF]
    rcases ω.eq_or_eq_neg positiveOrientation hcard with rfl | rfl
    · exact hpos
    · rw [Orientation.localHomologyIso_neg_hom, Orientation.localHomologyIso_neg_hom,
        Preadditive.comp_neg, Preadditive.neg_comp, hpos]
  | n + 1, ω, hF =>
    let L : F ≃L[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))) :=
      ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm)
    rw [Orientation.localHomologyIso_eq R ω hF L, Orientation.localHomologyIso_eq R' ω hF L,
      Iso.trans_hom, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
      TopPair.singularHomologyMapIso_hom, Category.assoc,
      ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

/-- The inverse of the local homology isomorphism selected by an orientation is natural in the
coefficients: the class corresponding to $`r` goes to the class corresponding to $`\psi r`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_inv_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (Orientation.localHomologyIso R ω hF).inv ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d =
      ψ ≫ (Orientation.localHomologyIso R' ω hF).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Orientation.localHomologyIso_hom_coefficient_naturality]

end NormedSpace

end TauCeti

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- *Local orientations read with coefficients $`\mathbb{Z}`.* The local orientation selected by an
oriented chart, a class of the local homology with coefficients {lean}`ULift ℤ`, is carried by the
change of coefficients to $`\mathbb{Z}` to the generator of
$`H_{n+1}(M, M \setminus \{x\}; \mathbb{Z})` selected by the same oriented chart. -/
theorem _root_.OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom
        (φ.localOrientationOfOrientedChart hx o hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ) φ hx o hE).inv 1 := by
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    TopPair.uliftIntSingularHomologyIso_hom,
    ← ConcreteCategory.comp_apply,
    singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]

/-- *Local orientations of vector spaces read with coefficients $`\mathbb{Z}`.* For an orientation
{lean}`ω` of a real inner product space {lean}`E` of dimension $`n + 1`, the change of coefficients
from {lean}`ULift ℤ` to $`\mathbb{Z}` carries the local orientation {lean}`ω.localOrientation` to
the generator of $`H_{n+1}(E, E \setminus \{0\}; \mathbb{Z})` selected by {lean}`ω` in the identity
chart. -/
theorem _root_.Orientation.uliftIntSingularHomologyIso_hom_localOrientation {n : ℕ}
    (ω : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom (ω.localOrientation hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ)
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.mem_refl_source 0) ω hE).inv 1 := by
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]
  exact OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    _ _ ω hE

end TauCeti

/-! ### Coefficient extension -/

namespace TauCeti

open scoped TensorProduct

section CoefficientExtension

variable {M : Type u} [TopologicalSpace M] (N : ModuleCat.{u} ℤ) (S : Set M) (k : ℕ)

/-- *Coefficient extension for constant coefficients.* For a module {lean}`N` over $`\mathbb{Z}`,
the map $`N \otimes H_k(M, M \setminus S; \mathbb{Z}) \longrightarrow H_k(M, M \setminus S; N)`
sending $`a \otimes c` to the image of $`c` under the map of coefficients
$`\mathbb{Z} \longrightarrow N`, $`1 \mapsto a`: on chains, an integral chain is multiplied by $`a`.
It is stated as an additive map, since the two $`\mathbb{Z}`-module structures of a tensor product
over $`\mathbb{Z}` are not definitionally equal. -/
def localHomologyCoefficientExtension :
    N ⊗[ℤ] localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k →+
      localHomology (A := ModuleCat.{u} ℤ) N S k :=
  let G : N →+ (localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k →+
      localHomology (A := ModuleCat.{u} ℤ) N S k) :=
    AddMonoidHom.mk' (fun a ↦ (TopPair.singularHomologyCoefficientMap (uliftIntHom a)
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom.toAddMonoidHom) fun a b ↦
        AddMonoidHom.ext fun c ↦ by
          rw [uliftIntHom_add, TopPair.singularHomologyCoefficientMap_add, ModuleCat.hom_add,
            AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
            LinearMap.toAddMonoidHom_coe, LinearMap.add_apply]
  TensorProduct.liftAddHom G fun r a c ↦ by
    -- `a ↦ G a c` is additive, so it commutes with the action of `ℤ`, and each `G a` is linear.
    have hG (a c) : G a c = (TopPair.singularHomologyCoefficientMap (uliftIntHom a)
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom c := by
      simp only [G, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe]
    have h := map_intCast_smul ((AddMonoidHom.eval c).comp G) ℤ ℤ r a
    simp only [Int.cast_id, AddMonoidHom.comp_apply, AddMonoidHom.eval_apply_apply] at h
    rw [h, hG, hG]
    exact ((TopPair.singularHomologyCoefficientMap (uliftIntHom a)
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom.map_smul r c).symm

@[simp]
lemma localHomologyCoefficientExtension_tmul (a : N)
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k) :
    localHomologyCoefficientExtension N S k (a ⊗ₜ c) =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap
        (uliftIntHom a) k c :=
  -- `TensorProduct.liftAddHom` is its bilinear map on pure tensors by definition.
  (rfl)

variable [T2Space M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- The identification $`H_d(M, M \setminus \{x\}; R) \cong R` read through the chart at {lean}`x`
and an orientation of {lean}`E`, natural in the coefficients. -/
private def localHomologyIsoOfChart {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    (R : ModuleCat.{u} ℤ) : localHomology (A := ModuleCat.{u} ℤ) R ({x} : Set M) d ≅ R :=
  singularHomologyComplSingletonIsoOfChart R (chartAt E x) (mem_chart_source E x) d ≪≫
    TopPair.singularHomologyMapIso R (TopPair.ofSubsetIso (X := TopCat.of E) (Y := TopCat.of E)
      (B := ({chartAt E x x}ᶜ : Set E)) (B' := ({0}ᶜ : Set E))
      (Homeomorph.subRight (chartAt E x x)) fun y ↦ by simp [sub_eq_zero]) d ≪≫
    Orientation.localHomologyIso R (Module.finBasisOfFinrankEq ℝ E hd).orientation hd

private lemma localHomologyIsoOfChart_hom_naturality {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    {R R' : ModuleCat.{u} ℤ} (f : R ⟶ R') :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap f d ≫
        (localHomologyIsoOfChart hd x R').hom =
      (localHomologyIsoOfChart hd x R).hom ≫ f := by
  simp only [localHomologyIsoOfChart, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    Category.assoc]
  rw [singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality_assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    Orientation.localHomologyIso_hom_coefficient_naturality]

/-- *Coefficient extension is bijective in the top degree.* On a manifold {lean}`M` of dimension
{lean}`d`, the local homology $`H_d(M, M \setminus \{x\}; \mathbb{Z})` is infinite cyclic, and the
coefficient extension
$`N \otimes H_d(M, M \setminus \{x\}; \mathbb{Z}) \longrightarrow H_d(M, M \setminus \{x\}; N)` is
an isomorphism for every module {lean}`N` over $`\mathbb{Z}`. -/
theorem bijective_localHomologyCoefficientExtension {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    Function.Bijective (localHomologyCoefficientExtension N ({x} : Set M) d) := by
  let ψ := localHomologyIsoOfChart hd x
  let e := (TensorProduct.congr (LinearEquiv.refl ℤ N)
      ((ψ (ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv.trans
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)))).trans
    ((TensorProduct.rid ℤ N).trans (ψ N).toLinearEquiv.symm)
  suffices h : ⇑(localHomologyCoefficientExtension N ({x} : Set M) d) = ⇑e from
    h ▸ e.bijective
  funext t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul a c =>
    rw [localHomologyCoefficientExtension_tmul]
    apply (ψ N).toLinearEquiv.injective
    have hn := ConcreteCategory.congr_hom (localHomologyIsoOfChart_hom_naturality hd x
      (uliftIntHom a)) c
    simp only [ConcreteCategory.comp_apply] at hn
    have hψ (z : N) : (ψ N).hom ((ψ N).toLinearEquiv.symm z) = z :=
      (ψ N).toLinearEquiv.apply_symm_apply z
    simp only [Iso.toLinearEquiv_apply, e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.rid_tmul, ULift.moduleEquiv_apply, hψ]
    rw [hn, uliftIntHom_apply]
    exact (Int.cast_smul_eq_zsmul ℤ _ a).symm

end CoefficientExtension

end TauCeti
