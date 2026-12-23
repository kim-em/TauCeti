/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.BumpFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Bundle-valued homogeneous symbols lifted from a factor to a product, cut off near an axis

Let $`M_1` and $`M_2` be manifolds modelled on $`\mathbb{R}^{n1}` and $`\mathbb{R}^{n2}`, charted on
$`\mathbb{R}^{n1+n2}` by products of charts ({name}`TauCeti.prodEuclideanChartedSpace`), and let
$`E`, $`F` be complex vector bundles over $`M_1` and $`G`, $`H` complex vector bundles over $`M_2`,
all with finite-dimensional model fibres. A covector $`\zeta` of $`M_1 \times M_2` at $`(x, y)` has
the components $`\xi` on $`T_x M_1` and $`\eta` on $`T_y M_2` ({name}`TauCeti.prodCotangentFst`,
{name}`TauCeti.prodCotangentSnd`).

A smooth homogeneous $`\operatorname{Hom}(E, F)`-valued symbol $`s(x, \xi)` of degree $`m` on $`M_1`
({name}`TauCeti.sectionHomogeneousCotangentSymbols`), such as the principal symbol of an operator
$`P : \Gamma(E) \to \Gamma(F)`, acts on the external tensor products
$`E \boxtimes G \to F \boxtimes G` over $`M_1 \times M_2` as $`s(x, \xi) \otimes 1`. As for scalar
functions ({name}`TauCeti.conicCutoffFstCotangentSymbol`), this lift need not be smooth along the
nonzero covectors with $`\xi = 0`, and the remedy is a conic cutoff. For smooth positively
homogeneous $`q_1` on $`T\cdot M_1` and $`q_2` on $`T\cdot M_2` of a common degree $`k > 0`,
positive at nonzero covectors, such as the squared norms of covectors for Riemannian metrics, and a
conic cutoff $`\chi` ({name}`TauCeti.ConicCutoff`), the *cut-off lift*

$`((x, y), \zeta) \mapsto \chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi) \otimes 1_{G_y}`

({forward}`TauCeti.sectionConicCutoffFstCotangentSymbol`) is a smooth homogeneous
$`\operatorname{Hom}(E \boxtimes G, F \boxtimes G)`-valued symbol of degree $`m` on
$`M_1 \times M_2`
({forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`). It
is $`s(x, \xi) \otimes 1` on the cone $`q_2(y, \eta) \le q_1(x, \xi)` minus the zero covector
({forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_of_le`). Likewise a smooth homogeneous
$`\operatorname{Hom}(G, H)`-valued symbol $`s(y, \eta)` on $`M_2` lifts to
$`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta))) 1_{E_x} \otimes s(y, \eta)` on
$`E \boxtimes G \to E \boxtimes H` ({forward}`TauCeti.sectionConicCutoffSndCotangentSymbol`,
{forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`,
{forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_of_le`). The bundle on which a lift acts
trivially must be smooth, since its coordinate changes enter the readings of the lift.

The cut-off lifts are *invariant* under products $`h = (h_1, h_2)` of diffeomorphisms of $`M_1` and
$`M_2` ({name}`Diffeomorph.prodCongrProdEuclidean`) when their data are: if $`q_1`, $`q_2` are
invariant under $`h_1`, $`h_2`, and $`s` is invariant for fibre maps
$`A(x) : F(h_1^{-1}(x)) \to F(x)`, $`B(x) : E(x) \to E(h_1^{-1}(x))`,
$`A x \circ s(h_1^{-1} x, \xi \circ dh_1) \circ B x = s(x, \xi)`, while the fibre maps
$`C(y) : G(h_2^{-1}(y)) \to G(y)` and $`D(y) : G(y) \to G(h_2^{-1}(y))` of the other factor satisfy
$`C y \circ D y = 1`, then
$`(A \otimes C) \circ \operatorname{lift}(h^{-1}(p), \zeta \circ dh) \circ (B \otimes D) = \operatorname{lift}(p, \zeta)`
({forward}`TauCeti.map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean`, and
{forward}`TauCeti.map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean` for the
second factor). For actions of groups $`G_1` on $`M_1` and $`G_2` on $`M_2` by diffeomorphisms,
combined by {name}`Diffeomorph.prodCongrProdEuclideanHom`, this is invariance under
$`G_1 \times G_2` in the form that Haar averaging asks of a principal symbol before quantizing it to
an equivariant operator
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Invariant")}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`).
It holds because pulling a covector back along $`h` pulls back its two components along $`h_1` and
$`h_2` ({name}`TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`).

The uncut lifts $`s(x, \xi) \otimes 1` and $`1 \otimes s(y, \eta)`
({forward}`TauCeti.sectionLiftFstCotangentSymbol`, {forward}`TauCeti.sectionLiftSndCotangentSymbol`)
are homogeneous of the degree of $`s`, vanish at the zero covector, and for $`s` of positive degree
are continuous on the whole cotangent bundle of $`M_1 \times M_2`: their readings in
trivializations, through cutoffs supported in the base sets, are continuous in every chart
({forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`,
{forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`). The cut-off
lifts are the uncut lifts multiplied by their cutoffs
({forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_eq_smul`,
{forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_eq_smul`).

These are the four entries $`\sigma_P \otimes 1`, $`-(1 \otimes \sigma_Q^*)`, $`1 \otimes \sigma_Q`
and $`\sigma_P^* \otimes 1` of the cut-off product symbol $`A_{\chi}` of two elliptic operators
$`P : \Gamma(E_0) \to \Gamma(E_1)` on $`M_1` and $`Q : \Gamma(F_0) \to \Gamma(F_1)` on $`M_2`, from
$`E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1` to $`E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1`, read
on the cotangent bundle of $`M_1 \times M_2`; on Euclidean spaces that symbol is
{name}`TauCeti.HomogeneousSymbol.externalProduct`. The uncut lifts are the entries of the continuous
product symbol $`A`, and the straight line from $`A` to $`A_{\chi}` interpolates each cutoff from
$`1` to its value; continuity of the uncut lifts is what makes it a continuous homotopy of principal
symbols, the kind along which the index is invariant
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index.ContinuousHomotopy")}`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`).
On Euclidean spaces this homotopy is {name}`TauCeti.HomogeneousSymbol.externalProductHomotopy`.

## The proof

Every trivialization of $`E \boxtimes G` in its atlas is induced by trivializations $`t` of $`E` and
$`t_2` of $`G` ({name}`TauCeti.ExternalTensor.exists_eq_externalTensor`), and it reads
$`u \otimes w` as $`t u \otimes t_2 w`. So in trivializations $`t \boxtimes t_2` of $`E \boxtimes G`
and $`t' \boxtimes t_2'` of $`F \boxtimes G`, the lift of $`s` sends the frame vector
$`t^{-1} b_i \otimes t_2^{-1} c_j` to
$`\chi(\ldots) t'(s(x, \xi) (t^{-1} b_i)) \otimes t_2'(t_2^{-1} c_j)`. Expanding the first factor in
a basis $`(b'_k)`, every reading of the lift is a finite sum of products of

* the cut-off lifts $`\chi(\ldots)\, b'^*_k(t'(s(x, \xi)(t^{-1}(b_i))))` of readings of $`s`, smooth
  homogeneous functions on the cotangent bundle of $`M_1 \times M_2` by
  {name}`TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`, and
* the coordinate changes $`y \mapsto t_2'(t_2^{-1} c_j)` of $`G`, smooth on the overlap of the base
  sets.

Near each point the readings of $`s` are taken through a cutoff on $`M_1` equal to $`1` there, as
the definition of {name}`TauCeti.sectionHomogeneousCotangentSymbols` asks, and smoothness at that
point is all that {name}`TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt` needs.
For the uncut lift the same expansion has the uncut lifts of the readings of $`s` in place of the
cut-off ones; these are continuous by
{name}`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`, which gives continuity.

## Main definitions

* {forward}`TauCeti.sectionLiftFstCotangentSymbol` applied to $`G` and $`s`,
  {forward}`TauCeti.sectionLiftSndCotangentSymbol` applied to $`E` and $`s`: the lifts
  $`s \otimes 1` and $`1 \otimes s` of a bundle-valued function on the cotangent bundle of a factor
  to the external tensor products.
* {forward}`TauCeti.sectionConicCutoffFstCotangentSymbol` applied to $`G`, $`\chi`, $`q_1`,
  $`q_2` and $`s`, {forward}`TauCeti.sectionConicCutoffSndCotangentSymbol` applied to $`E`,
  $`\chi`, $`q_1`, $`q_2` and $`s`: the cut-off lifts of a bundle-valued function on the
  cotangent bundle of a factor to the external tensor products.

## Main results

* {forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`,
  {forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`:
  the cut-off lifts of smooth homogeneous symbols are smooth homogeneous symbols on
  $`M_1 \times M_2`.
* {forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_of_le`,
  {forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_of_le`: on the cone where its cutoff is
  $`1`, a cut-off lift is the uncut lift $`s \otimes 1`, respectively $`1 \otimes s`.
* {forward}`TauCeti.map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean`,
  {forward}`TauCeti.map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean`: the
  cut-off lifts of invariant data are invariant under products of diffeomorphisms.
* {forward}`TauCeti.sectionLiftFstCotangentSymbol_smul`,
  {forward}`TauCeti.sectionLiftSndCotangentSymbol_smul`: the uncut lifts of homogeneous symbols are
  homogeneous.
* {forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`,
  {forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`: the uncut
  lifts of smooth homogeneous symbols of positive degree are continuous on the cotangent bundle of
  $`M_1 \times M_2`.
* {forward}`TauCeti.sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap`,
  {forward}`TauCeti.sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap`: the cut-off lifts are
  affine in the cutoff, along convex combinations of conic cutoffs
  ({name}`TauCeti.ConicCutoff.lineMap`).

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols) and §9, pp. 526–530 (the external product of
  elliptic operators).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Bundle Module Set Filter
open scoped ContDiff Manifold Topology TensorProduct

namespace TauCeti

/-- A coordinate change of a smooth complex vector bundle {lean}`X` over {lean}`N`, read at a fixed
vector {lean}`u` of the model fibre and paired with a functional {lean}`L`, along a map {lean}`f`
into {lean}`N` that is smooth at {lean}`z`: $`z \mapsto L(t'(t^{-1} u))` at {lean}`f z` is smooth at
{lean}`z` when {lean}`f z` lies over the base sets of {lean}`t` and {lean}`t'`. -/
private theorem contDiffAt_continuousLinearMapAt_symm_comp {d n' : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : N → Type*} [TopologicalSpace (TotalSpace U X)] [∀ y, AddCommGroup (X y)]
    [∀ y, Module ℂ (X y)] [∀ y, Module ℝ (X y)] [∀ y, TopologicalSpace (X y)] [FiberBundle U X]
    [VectorBundle ℂ U X] [VectorBundle ℝ U X] [ContMDiffVectorBundle ∞ U X 𝓘(ℝ, CoordinateSpace n')]
    (t t' : Trivialization U (π U X)) [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    (L : U →L[ℂ] ℂ) (u : U) {f : CoordinateSpace d → N} {z : CoordinateSpace d}
    (hf : ContMDiffAt 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace n') ∞ f z)
    (hz : f z ∈ t.baseSet ∩ t'.baseSet) :
    ContDiffAt ℝ ∞ (fun z ↦ L (t'.continuousLinearMapAt ℂ (f z) (t.symm (f z) u))) z := by
  have h : ContMDiffOn 𝓘(ℝ, CoordinateSpace n') 𝓘(ℝ, ℂ) ∞
      (fun y ↦ L (t'.continuousLinearMapAt ℂ y (t.symm y u))) (t.baseSet ∩ t'.baseSet) :=
    ((L.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
      (t.contMDiffOn_continuousLinearMapAt_symmL t' u)).congr fun y hy ↦ by
        rw [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          t.symmL_apply (R := ℂ) hy.1]
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun y ↦
    L (t'.continuousLinearMapAt ℂ y (t.symm y u))) z
    (h.contMDiffAt ((t.open_baseSet.inter t'.open_baseSet).mem_nhds hz)) hf)

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M₁ → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M₁ → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {G : M₂ → Type*} [TopologicalSpace (TotalSpace V₂ G)] [∀ y, AddCommGroup (G y)]
  [∀ y, Module ℂ (G y)] [∀ y, TopologicalSpace (G y)] [FiberBundle V₂ G] [VectorBundle ℂ V₂ G]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {H : M₂ → Type*} [TopologicalSpace (TotalSpace W₂ H)] [∀ y, AddCommGroup (H y)]
  [∀ y, Module ℂ (H y)] [∀ y, TopologicalSpace (H y)] [FiberBundle W₂ H] [VectorBundle ℂ W₂ H]

attribute [local instance] prodEuclideanChartedSpace

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-! ### The lifts -/

variable (G) in
/-- The *lift* of a $`\operatorname{Hom}(E, F)`-valued function {lean}`s` on the cotangent bundle of
the first factor {lean}`M₁` to the external tensor products $`E \boxtimes G \to F \boxtimes G` over
$`M_1 \times M_2`: at a covector {lean}`ζ` with component $`\xi` on {lean}`M₁`, it is
$`s(x, \xi) \otimes 1`. For a smooth homogeneous {lean}`s` of positive degree it is continuous
({forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol`), but it need
not be smooth along the nonzero covectors with $`\xi = 0`. -/
def sectionLiftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ F G p :=
  (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2)

variable (E) in
/-- The *lift* of a $`\operatorname{Hom}(G, H)`-valued function {lean}`s` on the cotangent bundle of
the second factor {lean}`M₂` to the external tensor products $`E \boxtimes G \to E \boxtimes H` over
$`M_1 \times M_2`: at a covector {lean}`ζ` with component $`\eta` on {lean}`M₂`, it is
$`1 \otimes s(y, \eta)`. For a smooth homogeneous {lean}`s` of positive degree it is continuous
({forward}`TauCeti.continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol`), but it need
not be smooth along the nonzero covectors with $`\eta = 0`. -/
def sectionLiftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E H p :=
  (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor is $`s(x, \xi) \otimes 1`. -/
theorem sectionLiftFstCotangentSymbol_def
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionLiftFstCotangentSymbol G s p ζ = (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The lift from the second factor is $`1 \otimes s(y, \eta)`. -/
theorem sectionLiftSndCotangentSymbol_def
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionLiftSndCotangentSymbol E s p ζ = (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor sends $`u \otimes w` to $`s(x, \xi) u \otimes w`. -/
@[simp]
theorem sectionLiftFstCotangentSymbol_tmul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionLiftFstCotangentSymbol G s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] w : ExternalTensor ℂ F G p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The lift from the second factor sends $`u \otimes w` to $`u \otimes s(y, \eta) w`. -/
@[simp]
theorem sectionLiftSndCotangentSymbol_tmul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionLiftSndCotangentSymbol E s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) w : ExternalTensor ℂ E H p) :=
  (rfl)

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- The lift from the first factor of a homogeneous symbol of degree {lean}`m` is homogeneous of
degree {lean}`m`. -/
theorem sectionLiftFstCotangentSymbol_smul [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] {m : ℝ}
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionLiftFstCotangentSymbol G s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionLiftFstCotangentSymbol G s p ζ := by
  rw [sectionLiftFstCotangentSymbol_def, sectionLiftFstCotangentSymbol_def, prodCotangentFst_smul,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc]
  exact LinearMap.rTensor_smul _ _ _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- The lift from the second factor of a homogeneous symbol of degree {lean}`m` is homogeneous of
degree {lean}`m`. -/
theorem sectionLiftSndCotangentSymbol_smul [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] {m : ℝ}
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionLiftSndCotangentSymbol E s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionLiftSndCotangentSymbol E s p ζ := by
  rw [sectionLiftSndCotangentSymbol_def, sectionLiftSndCotangentSymbol_def, prodCotangentSnd_smul,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc]
  exact LinearMap.lTensor_smul _ _ _

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- At the zero covector the lift from the first factor of a homogeneous symbol is $`0`. -/
theorem sectionLiftFstCotangentSymbol_zero [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] {m : ℝ}
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂) :
    sectionLiftFstCotangentSymbol G s p
      (0 : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) = 0 := by
  rw [sectionLiftFstCotangentSymbol_def, prodCotangentFst_zero (n₁ := n₁) (n₂ := n₂),
    apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  exact LinearMap.rTensor_zero _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- At the zero covector the lift from the second factor of a homogeneous symbol is $`0`. -/
theorem sectionLiftSndCotangentSymbol_zero [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] {m : ℝ}
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂) :
    sectionLiftSndCotangentSymbol E s p
      (0 : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) = 0 := by
  rw [sectionLiftSndCotangentSymbol_def, prodCotangentSnd_zero (n₁ := n₁) (n₂ := n₂),
    apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  exact LinearMap.lTensor_zero _

/-! ### The cut-off lifts -/

variable (G) in
/-- The *cut-off lift* of a $`\operatorname{Hom}(E, F)`-valued function {lean}`s` on the cotangent
bundle of the first factor {lean}`M₁` to the external tensor products
$`E \boxtimes G \to F \boxtimes G` over $`M_1 \times M_2`: at a covector {lean}`ζ` with components
$`\xi` on {lean}`M₁` and $`\eta` on {lean}`M₂`, it is
$`\chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi) \otimes 1`. The cutoff is that of
{name}`TauCeti.conicCutoffFstCotangentSymbol`: for homogeneous {lean}`q₁`, {lean}`q₂` of a common
positive degree, positive at nonzero covectors, it vanishes near the nonzero covectors with
$`\xi = 0`, and it is $`0` at the zero covector. -/
def sectionConicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ F G p :=
  (χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
    (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2)

variable (E) in
/-- The *cut-off lift* of a $`\operatorname{Hom}(G, H)`-valued function {lean}`s` on the cotangent
bundle of the second factor {lean}`M₂` to the external tensor products
$`E \boxtimes G \to E \boxtimes H` over $`M_1 \times M_2`: at a covector {lean}`ζ` with components
$`\xi` on {lean}`M₁` and $`\eta` on {lean}`M₂`, it is
$`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta))) 1 \otimes s(y, \eta)`. The cutoff is that of
{name}`TauCeti.conicCutoffSndCotangentSymbol`. -/
def sectionConicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E H p :=
  (χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
    (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is $`\chi(q_1 / (q_1 + q_2)) s(x, \xi) \otimes 1`. -/
theorem sectionConicCutoffFstCotangentSymbol_def
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is $`\chi(q_2 / (q_1 + q_2)) 1 \otimes s(y, \eta)`. -/
theorem sectionConicCutoffSndCotangentSymbol_def
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor sends $`u \otimes w` to
$`\chi(q_1 / (q_1 + q_2)) s(x, \xi) u \otimes w`. -/
@[simp]
theorem sectionConicCutoffFstCotangentSymbol_tmul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] w : ExternalTensor ℂ F G p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor sends $`u \otimes w` to
$`\chi(q_2 / (q_1 + q_2)) u \otimes s(y, \eta) w`. -/
@[simp]
theorem sectionConicCutoffSndCotangentSymbol_tmul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) (u : E p.1)
    (w : G p.2) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E G p) =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) w : ExternalTensor ℂ E H p) :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is the lift $`s(x, \xi) \otimes 1` multiplied by the
cutoff $`\chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta)))`. -/
theorem sectionConicCutoffFstCotangentSymbol_eq_smul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        sectionLiftFstCotangentSymbol G s p ζ :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is the lift $`1 \otimes s(y, \eta)` multiplied by the
cutoff $`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta)))`. -/
theorem sectionConicCutoffSndCotangentSymbol_eq_smul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
        sectionLiftSndCotangentSymbol E s p ζ :=
  (rfl)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- On the cone $`0 \le q_2(y, \eta) \le q_1(x, \xi)` with $`q_1(x, \xi) > 0`, the cut-off lift of
{lean}`s` from the first factor is $`s(x, \xi) \otimes 1`. -/
theorem sectionConicCutoffFstCotangentSymbol_of_le
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ =
      (s p.1 (prodCotangentFst p ζ)).rTensor (G p.2) := by
  rw [sectionConicCutoffFstCotangentSymbol_def, χ.apply_eq_one_of_one_div_two_le,
    Complex.ofReal_one, one_smul]
  rw [le_div_iff₀ (by linarith)]
  linarith

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- On the cone $`0 \le q_1(x, \xi) \le q_2(y, \eta)` with $`q_2(y, \eta) > 0`, the cut-off lift of
{lean}`s` from the second factor is $`1 \otimes s(y, \eta)`. -/
theorem sectionConicCutoffSndCotangentSymbol_of_le
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ =
      (s p.2 (prodCotangentSnd p ζ)).lTensor (E p.1) := by
  rw [sectionConicCutoffSndCotangentSymbol_def, χ.apply_eq_one_of_one_div_two_le,
    Complex.ofReal_one, one_smul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ### Invariance under products of diffeomorphisms -/

section Invariance

variable (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- *Transport of the cut-off lift from the first factor.* Let {lean}`ζ'` be a covector at
{lean}`p'` and {lean}`ζ` one at {lean}`p`, with the same values of {lean}`q₁` and {lean}`q₂` on
their components. If linear maps {lean}`A : F p'.1 → F p.1`, {lean}`B : E p.1 → E p'.1` carry
{lean}`s` at the first component of {lean}`ζ'` to {lean}`s` at that of {lean}`ζ`, and
{lean}`C : G p'.2 → G p.2`, {lean}`D : G p.2 → G p'.2` satisfy $`C \circ D = 1`, then $`A \otimes C`
and $`B \otimes D` carry the cut-off lift at {lean}`ζ'` to the cut-off lift at {lean}`ζ`. -/
private theorem map_sectionConicCutoffFstCotangentSymbol_map
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : F p'.1 →ₗ[ℂ] F p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : G p'.2 →ₗ[ℂ] G p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hCD : ∀ w, C (D w) = w)
    (hs : ∀ u, A (s p'.1 (prodCotangentFst p' ζ') (B u)) = s p.1 (prodCotangentFst p ζ) u)
    (hq₁ : q₁ p'.1 (prodCotangentFst p' ζ') = q₁ p.1 (prodCotangentFst p ζ))
    (hq₂ : q₂ p'.2 (prodCotangentSnd p' ζ') = q₂ p.2 (prodCotangentSnd p ζ))
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p' ζ' (TensorProduct.map B D w)) =
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ w := by
  suffices h : (TensorProduct.map A C : ExternalTensor ℂ F G p' →ₗ[ℂ] ExternalTensor ℂ F G p) ∘ₗ
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p' ζ' ∘ₗ
        (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p') =
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ from LinearMap.congr_fun h w
  refine ExternalTensor.linearMap_ext fun u v ↦ ?_
  -- The maps `A ⊗ C` and `B ⊗ D` act on pure tensors of the pullback fibres of `E ⊠ G`, so their
  -- action `TensorProduct.map_tmul` is applied with the fibres stated explicitly.
  have hBD : (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p')
      (u ⊗ₜ[ℂ] v) = (B u ⊗ₜ[ℂ] D v : ExternalTensor ℂ E G p') := TensorProduct.map_tmul B D u v
  have hAC : (TensorProduct.map A C : ExternalTensor ℂ F G p' →ₗ[ℂ] ExternalTensor ℂ F G p)
      (s p'.1 (prodCotangentFst p' ζ') (B u) ⊗ₜ[ℂ] D v) =
        (s p.1 (prodCotangentFst p ζ) u ⊗ₜ[ℂ] v : ExternalTensor ℂ F G p) :=
    (TensorProduct.map_tmul A C _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) (hs u) (hCD v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hBD, sectionConicCutoffFstCotangentSymbol_tmul,
    map_smul, hAC, hq₁, hq₂, sectionConicCutoffFstCotangentSymbol_tmul]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- *Invariance of the cut-off lift from the first factor.* Let {lean}`h₁` and {lean}`h₂` be
diffeomorphisms of {lean}`M₁` and {lean}`M₂`, read on the fibres through linear maps
$`A(x) : F(h_1^{-1}(x)) \to F(x)`, $`B(x) : E(x) \to E(h_1^{-1}(x))`,
$`C(y) : G(h_2^{-1}(y)) \to G(y)` and $`D(y) : G(y) \to G(h_2^{-1}(y))` with $`C y \circ D y = 1`.
If {lean}`s` is invariant, $`A x \circ s(h_1^{-1} x, \xi \circ dh_1) \circ B x = s(x, \xi)`, and
{lean}`q₁`, {lean}`q₂` are invariant under {lean}`h₁`, {lean}`h₂`, then the cut-off lift of
{lean}`s` is invariant under $`h = (h_1, h_2)` with the fibre maps $`A \otimes C` and
$`B \otimes D`:
$`(A \otimes C) \circ \operatorname{lift}(h^{-1}(p), \zeta \circ dh) \circ (B \otimes D) = \operatorname{lift}(p, \zeta)`.
-/
theorem map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, F (h₁.symm x) →ₗ[ℂ] F x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, G (h₂.symm y) →ₗ[ℂ] G y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hCD : ∀ y w, C y (D y w) = w)
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A x (s (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B x u)) = s x ξ u)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ w := by
  -- The components of the covector pulled back to `h⁻¹ p` are pulled back from those of `ζ`.
  have hFst := prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  have hSnd := prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hFst hSnd
  -- The point `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition, so the invariance hypotheses at
  -- `p.1` and `p.2` close the side conditions once the components are rewritten.
  exact map_sectionConicCutoffFstCotangentSymbol_map χ q₁ q₂ s
    (p' := (h₁.prodCongrProdEuclidean h₂).symm p) (A p.1) (B p.1) (C p.2) (D p.2) (hCD p.2)
    (fun u ↦ by rw [hFst]; exact hs p.1 _ u) (by rw [hFst]; exact hq₁ p.1 _)
    (by rw [hSnd]; exact hq₂ p.2 _) w

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- *Transport of the cut-off lift from the second factor.* Let {lean}`ζ'` be a covector at
{lean}`p'` and {lean}`ζ` one at {lean}`p`, with the same values of {lean}`q₁` and {lean}`q₂` on
their components. If linear maps {lean}`C : H p'.2 → H p.2`, {lean}`D : G p.2 → G p'.2` carry
{lean}`s` at the second component of {lean}`ζ'` to {lean}`s` at that of {lean}`ζ`, and
{lean}`A : E p'.1 → E p.1`, {lean}`B : E p.1 → E p'.1` satisfy $`A \circ B = 1`, then $`A \otimes C`
and $`B \otimes D` carry the cut-off lift at {lean}`ζ'` to the cut-off lift at {lean}`ζ`. -/
private theorem map_sectionConicCutoffSndCotangentSymbol_map
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    {p p' : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ζ' : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p' →L[ℝ] ℝ}
    (A : E p'.1 →ₗ[ℂ] E p.1) (B : E p.1 →ₗ[ℂ] E p'.1) (C : H p'.2 →ₗ[ℂ] H p.2)
    (D : G p.2 →ₗ[ℂ] G p'.2) (hAB : ∀ u, A (B u) = u)
    (hs : ∀ w, C (s p'.2 (prodCotangentSnd p' ζ') (D w)) = s p.2 (prodCotangentSnd p ζ) w)
    (hq₁ : q₁ p'.1 (prodCotangentFst p' ζ') = q₁ p.1 (prodCotangentFst p ζ))
    (hq₂ : q₂ p'.2 (prodCotangentSnd p' ζ') = q₂ p.2 (prodCotangentSnd p ζ))
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map A C
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p' ζ' (TensorProduct.map B D w)) =
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ w := by
  suffices h : (TensorProduct.map A C : ExternalTensor ℂ E H p' →ₗ[ℂ] ExternalTensor ℂ E H p) ∘ₗ
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p' ζ' ∘ₗ
        (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p') =
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ from LinearMap.congr_fun h w
  refine ExternalTensor.linearMap_ext fun u v ↦ ?_
  -- As for the first factor, `TensorProduct.map_tmul` is applied with the fibres stated
  -- explicitly.
  have hBD : (TensorProduct.map B D : ExternalTensor ℂ E G p →ₗ[ℂ] ExternalTensor ℂ E G p')
      (u ⊗ₜ[ℂ] v) = (B u ⊗ₜ[ℂ] D v : ExternalTensor ℂ E G p') := TensorProduct.map_tmul B D u v
  have hAC : (TensorProduct.map A C : ExternalTensor ℂ E H p' →ₗ[ℂ] ExternalTensor ℂ E H p)
      (B u ⊗ₜ[ℂ] s p'.2 (prodCotangentSnd p' ζ') (D v)) =
        (u ⊗ₜ[ℂ] s p.2 (prodCotangentSnd p ζ) v : ExternalTensor ℂ E H p) :=
    (TensorProduct.map_tmul A C _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) (hAB u) (hs v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hBD, sectionConicCutoffSndCotangentSymbol_tmul,
    map_smul, hAC, hq₁, hq₂, sectionConicCutoffSndCotangentSymbol_tmul]

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- *Invariance of the cut-off lift from the second factor.* Let {lean}`h₁` and {lean}`h₂` be
diffeomorphisms of {lean}`M₁` and {lean}`M₂`, read on the fibres through linear maps
$`A(x) : E(h_1^{-1}(x)) \to E(x)`, $`B(x) : E(x) \to E(h_1^{-1}(x))` with $`A x \circ B x = 1`, and
$`C(y) : H(h_2^{-1}(y)) \to H(y)`, $`D(y) : G(y) \to G(h_2^{-1}(y))`. If {lean}`s` is invariant,
$`C y \circ s(h_2^{-1} y, \eta \circ dh_2) \circ D y = s(y, \eta)`, and {lean}`q₁`, {lean}`q₂` are
invariant under {lean}`h₁`, {lean}`h₂`, then the cut-off lift of {lean}`s` is invariant under
$`h = (h_1, h_2)` with the fibre maps $`A \otimes C` and $`B \otimes D`:
$`(A \otimes C) \circ \operatorname{lift}(h^{-1}(p), \zeta \circ dh) \circ (B \otimes D) = \operatorname{lift}(p, \zeta)`.
-/
theorem map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean
    (A : ∀ x, E (h₁.symm x) →ₗ[ℂ] E x) (B : ∀ x, E x →ₗ[ℂ] E (h₁.symm x))
    (C : ∀ y, H (h₂.symm y) →ₗ[ℂ] H y) (D : ∀ y, G y →ₗ[ℂ] G (h₂.symm y))
    (hAB : ∀ x u, A x (B x u) = u)
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (hs : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C y (s (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D y w)) = s y η w)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : ExternalTensor ℂ E G p) :
    TensorProduct.map (A p.1) (C p.2)
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (TensorProduct.map (B p.1) (D p.2) w)) =
      sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ w := by
  -- The components of the covector pulled back to `h⁻¹ p` are pulled back from those of `ζ`.
  have hFst := prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  have hSnd := prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean h₁ h₂
    ((h₁.prodCongrProdEuclidean h₂).symm p) ζ
  rw [Diffeomorph.apply_symm_apply] at hFst hSnd
  -- As for the first factor, `h⁻¹ p` is `(h₁⁻¹ p.1, h₂⁻¹ p.2)` by definition.
  exact map_sectionConicCutoffSndCotangentSymbol_map χ q₁ q₂ s
    (p' := (h₁.prodCongrProdEuclidean h₂).symm p) (A p.1) (B p.1) (C p.2) (D p.2) (hAB p.1)
    (fun w ↦ by rw [hSnd]; exact hs p.2 _ w) (by rw [hFst]; exact hq₁ p.1 _)
    (by rw [hSnd]; exact hq₂ p.2 _) w

end Invariance

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor is affine in the cutoff: for the convex combination
$`\chi_s = (1 - s) \chi_0 + s \chi_1` of two conic cutoffs ({name}`TauCeti.ConicCutoff.lineMap`),
the lift for $`\chi_s` is $`(1 - s)` times the lift for {lean}`χ₀` plus {lean}`s` times the lift for
{lean}`χ₁`. -/
theorem sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (f : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffFstCotangentSymbol G (χ₀.lineMap χ₁ s) q₁ q₂ f p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionConicCutoffFstCotangentSymbol G χ₀ q₁ q₂ f p ζ +
        ((s : ℝ) : ℂ) • sectionConicCutoffFstCotangentSymbol G χ₁ q₁ q₂ f p ζ := by
  simp only [sectionConicCutoffFstCotangentSymbol_def, ConicCutoff.lineMap_apply,
    AffineMap.lineMap_apply_module, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, add_smul, mul_smul]
  -- Both sides now agree term by term; they differ only in that the scalar multiplications on the
  -- right are those of maps between the external tensor products, which are the tensor products
  -- of the fibres by definition (`TauCeti.ExternalTensor`).
  rfl

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- The cut-off lift from the second factor is affine in the cutoff: for the convex combination
$`\chi_s = (1 - s) \chi_0 + s \chi_1` of two conic cutoffs ({name}`TauCeti.ConicCutoff.lineMap`),
the lift for $`\chi_s` is $`(1 - s)` times the lift for {lean}`χ₀` plus {lean}`s` times the lift for
{lean}`χ₁`. -/
theorem sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (f : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionConicCutoffSndCotangentSymbol E (χ₀.lineMap χ₁ s) q₁ q₂ f p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionConicCutoffSndCotangentSymbol E χ₀ q₁ q₂ f p ζ +
        ((s : ℝ) : ℂ) • sectionConicCutoffSndCotangentSymbol E χ₁ q₁ q₂ f p ζ := by
  simp only [sectionConicCutoffSndCotangentSymbol_def, ConicCutoff.lineMap_apply,
    AffineMap.lineMap_apply_module, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, add_smul, mul_smul]
  -- Both sides now agree term by term; they differ only in that the scalar multiplications on the
  -- right are those of maps between the external tensor products, which are the tensor products
  -- of the fibres by definition (`TauCeti.ExternalTensor`).
  rfl

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] [∀ y, TopologicalSpace (G y)] in
/-- At the zero covector the cut-off lift from the first factor is $`0`. -/
private theorem sectionConicCutoffFstCotangentSymbol_apply_zero
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (p : M₁ × M₂) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p 0 = 0 := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [sectionConicCutoffFstCotangentSymbol_tmul, LinearMap.zero_apply]
  simp [hq₁0, hq₂0, χ.apply_eq_zero_of_le_one_div_four (t := 0) (by norm_num)]

omit [∀ x, TopologicalSpace (E x)] [∀ y, TopologicalSpace (G y)] [∀ y, TopologicalSpace (H y)] in
/-- At the zero covector the cut-off lift from the second factor is $`0`. -/
private theorem sectionConicCutoffSndCotangentSymbol_apply_zero
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (p : M₁ × M₂) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p 0 = 0 := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [sectionConicCutoffSndCotangentSymbol_tmul, LinearMap.zero_apply]
  simp [hq₁0, hq₂0, χ.apply_eq_zero_of_le_one_div_four (t := 0) (by norm_num)]

omit [FiniteDimensional ℂ V] [∀ y, TopologicalSpace (G y)] in
/-- The cut-off lift from the first factor of a homogeneous symbol of degree {lean}`m` is
homogeneous of degree {lean}`m`, since its cutoff ratio is homogeneous of degree $`0`. -/
private theorem sectionConicCutoffFstCotangentSymbol_smul [T2Space M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
    {k m : ℝ} (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  simp only [LinearMap.smul_apply, sectionConicCutoffFstCotangentSymbol_tmul,
    prodCotangentFst_smul, prodCotangentSnd_smul,
    div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₁ hq₂ hc,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc,
    ← ExternalTensor.smul_tmul']
  exact smul_comm _ _ _

omit [FiniteDimensional ℂ V₂] [∀ x, TopologicalSpace (E x)] in
/-- The cut-off lift from the second factor of a homogeneous symbol of degree {lean}`m` is
homogeneous of degree {lean}`m`, since its cutoff ratio is homogeneous of degree $`0`. -/
private theorem sectionConicCutoffSndCotangentSymbol_smul [T2Space M₂]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
    {k m : ℝ} (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p (c • ζ) =
      ((c ^ m : ℝ) : ℂ) • sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  simp only [LinearMap.smul_apply, sectionConicCutoffSndCotangentSymbol_tmul,
    prodCotangentFst_smul, prodCotangentSnd_smul, add_comm (q₁ _ _),
    div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₂ hq₁ hc,
    apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs _ _ hc,
    ExternalTensor.tmul_smul]
  exact smul_comm _ _ _

/-! ### Readings in frames -/

/-- The reading of the lift of {lean}`s` from the first factor in trivializations $`t \boxtimes t_2`
of $`E \boxtimes G` and $`t' \boxtimes t_2'` of $`F \boxtimes G`, through a cutoff {lean}`g`
supported in their base sets, at a vector {lean}`v` and a functional {lean}`ℓ`: at a point $`(x, y)`
where the cutoff {lean}`g₁` on {lean}`M₁` is $`1`, it is the finite sum over basis vectors
$`b_i \otimes c_j` and $`b'_k` of the coordinates of {lean}`v`, the coordinate changes
$`\mathcal{l}(b'_k \otimes t_2'(t_2^{-1} c_j))` of {lean}`G`, and the lifts of the readings
$`g_1^2\, b'^*_k(t'(s(x, \xi)(t^{-1}(b_i))))` of {lean}`s`. -/
private theorem mul_apply_sectionLiftFstCotangentSymbol_eq_sum
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₁ : M₁ → ℝ} {p : M₁ × M₂} (hp : g₁ p.1 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionLiftFstCotangentSymbol G s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
            t₂'.continuousLinearMapAt ℂ p.2 (t₂.symm p.2 (finBasis ℂ V₂ ij.2)))) *
          liftFstCotangentSymbol (fun x ξ ↦ ((g₁ x * g₁ x : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
              (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1))))) p ζ)) := by
  by_cases hgp : g p = 0
  · simp [hgp]
  obtain ⟨⟨hpt', hpt₂'⟩, hpt, hpt₂⟩ := hgT (subset_tsupport _ hgp)
  have hmem : p ∈ (t.externalTensor ℂ t₂).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hpt, hpt₂⟩
  -- `(u, w) ↦ ℓ (u ⊗ w)` is bilinear.
  have hβ : ∀ (u : W) (w : V₂), ℓ (ProjectiveTensor.mk (u ⊗ₜ[ℂ] w)) =
      (TensorProduct.mk ℂ W V₂).compr₂
        (ℓ.toLinearMap ∘ₗ (ProjectiveTensor.linearEquiv ℂ W V₂).symm.toLinearMap) u w := by
    simp
  conv_lhs => rw [← (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).sum_repr v,
    ← Trivialization.symmL_apply (R := ℂ) _ hmem]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  -- On the basis vector `bᵢ ⊗ cⱼ` the reading is `ℓ (t'(s(t⁻¹ bᵢ)) ⊗ t₂'(t₂⁻¹ cⱼ))`.
  rw [Trivialization.symmL_apply (R := ℂ) _ hmem, ProjectiveTensor.basis_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hpt, hpt₂⟩,
    sectionLiftFstCotangentSymbol_tmul,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hpt', hpt₂'⟩]
  conv_lhs => rw [← (finBasis ℂ W).sum_repr (t'.continuousLinearMapAt ℂ p.1 _)]
  simp only [hβ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    liftFstCotangentSymbol_apply, Finset.mul_sum, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, hp, mul_one, Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The reading of the lift of {lean}`s` from the second factor in trivializations
$`t \boxtimes t_2` of $`E \boxtimes G` and $`t' \boxtimes t_2'` of $`E \boxtimes H`, through a
cutoff {lean}`g` supported in their base sets, at a vector {lean}`v` and a functional {lean}`ℓ`: at
a point $`(x, y)` where the cutoff {lean}`g₂` on {lean}`M₂` is $`1`, it is the finite sum over basis
vectors $`b_i \otimes c_j` and $`c'_l` of the coordinates of {lean}`v`, the coordinate changes
$`\mathcal{l}(t'(t^{-1} b_i) \otimes c'_l)` of {lean}`E`, and the lifts of the readings
$`g_2^2\, c'^*_l(t_2'(s(y, \eta)(t_2^{-1}(c_j))))` of {lean}`s`. -/
private theorem mul_apply_sectionLiftSndCotangentSymbol_eq_sum
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₂ : M₂ → ℝ} {p : M₁ × M₂} (hp : g₂ p.2 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionLiftSndCotangentSymbol E s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ p.1 (t.symm p.1 (finBasis ℂ V ij.1))
            ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
          liftSndCotangentSymbol (fun y η ↦ ((g₂ y * g₂ y : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
              (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))) p ζ)) := by
  by_cases hgp : g p = 0
  · simp [hgp]
  obtain ⟨⟨hpt', hpt₂'⟩, hpt, hpt₂⟩ := hgT (subset_tsupport _ hgp)
  have hmem : p ∈ (t.externalTensor ℂ t₂).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hpt, hpt₂⟩
  -- `(u, w) ↦ ℓ (u ⊗ w)` is bilinear.
  have hβ : ∀ (u : V) (w : W₂), ℓ (ProjectiveTensor.mk (u ⊗ₜ[ℂ] w)) =
      (TensorProduct.mk ℂ V W₂).compr₂
        (ℓ.toLinearMap ∘ₗ (ProjectiveTensor.linearEquiv ℂ V W₂).symm.toLinearMap) u w := by
    simp
  conv_lhs => rw [← (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).sum_repr v,
    ← Trivialization.symmL_apply (R := ℂ) _ hmem]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  -- On the basis vector `bᵢ ⊗ cⱼ` the reading is `ℓ (t'(t⁻¹ bᵢ) ⊗ t₂'(s(t₂⁻¹ cⱼ)))`.
  rw [Trivialization.symmL_apply (R := ℂ) _ hmem, ProjectiveTensor.basis_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hpt, hpt₂⟩,
    sectionLiftSndCotangentSymbol_tmul,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hpt', hpt₂'⟩]
  conv_lhs => rw [← (finBasis ℂ W₂).sum_repr (t₂'.continuousLinearMapAt ℂ p.2 _)]
  simp only [hβ, map_sum, map_smul, smul_eq_mul, liftSndCotangentSymbol_apply,
    Finset.mul_sum, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, hp, mul_one,
    Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The reading of the cut-off lift of {lean}`s` from the first factor in trivializations
$`t \boxtimes t_2` of $`E \boxtimes G` and $`t' \boxtimes t_2'` of $`F \boxtimes G`, through a
cutoff {lean}`g` supported in their base sets, at a vector {lean}`v` and a functional {lean}`ℓ`: at
a point $`(x, y)` where the cutoff {lean}`g₁` on {lean}`M₁` is $`1`, it is the finite sum over basis
vectors $`b_i \otimes c_j` and $`b'_k` of the coordinates of {lean}`v`, the coordinate changes
$`\mathcal{l}(b'_k \otimes t_2'(t_2^{-1} c_j))` of {lean}`G`, and the cut-off lifts of the readings
$`g_1^2\, b'^*_k(t'(s(x, \xi)(t^{-1}(b_i))))` of {lean}`s`. -/
private theorem mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₁ : M₁ → ℝ} {p : M₁ × M₂} (hp : g₁ p.1 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
            t₂'.continuousLinearMapAt ℂ p.2 (t₂.symm p.2 (finBasis ℂ V₂ ij.2)))) *
          conicCutoffFstCotangentSymbol χ q₁ q₂ (fun x ξ ↦ ((g₁ x * g₁ x : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
              (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1))))) p ζ)) := by
  rw [sectionConicCutoffFstCotangentSymbol_eq_smul, LinearMap.smul_apply, map_smul, map_smul,
    smul_eq_mul, mul_left_comm,
    mul_apply_sectionLiftFstCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hp ζ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conicCutoffFstCotangentSymbol_eq_mul]
  ring

/-- The reading of the cut-off lift of {lean}`s` from the second factor in trivializations
$`t \boxtimes t_2` of $`E \boxtimes G` and $`t' \boxtimes t_2'` of $`E \boxtimes H`, through a
cutoff {lean}`g` supported in their base sets, at a vector {lean}`v` and a functional {lean}`ℓ`: at
a point $`(x, y)` where the cutoff {lean}`g₂` on {lean}`M₂` is $`1`, it is the finite sum over basis
vectors $`b_i \otimes c_j` and $`c'_l` of the coordinates of {lean}`v`, the coordinate changes
$`\mathcal{l}(t'(t^{-1} b_i) \otimes c'_l)` of {lean}`E`, and the cut-off lifts of the readings
$`g_2^2\, c'^*_l(t_2'(s(y, \eta)(t_2^{-1}(c_j))))` of {lean}`s`. -/
private theorem mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) {g : M₁ × M₂ → ℝ}
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    {g₂ : M₂ → ℝ} {p : M₁ × M₂} (hp : g₂ p.2 = 1)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (g p : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ p
      (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s p ζ ((t.externalTensor ℂ t₂).symm p v))) =
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij * ((g p : ℂ) *
          (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ p.1 (t.symm p.1 (finBasis ℂ V ij.1))
            ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
          conicCutoffSndCotangentSymbol χ q₁ q₂ (fun y η ↦ ((g₂ y * g₂ y : ℝ) : ℂ) *
            LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
              (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))) p ζ)) := by
  rw [sectionConicCutoffSndCotangentSymbol_eq_smul, LinearMap.smul_apply, map_smul, map_smul,
    smul_eq_mul, mul_left_comm,
    mul_apply_sectionLiftSndCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hp ζ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conicCutoffSndCotangentSymbol_eq_mul]
  ring

/-! ### The cut-off lifts are smooth homogeneous symbols -/

section Fst

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [∀ y, Module ℝ (G y)] [VectorBundle ℝ V₂ G]
  [ContMDiffVectorBundle ∞ V₂ G 𝓘(ℝ, CoordinateSpace n₂)]

omit [FiniteDimensional ℂ W] [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] in
/-- A coordinate change of {lean}`G` read in a chart {lean}`e` of the maximal atlas of
$`M_1 \times M_2`: paired with a fixed vector {lean}`w` of the first tensor factor and a functional
{lean}`ℓ`, the map $`z \mapsto \mathcal{l}(w \otimes t_2'(t_2^{-1} u))` at the second component of
$`e^{-1} z` is smooth at points {lean}`z` of the chart target over the base sets of {lean}`t₂` and
{lean}`t₂'`. -/
private theorem contDiffAt_tmul_continuousLinearMapAt_symm_snd
    (t₂ t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂] [MemTrivializationAtlas t₂']
    (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ) (w : W) (u : V₂)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {z : CoordinateSpace (n₁ + n₂)} (hz : z ∈ e.target)
    (hzt : (e.symm z).2 ∈ t₂.baseSet ∩ t₂'.baseSet) :
    ContDiffAt ℝ ∞ (fun z : CoordinateSpace (n₁ + n₂) ↦
      ℓ (ProjectiveTensor.mk (w ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
        (t₂.symm (e.symm z).2 u)))) z :=
  (contDiffAt_continuousLinearMapAt_symm_comp t₂ t₂' (ℓ.comp (LinearMap.toContinuousLinearMap
    ((ProjectiveTensor.linearEquiv ℂ W V₂).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ W V₂ w))) u
    (contMDiff_snd_prodEuclideanChartedSpace.contMDiffAt.comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).contMDiffAt (e.open_target.mem_nhds hz)))
    hzt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)

/-- The readings of the cut-off lift of {lean}`s` from the first factor, in trivializations induced
by those of the factors and through a cutoff {lean}`g` supported in their base sets, are smooth in
every chart of the maximal atlas of $`M_1 \times M_2` at the nonzero frequencies over the support of
{lean}`g`. -/
private theorem contDiffWithinAt_sectionConicCutoffFstCotangentSymbol {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂'] {g : M₁ × M₂ → ℝ}
    (hg : ContMDiff 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ) ∞ g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hp : p ∈ e.target ×ˢ {η | η ≠ 0}) (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₁` equal to `1` near the first component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₁, hg₁, hg₁1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₁)) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨hx₀t, hx₀t'⟩)
  have hsymm : ContMDiffAt 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      e.symm p.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas he p.1 hp.1).contMDiffAt (e.open_target.mem_nhds hp.1)
  -- The terms of the sum given by `mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum` are
  -- smooth near `p`: the cutoff `g`, the coordinate changes of `G`, and the cut-off lifts of the
  -- readings of `s`.
  have hgp : ContDiffAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (contMDiffAt_iff_contDiffAt.1 (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _
      (hg.contMDiffAt.comp _ hsymm))).comp p contDiffAt_fst
  have hhp : ∀ (j : Fin (finrank ℂ V₂)) (k : Fin (finrank ℂ W)), ContDiffAt ℝ ∞
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
          (t₂.symm (e.symm z).2 (finBasis ℂ V₂ j))))) p.1 := fun j k ↦
    contDiffAt_tmul_continuousLinearMapAt_symm_snd t₂ t₂' ℓ _ _ he hp.1 ⟨hx₀t₂, hx₀t₂'⟩
  have hlp : ∀ (i : Fin (finrank ℂ V)) (k : Fin (finrank ℂ W)), ContDiffAt ℝ ∞
      (chartCotangentSymbol (conicCutoffFstCotangentSymbol χ q₁ q₂ (fun x ξ ↦
        ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
          (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V i)))))) e) p := fun i k ↦
    ((mem_homogeneousCotangentSymbols_iff.1
      (conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂ hq₁pos
        hq₂pos (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t g₁
          (hg₁.trans inter_subset_left) _ t' g₁ (hg₁.trans inter_subset_right) _))).2.2 e
        he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds hp)
  refine (ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ V) × Fin (finrank ℂ V₂))))
      fun ij _ ↦ ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ W)))) fun k _ ↦
        (contDiffAt_const (c := (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v
          ij)).mul (hgp.mul (((hhp ij.2 k).comp p contDiffAt_fst).mul (hlp ij.1 k)))) ?_
    ).contDiffWithinAt
  filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).eventually
    (continuous_fst.continuousAt.eventually hg₁1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact mul_apply_sectionConicCutoffFstCotangentSymbol_eq_sum χ q₁ q₂ s t t₂ t' t₂' v ℓ hgT hq _

/-- *The cut-off lift from the first factor is a smooth homogeneous symbol.* Let {lean}`q₁` and
{lean}`q₂` be smooth positively homogeneous functions of a common degree $`k > 0` on the cotangent
bundles of {lean}`M₁` and {lean}`M₂`, positive at nonzero covectors, and let {lean}`G` be a smooth
complex vector bundle over {lean}`M₂`. If {lean}`s` is a smooth homogeneous
$`\operatorname{Hom}(E, F)`-valued symbol of degree {lean}`m` on {lean}`M₁`, then its cut-off lift
$`((x, y), \zeta) \mapsto \chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta))) s(x, \xi) \otimes 1` is a
smooth homogeneous $`\operatorname{Hom}(E \boxtimes G, F \boxtimes G)`-valued symbol of degree
{lean}`m` on $`M_1 \times M_2`. -/
theorem sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m) :
    sectionConicCutoffFstCotangentSymbol G χ q₁ q₂ s ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂) (ProjectiveTensor ℂ V V₂)
        (ExternalTensor ℂ E G) (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F G) m := by
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt (fun p ↦ ?_)
    (fun p ζ c hc ↦ ?_) fun T _ T' _ g hg hgT v ℓ e he p hp hpg ↦ ?_
  · exact sectionConicCutoffFstCotangentSymbol_apply_zero χ q₁ q₂ s hq₁0 hq₂0 p
  · exact sectionConicCutoffFstCotangentSymbol_smul χ q₁ q₂ hq₁ hq₂ hs p ζ hc
  -- The trivializations of `E ⊠ G` and `F ⊠ G` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact contDiffWithinAt_sectionConicCutoffFstCotangentSymbol χ q₁ q₂ hk hq₁ hq₂ hq₁pos hq₂pos hs
    t t₂ t' t₂' hg hgT v ℓ he hp hpg

/-- The readings of the lift of {lean}`s` from the first factor, in trivializations induced by those
of the factors and through a continuous cutoff {lean}`g` supported in their base sets, are
continuous in every chart of the maximal atlas of $`M_1 \times M_2` at the points over the support
of {lean}`g`. -/
private theorem continuousAt_sectionLiftFstCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (t₂' : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂']
    {g : M₁ × M₂ → ℝ} (hg : Continuous g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)} (hp : p.1 ∈ e.target)
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionLiftFstCotangentSymbol G s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v)))) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₁` equal to `1` near the first component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₁, hg₁, hg₁1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₁)) (n := ∞)
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨hx₀t, hx₀t'⟩)
  -- The terms of the sum given by `mul_apply_sectionLiftFstCotangentSymbol_eq_sum` are continuous
  -- at `p`: the cutoff, the coordinate changes of `G`, and the lifts of the readings of `s`.
  have hgp : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp (hg.continuousAt.comp
      (e.continuousAt_symm hp))).comp continuousAt_fst
  have hhp : ∀ (j : Fin (finrank ℂ V₂)) (k : Fin (finrank ℂ W)), ContinuousAt
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ] t₂'.continuousLinearMapAt ℂ (e.symm z).2
          (t₂.symm (e.symm z).2 (finBasis ℂ V₂ j))))) p.1 := fun j k ↦
    (contDiffAt_tmul_continuousLinearMapAt_symm_snd t₂ t₂' ℓ _ _ he hp ⟨hx₀t₂, hx₀t₂'⟩).continuousAt
  have hlp : ∀ (i : Fin (finrank ℂ V)) (k : Fin (finrank ℂ W)), ContinuousAt
      (chartCotangentSymbol (liftFstCotangentSymbol (fun x ξ ↦
        ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
          (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V i)))))) e) p :=
    fun i k ↦ (continuousOn_chartCotangentSymbol_liftFstCotangentSymbol (M₂ := M₂) hm
      (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t g₁ (hg₁.trans inter_subset_left) _ t' g₁
        (hg₁.trans inter_subset_right) _) he).continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hsum : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ k : Fin (finrank ℂ W),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij *
          ((g (e.symm q.1) : ℂ) *
            (ℓ (ProjectiveTensor.mk (finBasis ℂ W k ⊗ₜ[ℂ]
              t₂'.continuousLinearMapAt ℂ (e.symm q.1).2
                (t₂.symm (e.symm q.1).2 (finBasis ℂ V₂ ij.2)))) *
            chartCotangentSymbol (liftFstCotangentSymbol (fun x ξ ↦
              ((g₁ x * g₁ x : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W).coord k)
                (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V ij.1)))))) e q))) p :=
    tendsto_finsetSum _ fun ij _ ↦ tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul
      (hgp.mul (((hhp ij.2 k).comp continuousAt_fst).mul (hlp ij.1 k)))
  refine hsum.congr ?_
  filter_upwards [((e.continuousAt_symm hp).comp continuousAt_fst).eventually
    (continuous_fst.continuousAt.eventually hg₁1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact (mul_apply_sectionLiftFstCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hq _).symm

/-- *The lift from the first factor is continuous.* Let {lean}`G` be a smooth complex vector bundle
over {lean}`M₂`. If {lean}`s` is a smooth homogeneous $`\operatorname{Hom}(E, F)`-valued symbol of
positive degree {lean}`m` on {lean}`M₁`, the readings
$`\varphi(x, y) \psi(x, y) \mathcal{l}(T'(s(x, \xi) \otimes 1) (T^{-1} v))` of its lift
$`s \otimes 1` to $`E \boxtimes G \to F \boxtimes G`, in trivializations {lean}`T` of
$`E \boxtimes G` and {lean}`T'` of $`F \boxtimes G` through smooth cutoffs {lean}`φ`, {lean}`ψ`
supported in their base sets, are continuous in every chart of the maximal atlas of
$`M_1 \times M_2`, on the chart target times all frequencies. These are the readings of
{name}`TauCeti.sectionHomogeneousCotangentSymbols`, with continuity in place of smoothness, which
can fail along the nonzero covectors with $`\xi = 0`. -/
theorem continuousOn_chartCotangentSymbol_sectionLiftFstCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₁ V E W F m)
    (T : Trivialization (ProjectiveTensor ℂ V V₂)
      (π (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E G))) [MemTrivializationAtlas T]
    (φ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hφ : tsupport φ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V V₂)
    (T' : Trivialization (ProjectiveTensor ℂ W V₂)
      (π (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F G))) [MemTrivializationAtlas T']
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ W V₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (fun p ζ ↦ ((ψ p * φ p : ℝ) : ℂ) *
        ℓ (T'.continuousLinearMapAt ℂ p (sectionLiftFstCotangentSymbol G s p ζ (T.symm p v)))) e)
      (e.target ×ˢ univ) := by
  refine continuousOn_chartCotangentSymbol_of_continuousAt T φ hφ v T' ψ hψ ℓ
    fun hg hgT p hp hpg ↦ ?_
  -- The trivializations of `E ⊠ G` and `F ⊠ G` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact continuousAt_sectionLiftFstCotangentSymbol hm hs t t₂ t' t₂' hg hgT v ℓ he hp hpg

end Fst

section Snd

variable [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n₁)]

omit [FiniteDimensional ℂ W₂] [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] in
/-- A coordinate change of {lean}`E` read in a chart {lean}`e` of the maximal atlas of
$`M_1 \times M_2`: paired with a fixed vector {lean}`w` of the second tensor factor and a functional
{lean}`ℓ`, the map $`z \mapsto \mathcal{l}(t'(t^{-1} u) \otimes w)` at the first component of
$`e^{-1} z` is smooth at points {lean}`z` of the chart target over the base sets of {lean}`t` and
{lean}`t'`. -/
private theorem contDiffAt_tmul_continuousLinearMapAt_symm_fst
    (t t' : Trivialization V (π V E)) [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ) (u : V) (w : W₂)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {z : CoordinateSpace (n₁ + n₂)} (hz : z ∈ e.target)
    (hzt : (e.symm z).1 ∈ t.baseSet ∩ t'.baseSet) :
    ContDiffAt ℝ ∞ (fun z : CoordinateSpace (n₁ + n₂) ↦
      ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
        (t.symm (e.symm z).1 u) ⊗ₜ[ℂ] w))) z :=
  (contDiffAt_continuousLinearMapAt_symm_comp t t' (ℓ.comp (LinearMap.toContinuousLinearMap
    ((ProjectiveTensor.linearEquiv ℂ V W₂).symm.toLinearMap ∘ₗ (TensorProduct.mk ℂ V W₂).flip w)))
    u (contMDiff_fst_prodEuclideanChartedSpace.contMDiffAt.comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).contMDiffAt (e.open_target.mem_nhds hz)))
    hzt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)

/-- The readings of the cut-off lift of {lean}`s` from the second factor, in trivializations induced
by those of the factors and through a cutoff {lean}`g` supported in their base sets, are smooth in
every chart of the maximal atlas of $`M_1 \times M_2` at the nonzero frequencies over the support of
{lean}`g`. -/
private theorem contDiffWithinAt_sectionConicCutoffSndCotangentSymbol {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂'] {g : M₁ × M₂ → ℝ}
    (hg : ContMDiff 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ) ∞ g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hp : p ∈ e.target ×ˢ {η | η ≠ 0}) (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₂` equal to `1` near the second component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₂, hg₂, hg₂1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₂)) (n := ∞)
    ((t₂.open_baseSet.inter t₂'.open_baseSet).mem_nhds ⟨hx₀t₂, hx₀t₂'⟩)
  have hsymm : ContMDiffAt 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞
      e.symm p.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas he p.1 hp.1).contMDiffAt (e.open_target.mem_nhds hp.1)
  -- The terms of the sum given by `mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum` are
  -- smooth near `p`: the cutoff `g`, the coordinate changes of `E`, and the cut-off lifts of the
  -- readings of `s`.
  have hgp : ContDiffAt ℝ ∞ (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (contMDiffAt_iff_contDiffAt.1 (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _
      (hg.contMDiffAt.comp _ hsymm))).comp p contDiffAt_fst
  have hhp : ∀ (i : Fin (finrank ℂ V)) (l : Fin (finrank ℂ W₂)), ContDiffAt ℝ ∞
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
          (t.symm (e.symm z).1 (finBasis ℂ V i)) ⊗ₜ[ℂ] finBasis ℂ W₂ l))) p.1 := fun i l ↦
    contDiffAt_tmul_continuousLinearMapAt_symm_fst t t' ℓ _ _ he hp.1 ⟨hx₀t, hx₀t'⟩
  have hlp : ∀ (j : Fin (finrank ℂ V₂)) (l : Fin (finrank ℂ W₂)), ContDiffAt ℝ ∞
      (chartCotangentSymbol (conicCutoffSndCotangentSymbol χ q₁ q₂ (fun y η ↦
        ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
          (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ j)))))) e) p :=
    fun j l ↦ ((mem_homogeneousCotangentSymbols_iff.1
      (conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂ hq₁pos
        hq₂pos (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t₂ g₂
          (hg₂.trans inter_subset_left) _ t₂' g₂ (hg₂.trans inter_subset_right) _))).2.2 e
        he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds hp)
  refine (ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ V) × Fin (finrank ℂ V₂))))
      fun ij _ ↦ ContDiffAt.sum (s := (Finset.univ : Finset (Fin (finrank ℂ W₂)))) fun l _ ↦
        (contDiffAt_const (c := (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v
          ij)).mul (hgp.mul (((hhp ij.1 l).comp p contDiffAt_fst).mul (hlp ij.2 l)))) ?_
    ).contDiffWithinAt
  filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).eventually
    (continuous_snd.continuousAt.eventually hg₂1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact mul_apply_sectionConicCutoffSndCotangentSymbol_eq_sum χ q₁ q₂ s t t₂ t' t₂' v ℓ hgT hq _

/-- *The cut-off lift from the second factor is a smooth homogeneous symbol.* Let {lean}`q₁` and
{lean}`q₂` be smooth positively homogeneous functions of a common degree $`k > 0` on the cotangent
bundles of {lean}`M₁` and {lean}`M₂`, positive at nonzero covectors, and let {lean}`E` be a smooth
complex vector bundle over {lean}`M₁`. If {lean}`s` is a smooth homogeneous
$`\operatorname{Hom}(G, H)`-valued symbol of degree {lean}`m` on {lean}`M₂`, then its cut-off lift
$`((x, y), \zeta) \mapsto \chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta))) 1 \otimes s(y, \eta)` is
a smooth homogeneous $`\operatorname{Hom}(E \boxtimes G, E \boxtimes H)`-valued symbol of degree
{lean}`m` on $`M_1 \times M_2`. -/
theorem sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m) :
    sectionConicCutoffSndCotangentSymbol E χ q₁ q₂ s ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂) (ProjectiveTensor ℂ V V₂)
        (ExternalTensor ℂ E G) (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E H) m := by
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt (fun p ↦ ?_)
    (fun p ζ c hc ↦ ?_) fun T _ T' _ g hg hgT v ℓ e he p hp hpg ↦ ?_
  · exact sectionConicCutoffSndCotangentSymbol_apply_zero χ q₁ q₂ s hq₁0 hq₂0 p
  · exact sectionConicCutoffSndCotangentSymbol_smul χ q₁ q₂ hq₁ hq₂ hs p ζ hc
  -- The trivializations of `E ⊠ G` and `E ⊠ H` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact contDiffWithinAt_sectionConicCutoffSndCotangentSymbol χ q₁ q₂ hk hq₁ hq₂ hq₁pos hq₂pos hs
    t t₂ t' t₂' hg hgT v ℓ he hp hpg

/-- The readings of the lift of {lean}`s` from the second factor, in trivializations induced by
those of the factors and through a continuous cutoff {lean}`g` supported in their base sets, are
continuous in every chart of the maximal atlas of $`M_1 \times M_2` at the points over the support
of {lean}`g`. -/
private theorem continuousAt_sectionLiftSndCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t₂ : Trivialization V₂ (π V₂ G)) [MemTrivializationAtlas t₂]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (t₂' : Trivialization W₂ (π W₂ H)) [MemTrivializationAtlas t₂']
    {g : M₁ × M₂ → ℝ} (hg : Continuous g)
    (hgT : tsupport g ⊆ (t'.baseSet ×ˢ t₂'.baseSet) ∩ (t.baseSet ×ˢ t₂.baseSet))
    (v : ProjectiveTensor ℂ V V₂) (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂))
    {p : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)} (hp : p.1 ∈ e.target)
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ) * ℓ ((t'.externalTensor ℂ t₂').continuousLinearMapAt ℂ (e.symm q.1)
        (sectionLiftSndCotangentSymbol E s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e (e.symm q.1)))
          ((t.externalTensor ℂ t₂).symm (e.symm q.1) v)))) p := by
  obtain ⟨⟨hx₀t', hx₀t₂'⟩, hx₀t, hx₀t₂⟩ := hgT hpg
  -- A cutoff `g₂` equal to `1` near the second component of `e⁻¹ p`, inside the base sets.
  obtain ⟨g₂, hg₂, hg₂1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n₂)) (n := ∞)
    ((t₂.open_baseSet.inter t₂'.open_baseSet).mem_nhds ⟨hx₀t₂, hx₀t₂'⟩)
  -- The terms of the sum given by `mul_apply_sectionLiftSndCotangentSymbol_eq_sum` are continuous
  -- at `p`: the cutoff, the coordinate changes of `E`, and the lifts of the readings of `s`.
  have hgp : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      (g (e.symm q.1) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp (hg.continuousAt.comp
      (e.continuousAt_symm hp))).comp continuousAt_fst
  have hhp : ∀ (i : Fin (finrank ℂ V)) (l : Fin (finrank ℂ W₂)), ContinuousAt
      (fun z : CoordinateSpace (n₁ + n₂) ↦
        ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm z).1
          (t.symm (e.symm z).1 (finBasis ℂ V i)) ⊗ₜ[ℂ] finBasis ℂ W₂ l))) p.1 := fun i l ↦
    (contDiffAt_tmul_continuousLinearMapAt_symm_fst t t' ℓ _ _ he hp ⟨hx₀t, hx₀t'⟩).continuousAt
  have hlp : ∀ (j : Fin (finrank ℂ V₂)) (l : Fin (finrank ℂ W₂)), ContinuousAt
      (chartCotangentSymbol (liftSndCotangentSymbol (fun y η ↦
        ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
          (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ j)))))) e) p :=
    fun j l ↦ (continuousOn_chartCotangentSymbol_liftSndCotangentSymbol (M₁ := M₁) hm
      (mem_sectionHomogeneousCotangentSymbols_iff.1 hs t₂ g₂ (hg₂.trans inter_subset_left) _ t₂'
        g₂ (hg₂.trans inter_subset_right) _) he).continuousAt
      ((e.open_target.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hsum : ContinuousAt (fun q : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦
      ∑ ij : Fin (finrank ℂ V) × Fin (finrank ℂ V₂), ∑ l : Fin (finrank ℂ W₂),
        (ProjectiveTensor.basis (finBasis ℂ V) (finBasis ℂ V₂)).repr v ij *
          ((g (e.symm q.1) : ℂ) *
            (ℓ (ProjectiveTensor.mk (t'.continuousLinearMapAt ℂ (e.symm q.1).1
              (t.symm (e.symm q.1).1 (finBasis ℂ V ij.1)) ⊗ₜ[ℂ] finBasis ℂ W₂ l)) *
            chartCotangentSymbol (liftSndCotangentSymbol (fun y η ↦
              ((g₂ y * g₂ y : ℝ) : ℂ) * LinearMap.toContinuousLinearMap ((finBasis ℂ W₂).coord l)
                (t₂'.continuousLinearMapAt ℂ y (s y η (t₂.symm y (finBasis ℂ V₂ ij.2))))))
              e q))) p :=
    tendsto_finsetSum _ fun ij _ ↦ tendsto_finsetSum _ fun l _ ↦ continuousAt_const.mul
      (hgp.mul (((hhp ij.1 l).comp continuousAt_fst).mul (hlp ij.2 l)))
  refine hsum.congr ?_
  filter_upwards [((e.continuousAt_symm hp).comp continuousAt_fst).eventually
    (continuous_snd.continuousAt.eventually hg₂1)] with q hq
  simp only [chartCotangentSymbol_apply]
  exact (mul_apply_sectionLiftSndCotangentSymbol_eq_sum s t t₂ t' t₂' v ℓ hgT hq _).symm

/-- *The lift from the second factor is continuous.* Let {lean}`E` be a smooth complex vector bundle
over {lean}`M₁`. If {lean}`s` is a smooth homogeneous $`\operatorname{Hom}(G, H)`-valued symbol of
positive degree {lean}`m` on {lean}`M₂`, the readings
$`\varphi(x, y) \psi(x, y) \mathcal{l}(T'(1 \otimes s(y, \eta)) (T^{-1} v))` of its lift
$`1 \otimes s` to $`E \boxtimes G \to E \boxtimes H`, in trivializations {lean}`T` of
$`E \boxtimes G` and {lean}`T'` of $`E \boxtimes H` through smooth cutoffs {lean}`φ`, {lean}`ψ`
supported in their base sets, are continuous in every chart of the maximal atlas of
$`M_1 \times M_2`, on the chart target times all frequencies. Smoothness can fail along the nonzero
covectors with $`\eta = 0`. -/
theorem continuousOn_chartCotangentSymbol_sectionLiftSndCotangentSymbol {m : ℝ} (hm : 0 < m)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → G y →ₗ[ℂ] H y}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n₂ V₂ G W₂ H m)
    (T : Trivialization (ProjectiveTensor ℂ V V₂)
      (π (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E G))) [MemTrivializationAtlas T]
    (φ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hφ : tsupport φ ⊆ T.baseSet)
    (v : ProjectiveTensor ℂ V V₂)
    (T' : Trivialization (ProjectiveTensor ℂ V W₂)
      (π (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E H))) [MemTrivializationAtlas T']
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯) (hψ : tsupport ψ ⊆ T'.baseSet)
    (ℓ : ProjectiveTensor ℂ V W₂ →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (fun p ζ ↦ ((ψ p * φ p : ℝ) : ℂ) *
        ℓ (T'.continuousLinearMapAt ℂ p (sectionLiftSndCotangentSymbol E s p ζ (T.symm p v)))) e)
      (e.target ×ˢ univ) := by
  refine continuousOn_chartCotangentSymbol_of_continuousAt T φ hφ v T' ψ hψ ℓ
    fun hg hgT p hp hpg ↦ ?_
  -- The trivializations of `E ⊠ G` and `E ⊠ H` are induced by those of the factors.
  obtain ⟨t, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T
  obtain ⟨t', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor T'
  rw [Trivialization.baseSet_externalTensor, Trivialization.baseSet_externalTensor] at hgT
  exact continuousAt_sectionLiftSndCotangentSymbol hm hs t t₂ t' t₂' hg hgT v ℓ he hp hpg

end Snd

end TauCeti
