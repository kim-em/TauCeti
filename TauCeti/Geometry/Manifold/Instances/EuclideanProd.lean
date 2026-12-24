/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Euclidean charts on products

Mathlib charts a product $`M \times N` of spaces charted on $`H` and $`H'` on the type synonym
{forward_lean}`ModelProd H H'`. For spaces charted on Euclidean spaces this file reads those product
charts on a single Euclidean space: {forward}`TauCeti.prodEuclideanChartedSpace` charts
$`M \times N` on {forward_lean}`EuclideanSpace 𝕜 (Fin (n + m))` when $`M` and $`N` are charted on
{forward_lean}`EuclideanSpace 𝕜 (Fin n)` and {forward_lean}`EuclideanSpace 𝕜 (Fin m)`, by following
the product charts with the inverse of {name}`EuclideanSpace.finAddEquivProd` through
{name}`Homeomorph.chartedSpaceComp`. A chart $`e` of $`M` and a chart $`e'` of $`N` give the
*product chart* {forward}`OpenPartialHomeomorph.prodEuclidean` of $`M \times N`,
$`(x, y) \mapsto \Phi(e(x), e'(y))` with $`\Phi` the inverse of
{name}`EuclideanSpace.finAddEquivProd`; the preferred charts of
{forward}`TauCeti.prodEuclideanChartedSpace` are product charts
({forward}`TauCeti.prodEuclideanChartedSpace_chartAt`).
{forward}`TauCeti.prodEuclideanChartedSpace_extChartAt` describes its extended charts, and
{forward}`TauCeti.nonempty_chartedSpace_prod` charts $`M \times N` on
{forward_lean}`EuclideanSpace 𝕜 (Fin d)` for any $`d = n + m`.

When $`M` and $`N` are $`C^r` manifolds, these composite charts make $`M \times N` a $`C^r` manifold
modelled on {forward_lean}`EuclideanSpace 𝕜 (Fin (n + m))`
({forward}`TauCeti.isManifold_prodEuclideanChartedSpace`), and the identity map is a $`C^r`
diffeomorphism between {forward}`TauCeti.prodEuclideanChartedSpace` and the native product charted
space ({forward}`TauCeti.prodEuclideanDiffeomorph`); in particular a map into $`M \times N` is
$`C^r` when its components are ({forward}`TauCeti.contMDiff_prodMk_prodEuclideanChartedSpace`), and
the inclusions of the factors and the projections onto them are $`C^r`
({forward}`TauCeti.contMDiff_prodMk_left_prodEuclideanChartedSpace`,
{forward}`TauCeti.contMDiff_prodMk_right_prodEuclideanChartedSpace`,
{forward}`TauCeti.contMDiff_fst_prodEuclideanChartedSpace`,
{forward}`TauCeti.contMDiff_snd_prodEuclideanChartedSpace`). For products of actions, the maps
$`((g, h), (x, y)) \mapsto (g, x)` and $`((g, h), (x, y)) \mapsto (h, y)` out of
$`(G \times H) \times (M \times N)` are $`C^r`
({forward}`TauCeti.contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace`,
{forward}`TauCeti.contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace`), hence so is the moved base
point $`((g, h), (x, y)) \mapsto (u g x, u' h y)` of two smooth actions
({forward}`TauCeti.contMDiff_prodMk_uncurry_prodEuclideanChartedSpace`). The charts are the change
of model ({name}`Homeomorph.chartedSpaceComp`) along the diffeomorphism of models
{forward}`TauCeti.finAddEquivProdSymmDiffeomorph`
({forward}`TauCeti.prodEuclideanChartedSpace_eq_chartedSpaceComp`), so the general results on
changes of model along diffeomorphisms apply to them. It is the diffeomorphism
{forward}`TauCeti.euclideanSpaceProdDiffeomorph` from the product manifold
$`\mathbb{k}^n \times \mathbb{k}^m`, read out of the model ({name}`Diffeomorph.toModelProd`). The
product of charts of the maximal atlases of $`M` and $`N` lies in the maximal atlas of $`M \times N`
({forward}`OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas`), and the product
$`(x, y) \mapsto f x g y` of smooth real functions is smooth for these charts
({forward}`ContMDiffMap.prodEuclideanMul`).

The structural maps of products are diffeomorphisms for these charts. The swap
{forward}`TauCeti.prodEuclideanComm` $`r : M \times N \simeq N \times M` goes from the atlas on
$`\mathbb{k}^{n+m}` to the one on $`\mathbb{k}^{m+n}`, and the reassociation
{forward}`TauCeti.prodEuclideanAssoc` $`r : (M \times N) \times P \simeq M \times (N \times P)` from
the atlas on $`\mathbb{k}^{(n+m)+k}` to the one on $`\mathbb{k}^{n+(m+k)}`; each is the native
product diffeomorphism ({name}`Diffeomorph.prodComm`, {name}`Diffeomorph.prodAssocOfModels`)
conjugated by {forward}`TauCeti.prodEuclideanDiffeomorph`. The identity law
{forward}`TauCeti.prodEuclideanUnique` $`r : M \times O \simeq M`, for a one-point space $`O`
charted on $`\mathbb{k}^0`, goes from the atlas on $`\mathbb{k}^{n+0}` to the atlas of $`M`: it is
{forward}`TauCeti.prodEuclideanDiffeomorph` followed by the projection
{name}`Diffeomorph.prodUniqueOfModels`. Their underlying maps are {name}`Prod.swap`,
{name}`Equiv.prodAssoc` and {name}`Prod.fst`.

Diffeomorphisms $`h_1 : M \simeq M'` and $`h_2 : N \simeq N'` give the product diffeomorphism the
map {forward}`Diffeomorph.prodCongrProdEuclidean` of $`h_1` and $`h_2`,
$`M \times N \simeq M' \times N'`, $`(x, y) \mapsto (h_1 x, h_2 y)`, for these charts. Restricted to
the factors through the inclusions $`x \mapsto (x, y)` and $`y \mapsto (x, y)`, its differential is
the differential of $`h_1`, respectively $`h_2`
({forward}`Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left`,
{forward}`Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right`). On diffeomorphism
groups it is a homomorphism ({forward}`Diffeomorph.prodCongrProdEuclideanHom`), through which
actions of groups $`G` on $`M` and $`H` on $`N` by diffeomorphisms give the product action of
$`G \times H` on $`M \times N`.

{forward}`TauCeti.prodEuclideanChartedSpace` is a definition rather than an instance, so that the
Euclidean model can be chosen explicitly alongside Mathlib's product model.
-/

public section

open scoped ContDiff Manifold Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The *product chart* of charts {lean}`e` of {lean}`M` and {lean}`e'` of {lean}`N`: the chart
$`(x, y) \mapsto \Phi(e(x), e'(y))` of $`M \times N` on $`\mathbb{k}^{n+m}`, for the identification
$`\Phi = ` {lean}`(EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm` of
$`\mathbb{k}^n \times \mathbb{k}^m` with $`\mathbb{k}^{n+m}`. -/
noncomputable def prodEuclidean (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
    (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))) :
    OpenPartialHomeomorph (M × N) (EuclideanSpace 𝕜 (Fin (n + m))) :=
  (e.prod e').trans
    (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph.toOpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
  (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m)))

/-- The product chart {lean}`e.prodEuclidean e'` is the product chart {lean}`e.prod e'` followed by
the inverse of {name}`EuclideanSpace.finAddEquivProd`. -/
theorem prodEuclidean_eq_trans :
    e.prodEuclidean e' =
      (e.prod e').trans
        (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph.toOpenPartialHomeomorph :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_apply (p : M × N) :
    e.prodEuclidean e' p = (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm (e p.1, e' p.2) :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_symm_apply (z : EuclideanSpace 𝕜 (Fin (n + m))) :
    (e.prodEuclidean e').symm z =
      (e.symm (EuclideanSpace.finAddEquivProd z).1, e'.symm (EuclideanSpace.finAddEquivProd z).2) :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_source : (e.prodEuclidean e').source = e.source ×ˢ e'.source := by
  simp [prodEuclidean]

@[simp, mfld_simps]
theorem prodEuclidean_target :
    (e.prodEuclidean e').target =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) ⁻¹' (e.target ×ˢ e'.target) := by
  ext z
  simp [prodEuclidean]

end OpenPartialHomeomorph

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

/-- The product $`M \times N` of spaces charted on $`\mathbb{k}^n` and $`\mathbb{k}^m`, charted on
$`\mathbb{k}^{n+m}`: the product of charts of {lean}`M` and {lean}`N`, followed by the
identification {name}`EuclideanSpace.finAddEquivProd` of $`\mathbb{k}^n \times \mathbb{k}^m` with
$`\mathbb{k}^{n+m}`. -/
@[instance_reducible]
noncomputable def prodEuclideanChartedSpace :
    ChartedSpace (EuclideanSpace 𝕜 (Fin (n + m))) (M × N) :=
  Homeomorph.chartedSpaceComp (H := ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m)))
    (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph (M × N)

/-- The chart of {name}`TauCeti.prodEuclideanChartedSpace` at {lean}`x` is the product chart of the
charts of the factors at {lean}`x.1` and {lean}`x.2`. -/
@[simp, mfld_simps]
theorem prodEuclideanChartedSpace_chartAt (x : M × N) :
    @chartAt _ _ _ _ (prodEuclideanChartedSpace (𝕜 := 𝕜)) x =
      (chartAt (EuclideanSpace 𝕜 (Fin n)) x.1).prodEuclidean
        (chartAt (EuclideanSpace 𝕜 (Fin m)) x.2) :=
  Homeomorph.chartAt_chartedSpaceComp
    (H := ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m))) _ x

/-- The extended chart of {name}`TauCeti.prodEuclideanChartedSpace` at {lean}`x` is the product
extended chart at {lean}`x`, followed by the inverse of {name}`EuclideanSpace.finAddEquivProd`. -/
theorem prodEuclideanChartedSpace_extChartAt (x : M × N) :
    (letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) x) =
      (extChartAt (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) x).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toEquiv.toPartialEquiv := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  rw [extChartAt, prodEuclideanChartedSpace_chartAt]
  refine PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  simp

/-- A product of spaces charted on $`\mathbb{k}^n` and $`\mathbb{k}^m` is charted on $`\mathbb{k}^d`
whenever $`n + m = d`, through {name}`TauCeti.prodEuclideanChartedSpace`. -/
theorem nonempty_chartedSpace_prod {d : ℕ} (h : n + m = d) :
    Nonempty (ChartedSpace (EuclideanSpace 𝕜 (Fin d)) (M × N)) := by
  subst h
  exact ⟨prodEuclideanChartedSpace⟩

/-- The identification {lean}`(EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm` of
$`\mathbb{k}^n \times \mathbb{k}^m` with $`\mathbb{k}^{n+m}`, as a 
$`C^r` diffeomorphism from the product manifold. -/
noncomputable def euclideanSpaceProdDiffeomorph (r : ℕ∞ω) :
    (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m))
      ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯ EuclideanSpace 𝕜 (Fin (n + m)) where
  toEquiv := (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toEquiv
  contMDiff_toFun := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.contDiff.contMDiff
  contMDiff_invFun := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).contDiff.contMDiff

/-- {lean}`TauCeti.euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r` is the inverse of
{name}`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_euclideanSpaceProdDiffeomorph (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r) =
      (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm :=
  (rfl)

/-- The inverse of {lean}`TauCeti.euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r` is
{name}`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_euclideanSpaceProdDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r).symm =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) :=
  (rfl)

/-- {lean}`TauCeti.euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r` read out of the
product model $`\mathbb{k}^n \times \mathbb{k}^m` charted over itself, as a $`C^r` diffeomorphism of
models. Following the product charts of $`M \times N` with it gives
{name}`TauCeti.prodEuclideanChartedSpace`. -/
noncomputable def finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m))
      ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯
      EuclideanSpace 𝕜 (Fin (n + m)) :=
  (euclideanSpaceProdDiffeomorph r).toModelProd le_rfl

/-- {lean}`TauCeti.finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r` is the inverse of
{name}`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r) =
      (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm := by
  rw [finAddEquivProdSymmDiffeomorph, Diffeomorph.coe_toModelProd,
    coe_euclideanSpaceProdDiffeomorph]

/-- The inverse of {lean}`TauCeti.finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r` is
{name}`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r).symm =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) := by
  rw [finAddEquivProdSymmDiffeomorph, Diffeomorph.coe_toModelProd_symm,
    coe_euclideanSpaceProdDiffeomorph_symm]

/-- The charts {name}`TauCeti.prodEuclideanChartedSpace` are the product charts followed by the
diffeomorphism of models
{lean}`TauCeti.finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r`, for every {lean}`r`. -/
theorem prodEuclideanChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) =
      (finAddEquivProdSymmDiffeomorph r).toHomeomorph.chartedSpaceComp (M × N) :=
  (rfl)

/-- When {lean}`M` and {lean}`N` are $`C^r` manifolds modelled on $`\mathbb{k}^n` and
$`\mathbb{k}^m`, {name}`TauCeti.prodEuclideanChartedSpace` makes $`M \times N` a $`C^r` manifold
modelled on $`\mathbb{k}^{n+m}`. -/
theorem isManifold_prodEuclideanChartedSpace (r : ℕ∞ω)
    [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M]
    [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N] :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) :=
  (finAddEquivProdSymmDiffeomorph r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of $`M \times N` as a $`C^r` diffeomorphism between
{name}`TauCeti.prodEuclideanChartedSpace` (modelled on $`\mathbb{k}^{n+m}`) and the product charted
space (modelled on $`\mathbb{k}^n \times \mathbb{k}^m`). -/
noncomputable def prodEuclideanDiffeomorph (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ (M × N) :=
  (finAddEquivProdSymmDiffeomorph r).chartedSpaceCompDiffeomorph (M × N)

@[simp]
theorem coe_prodEuclideanDiffeomorph (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ⇑(prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) = id :=
  (finAddEquivProdSymmDiffeomorph r).coe_chartedSpaceCompDiffeomorph (M × N)

@[simp]
theorem coe_prodEuclideanDiffeomorph_symm (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ⇑(prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm = id :=
  (finAddEquivProdSymmDiffeomorph r).coe_chartedSpaceCompDiffeomorph_symm (M × N)

/-- For {name}`TauCeti.prodEuclideanChartedSpace`, a map $`p \mapsto (f p, g p)` into $`M \times N`
is $`C^r` when its components {lean}`f` and {lean}`g` are. -/
theorem contMDiff_prodMk_prodEuclideanChartedSpace {EP HP : Type*} [NormedAddCommGroup EP]
    [NormedSpace 𝕜 EP] [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} {P : Type*}
    [TopologicalSpace P] [ChartedSpace HP P] {r : ℕ∞ω} {f : P → M} {g : P → N}
    (hf : ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r f)
    (hg : ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r g) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r fun p ↦ (f p, g p) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    r).symm.contMDiff.comp (hf.prodMk hg)
  rwa [coe_prodEuclideanDiffeomorph_symm] at h

/-- For {name}`TauCeti.prodEuclideanChartedSpace`, the inclusion $`y \mapsto (y, b)` of the first
factor is $`C^r`. -/
theorem contMDiff_prodMk_left_prodEuclideanChartedSpace {r : ℕ∞ω} (b : N) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : M ↦ (y, b) :=
  contMDiff_prodMk_prodEuclideanChartedSpace contMDiff_id contMDiff_const

/-- For {name}`TauCeti.prodEuclideanChartedSpace`, the inclusion $`y \mapsto (a, y)` of the second
factor is $`C^r`. -/
theorem contMDiff_prodMk_right_prodEuclideanChartedSpace {r : ℕ∞ω} (a : M) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : N ↦ (a, y) :=
  contMDiff_prodMk_prodEuclideanChartedSpace contMDiff_const contMDiff_id

/-- For {name}`TauCeti.prodEuclideanChartedSpace`, the projection $`(x, y) \mapsto x` onto the first
factor is $`C^r`. -/
theorem contMDiff_fst_prodEuclideanChartedSpace {r : ℕ∞ω} :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      (Prod.fst : M × N → M) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := contMDiff_fst.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff
  rwa [coe_prodEuclideanDiffeomorph] at h

/-- For {name}`TauCeti.prodEuclideanChartedSpace`, the projection $`(x, y) \mapsto y` onto the
second factor is $`C^r`. -/
theorem contMDiff_snd_prodEuclideanChartedSpace {r : ℕ∞ω} :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r
      (Prod.snd : M × N → N) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := contMDiff_snd.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff
  rwa [coe_prodEuclideanDiffeomorph] at h

section ProdAction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} {H : Type*} [TopologicalSpace H] [ChartedSpace HH H]
  {r : ℕ∞ω}

/-- For {name}`TauCeti.prodEuclideanChartedSpace` on $`M \times N`, the map
$`((g, h), (x, y)) \mapsto (g, x)` is $`C^r`. -/
theorem contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      (IG.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) r
      (Prod.map Prod.fst Prod.fst : (G × H) × (M × N) → G × M) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_fst.prodMap contMDiff_fst_prodEuclideanChartedSpace

/-- For {name}`TauCeti.prodEuclideanChartedSpace` on $`M \times N`, the map
$`((g, h), (x, y)) \mapsto (h, y)` is $`C^r`. -/
theorem contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      (IH.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) r
      (Prod.map Prod.snd Prod.snd : (G × H) × (M × N) → H × N) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_snd.prodMap contMDiff_snd_prodEuclideanChartedSpace

/-- *The moved base point of a product action is smooth.* If $`(g, x) \mapsto u g x` and
$`(h, y) \mapsto u' h y` are $`C^r`, so is $`((g, h), (x, y)) \mapsto (u g x, u' h y)`, for
$`M \times N` charted by {name}`TauCeti.prodEuclideanChartedSpace`. For actions by diffeomorphisms
$`\rho g` and $`\rho' h`, with $`u g x = (\rho g)^{-1} x` and $`u' h y = (\rho' h)^{-1} y`, this is
the smoothness of the action of $`G \times H` on $`M \times N`. -/
theorem contMDiff_prodMk_uncurry_prodEuclideanChartedSpace {u : G → M → M} {u' : H → N → N}
    (hu : ContMDiff (IG.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      fun p : G × M ↦ u p.1 p.2)
    (hu' : ContMDiff (IH.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r
      fun p : H × N ↦ u' p.1 p.2) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun p : (G × H) × (M × N) ↦ (u p.1.1 p.2.1, u' p.1.2 p.2.2) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_prodMk_prodEuclideanChartedSpace
    (hu.comp contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace)
    (hu'.comp contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace)

end ProdAction

/-! ## Laws of the Euclidean product charts -/

section Laws

variable {k : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace 𝕜 (Fin k)) P]

attribute [local instance] prodEuclideanChartedSpace

/-- *Block permutation of the Euclidean product charts.* The swap $`M \times N \to N \times M` is a
$`C^r` diffeomorphism from the Euclidean product atlas on $`\mathbb{k}^{n+m}` to the one on
$`\mathbb{k}^{m+n}`. -/
noncomputable def prodEuclideanComm (r : ℕ∞ω) :
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (m + n)))⟯
      (N × M) :=
  ((prodEuclideanDiffeomorph r).trans (Diffeomorph.prodComm _ _ M N r)).trans
    (prodEuclideanDiffeomorph r).symm

@[simp]
theorem coe_prodEuclideanComm (r : ℕ∞ω) :
    ⇑(prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) = Prod.swap := by
  simp [prodEuclideanComm, Diffeomorph.coe_trans]

/-- The inverse of the block permutation is the block permutation of the swapped product. -/
@[simp]
theorem prodEuclideanComm_symm (r : ℕ∞ω) :
    (prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm =
      prodEuclideanComm r :=
  Diffeomorph.ext fun _ ↦ (prodEuclideanComm r).toEquiv.symm_apply_eq.2 (by simp)

/-- *Associativity of the Euclidean product charts.* The reassociation
$`(M \times N) \times P \to M \times (N \times P)` is a $`C^r` diffeomorphism from the Euclidean
product atlas on $`\mathbb{k}^{(n+m)+k}` to the one on $`\mathbb{k}^{n+(m+k)}`. -/
noncomputable def prodEuclideanAssoc (r : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m + k))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + (m + k))))⟯ (M × (N × P)) :=
  ((((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n + m) (m := k) (M := M × N) (N := P) r).trans
    ((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).prodCongrOfModels
      (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) P r))).trans
      (Diffeomorph.prodAssocOfModels 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) M N P r)).trans
        (Diffeomorph.prodCongrOfModels (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) M r)
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := m) (m := k) (M := N) (N := P) r).symm)).trans
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m + k) (M := M) (N := N × P) r).symm

@[simp]
theorem coe_prodEuclideanAssoc (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r) =
      Equiv.prodAssoc M N P := by
  ext ⟨⟨x, y⟩, z⟩ <;>
    simp [prodEuclideanAssoc, Diffeomorph.coe_trans]

variable {O : Type*} [TopologicalSpace O] [ChartedSpace (EuclideanSpace 𝕜 (Fin 0)) O] [Unique O]

/-- The inverse of the reassociation is {lean}`(Equiv.prodAssoc M N P).symm`. -/
@[simp]
theorem coe_prodEuclideanAssoc_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r).symm =
      (Equiv.prodAssoc M N P).symm := by
  funext x
  exact (prodEuclideanAssoc r).toEquiv.symm_apply_eq.2 (by simp)

/-- *Identity law of the Euclidean product charts.* For a one-point space {lean}`O` charted on
$`\mathbb{k}^0`, the projection $`M \times O \to M` is a $`C^r` diffeomorphism from the Euclidean
product atlas on $`\mathbb{k}^{n+0}` to the atlas of {lean}`M`. -/
noncomputable def prodEuclideanUnique (r : ℕ∞ω) :
    (M × O) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + 0))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M :=
  (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := 0) (M := M) (N := O) r).trans
    (Diffeomorph.prodUniqueOfModels _ _ M O r)

@[simp]
theorem coe_prodEuclideanUnique (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r) = Prod.fst := by
  -- Here, with `m = 0`, `simp` does not rewrite with `coe_prodEuclideanDiffeomorph`, so that lemma
  -- is rewritten first.
  rw [prodEuclideanUnique, Diffeomorph.coe_trans, coe_prodEuclideanDiffeomorph]
  simp

/-- The inverse of the identity law is the inclusion {lean}`fun (x : M) ↦ (x, (default : O))`. -/
@[simp]
theorem coe_prodEuclideanUnique_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r).symm = fun x ↦ (x, default) := by
  funext x
  exact (prodEuclideanUnique r).toEquiv.symm_apply_eq.2 (by simp)

end Laws

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

attribute [local instance] prodEuclideanChartedSpace

variable {r : ℕ∞ω} [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M]
  [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N]

/-- The product of charts of the maximal atlases of $`C^r` manifolds {lean}`M` and {lean}`N` is a
chart of the maximal atlas of $`M \times N`, charted on $`\mathbb{k}^{n+m}` by
{name}`TauCeti.prodEuclideanChartedSpace`. -/
theorem prodEuclidean_mem_maximalAtlas {e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n))}
    {e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N) :
    e.prodEuclidean e' ∈
      IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) := by
  have : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) :=
    isManifold_prodEuclideanChartedSpace r
  -- Read through the identity diffeomorphism `D` with the product charted space, the product
  -- chart is the product of charts followed by the diffeomorphism of models `Φ`.
  let D := prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r
  let Φ := finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r
  have hp := IsManifold.mem_maximalAtlas_prod he he'
  refine (e.prodEuclidean e').mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [prodEuclidean, coe_trans]
    refine (Φ.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').source) D.contMDiff.contMDiffOn
      fun p hp ↦ by simpa [D] using hp)).congr fun p _ ↦ ?_
    -- The product chart lands in `ModelProd`, where `prod_apply` does not fire syntactically.
    simp only [D, Φ, Function.comp_apply, coe_prodEuclideanDiffeomorph, id_eq,
      coe_finAddEquivProdSymmDiffeomorph]
    rfl
  · rw [prodEuclidean, coe_trans_symm]
    refine (D.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').target) Φ.symm.contMDiff.contMDiffOn
      fun z hz ↦ ?_)).congr fun z _ ↦ ?_
    · rw [prodEuclidean_target] at hz
      simpa only [Φ, coe_finAddEquivProdSymmDiffeomorph_symm, Set.mem_preimage, prod_target]
        using hz
    · simp only [D, Φ, Function.comp_apply, coe_prodEuclideanDiffeomorph_symm, id_eq,
        coe_finAddEquivProdSymmDiffeomorph_symm]
      rfl

end OpenPartialHomeomorph

namespace ContMDiffMap

open TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

attribute [local instance] prodEuclideanChartedSpace

/-- The *product* $`(x, y) \mapsto f x g y` of smooth real functions {lean}`f` on {lean}`M` and
{lean}`g` on {lean}`N`, as a smooth function on $`M \times N` for the charts
{name}`TauCeti.prodEuclideanChartedSpace`: the product {name}`ContMDiffMap.mulProd`, smooth for the
product model, read through the identity diffeomorphism {name}`TauCeti.prodEuclideanDiffeomorph`
between the two charted spaces. -/
noncomputable def prodEuclideanMul (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))), M × N; ℝ⟯ :=
  ⟨f.mulProd g, by
    simpa only [coe_prodEuclideanDiffeomorph, Function.comp_id] using (f.mulProd g).contMDiff.comp
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N) ∞).contMDiff⟩

/-- As a function, {lean}`f.prodEuclideanMul g` is {lean}`f.mulProd g`; only the charts of
$`M \times N` differ. -/
theorem coe_prodEuclideanMul (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) : ⇑(f.prodEuclideanMul g) = ⇑(f.mulProd g) :=
  (rfl)

@[simp]
theorem prodEuclideanMul_apply (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) (p : M × N) :
    f.prodEuclideanMul g p = f p.1 * g p.2 := by
  rw [coe_prodEuclideanMul, mulProd_apply]

/-- The product $`(x, y) \mapsto f x g y` is supported in {lean}`tsupport f ×ˢ tsupport g`. -/
theorem tsupport_prodEuclideanMul_subset (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) :
    tsupport (f.prodEuclideanMul g) ⊆ tsupport f ×ˢ tsupport g := by
  rw [coe_prodEuclideanMul]
  exact tsupport_mulProd_subset f g

end ContMDiffMap

namespace Diffeomorph

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M M' N N' : Type*} [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M']
  [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N']
  {r : ℕ∞ω}

attribute [local instance] prodEuclideanChartedSpace

/-- The *product* $`(x, y) \mapsto (h_1 x, h_2 y)` of $`C^r` diffeomorphisms $`h_1 : M \simeq M'`
and $`h_2 : N \simeq N'`, as a $`C^r` diffeomorphism for the Euclidean product charts
{name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{k}^{n+m}`: Mathlib's
{name}`Diffeomorph.prodCongr`, for the product model, read through
{name}`TauCeti.prodEuclideanDiffeomorph`. -/
-- The body is exposed: fibres of bundles over `M' × N'` at its values, such as the external
-- tensor products `E (h₁ x) ⊗ F (h₂ y)`, are only well typed when `(h₁ x, h₂ y)` reduces.
@[expose]
def prodCongrProdEuclidean
    (h₁ : M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M')
    (h₂ : N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N') :
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯
      (M' × N') where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := by
    simpa using (prodEuclideanDiffeomorph r).symm.contMDiff.comp
      ((h₁.prodCongr h₂).contMDiff.comp (prodEuclideanDiffeomorph r).contMDiff)
  contMDiff_invFun := by
    simpa using (prodEuclideanDiffeomorph r).symm.contMDiff.comp
      ((h₁.symm.prodCongr h₂.symm).contMDiff.comp (prodEuclideanDiffeomorph r).contMDiff)

variable (h₁ : M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M')
  (h₂ : N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N')

/-- The product of two diffeomorphisms acts factorwise. -/
@[simp]
theorem coe_prodCongrProdEuclidean : ⇑(h₁.prodCongrProdEuclidean h₂) = Prod.map h₁ h₂ :=
  (rfl)

/-- The inverse of the product of two diffeomorphisms is the product of their inverses. -/
@[simp]
theorem prodCongrProdEuclidean_symm :
    (h₁.prodCongrProdEuclidean h₂).symm = h₁.symm.prodCongrProdEuclidean h₂.symm :=
  (rfl)

/-- *The differential of a product of diffeomorphisms along the first factor.* Restricted to the
first factor through the inclusion $`x \mapsto (x, y)`, the differential of $`(h_1, h_2)` at
$`(x, y)` is the differential of {lean}`h₁` followed by the inclusion $`x' \mapsto (x', h_2 y)`. -/
theorem mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left (hr : r ≠ 0) (p : M × N) :
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (h₁.prodCongrProdEuclidean h₂) p).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun x : M ↦ (x, p.2)) p.1) =
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun x : M' ↦ (x, h₂ p.2)) (h₁ p.1)).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) h₁ p.1) := by
  rw [← mfderiv_comp p.1 ((h₁.prodCongrProdEuclidean h₂).mdifferentiable hr _)
      ((contMDiff_prodMk_left_prodEuclideanChartedSpace p.2).mdifferentiableAt hr),
    ← mfderiv_comp p.1 ((contMDiff_prodMk_left_prodEuclideanChartedSpace (h₂ p.2)).mdifferentiableAt
      hr) (h₁.mdifferentiable hr _)]
  -- Both composites are `x ↦ (h₁ x, h₂ y)` by `coe_prodCongrProdEuclidean`, which holds by `rfl`;
  -- `simp` cannot rewrite inside `mfderiv`, whose tangent spaces depend on the map's values.
  rfl

/-- *The differential of a product of diffeomorphisms along the second factor.* Restricted to the
second factor through the inclusion $`y \mapsto (x, y)`, the differential of $`(h_1, h_2)` at
$`(x, y)` is the differential of {lean}`h₂` followed by the inclusion $`y' \mapsto (h_1 x, y')`. -/
theorem mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right (hr : r ≠ 0) (p : M × N) :
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (h₁.prodCongrProdEuclidean h₂) p).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun y : N ↦ (p.1, y)) p.2) =
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun y : N' ↦ (h₁ p.1, y)) (h₂ p.2)).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) h₂ p.2) := by
  rw [← mfderiv_comp p.2 ((h₁.prodCongrProdEuclidean h₂).mdifferentiable hr _)
      ((contMDiff_prodMk_right_prodEuclideanChartedSpace p.1).mdifferentiableAt hr),
    ← mfderiv_comp p.2
      ((contMDiff_prodMk_right_prodEuclideanChartedSpace (h₁ p.1)).mdifferentiableAt hr)
      (h₂.mdifferentiable hr _)]
  -- Both composites are `y ↦ (h₁ x, h₂ y)` by `coe_prodCongrProdEuclidean`, which holds by `rfl`;
  -- `simp` cannot rewrite inside `mfderiv`, whose tangent spaces depend on the map's values.
  rfl

variable (𝕜 n m M N r) in
/-- The product of diffeomorphisms of {lean}`M` and of {lean}`N` as a homomorphism from pairs of
diffeomorphisms to the diffeomorphism group of $`M \times N`, for the Euclidean product charts. A
pair of actions of groups $`G` on {lean}`M` and $`H` on {lean}`N` by diffeomorphisms composes with
it to the product action of $`G \times H` on $`M \times N`. -/
-- The body is exposed for the reason given at `Diffeomorph.prodCongrProdEuclidean`: fibres of
-- bundles at the values of the product action must reduce.
@[expose]
def prodCongrProdEuclideanHom :
    (M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M) ×
        (N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N) →*
      ((M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯ (M × N)) where
  toFun h := h.1.prodCongrProdEuclidean h.2
  map_one' := Diffeomorph.ext fun _ ↦ rfl
  map_mul' _ _ := Diffeomorph.ext fun _ ↦ rfl

@[simp]
theorem prodCongrProdEuclideanHom_apply
    (h : (M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M) ×
      (N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N)) :
    prodCongrProdEuclideanHom 𝕜 n m M N r h = h.1.prodCongrProdEuclidean h.2 :=
  (rfl)

end Diffeomorph
