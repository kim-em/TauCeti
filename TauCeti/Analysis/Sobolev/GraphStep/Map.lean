/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.MeasureTheory.Function.Lp.ProdLp
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps and products of weak-derivative graph spaces

A weak-derivative graph space {name}`TauCeti.WeakDerivStep` for the measure $`\mu`, the domain
$`\Omega`, the exponent $`p` and the field map $`\operatorname{base}` consists of the pairs
$`(x, Du)` of a point $`x` of a space $`X` and a weak derivative $`Du` of the field
$`\operatorname{base}(x) : L^p(\Omega, F)`. A continuous linear map $`M` from $`F` to $`F'` commutes
with weak derivatives ({name}`TauCeti.HasWeakFDerivOn.compLp`): if $`Du` is a weak derivative of
$`u`, then $`M \circ Du` is one of $`M \circ u`. So a continuous linear map $`L` from $`X` to $`X'`
that matches $`M` on fields, in the sense that
$`\operatorname{base}' \circ L = M \circ \operatorname{base}`, induces the continuous linear map

$`(x, Du) \mapsto (L(x), M \circ Du)` ({forward}`TauCeti.WeakDerivStep.mapL`)

between the graph spaces of $`\operatorname{base}` and $`\operatorname{base}'`.

The main application is to direct sums. For continuous linear maps $`\iota_1` from $`D_1` to $`F_1`
and $`\iota_2` from $`D_2` to $`F_2`, the graph space over $`\iota_1 \oplus \iota_2`, a continuous
linear map from $`\operatorname{WithLp}(q, D_1 \times D_2)` to
$`\operatorname{WithLp}(q, F_1 \times F_2)` ({name}`ContinuousLinearMap.withLpProdMap`) is the
product of the graph spaces over $`\iota_1` and $`\iota_2`
({forward}`TauCeti.WeakDerivStep.withLpProdEquiv`): a path in $`L^p(\Omega, D_1 \oplus D_2)` whose
image under $`\iota_1 \oplus \iota_2` is weakly differentiable is a pair of paths with the same
property, componentwise. For a compactly embedded common domain $`D` of Hilbert spaces $`H`, the
graph space over the map $`L^p(\Omega, D) \to L^p(\Omega, H)` induced by the embedding $`\iota`
({name}`ContinuousLinearMap.compLpL`) is $`L^p(\Omega, D) \cap W^{1,p}(\Omega, H)`, so this splits
the domain of a trajectory operator $`\partial_s + A(s)` along a direct sum of the spaces.

Likewise, isomorphisms $`V` from $`D` to $`D'` and $`U` from $`F` to $`F'` (both continuous linear
equivalences over $`\mathbb{R}`) intertwining two embeddings, $`\iota' \circ V = U \circ \iota`,
identify the graph spaces over the maps induced on $`L^p` by $`\iota` and $`\iota'`
({name}`ContinuousLinearMap.compLpL`) ({forward}`TauCeti.WeakDerivStep.mapEquiv`), by
$`u \mapsto V \circ u`. This transports the domain of a trajectory operator
along a change of trivialization of the spaces.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace WeakDerivStep

variable {E F F' X X' : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {Omega : Opens E}
  [IsLocallyFiniteMeasure (mu.restrict Omega)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Map

variable [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup X'] [Module ℝ X'] [TopologicalSpace X']

/-- *The map of graph spaces induced by compatible maps.* If {lean}`L : X →L[ℝ] X'` and
{lean}`M : F →L[ℝ] F'` satisfy $`\operatorname{base}' \circ L = M \circ \operatorname{base}`, the
map $`(x, Du) \mapsto (L(x), M \circ Du)` sends the graph space of {lean}`base` to that of
{lean}`base'`: $`M \circ Du` is a weak derivative of
$`M \circ \operatorname{base}(x) = \operatorname{base}'(L(x))`. -/
def mapL (base : X →L[ℝ] Lp F p (mu.restrict Omega)) (base' : X' →L[ℝ] Lp F' p (mu.restrict Omega))
    (L : X →L[ℝ] X') (M : F →L[ℝ] F')
    (h : base'.comp L = (M.compLpL p (mu.restrict Omega)).comp base) :
    WeakDerivStep mu Omega p base →L[ℝ] WeakDerivStep mu Omega p base' :=
  ContinuousLinearMap.codRestrict
    ((L.withLpProdMap 2
        ((ContinuousLinearMap.compL ℝ E F F' M).compLpL p (mu.restrict Omega))).comp
      (weakDerivStepSubmodule mu Omega p base).toSubmodule.subtypeL)
    _ fun u ↦ (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).mpr <| by
      have hu := hasWeakFDerivOn_base_prev base u
      rw [prev_coe, weakFDeriv_coe] at hu
      have hL : base' (L (WithLp.fst u.val)) = M.compLp (base (WithLp.fst u.val)) := by
        simpa using DFunLike.congr_fun h (WithLp.fst u.val)
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, hL,
        ContinuousLinearMap.compLpL_apply]
      exact hu.compLp M

variable (base : X →L[ℝ] Lp F p (mu.restrict Omega)) (base' : X' →L[ℝ] Lp F' p (mu.restrict Omega))
  (L : X →L[ℝ] X') (M : F →L[ℝ] F')
  (h : base'.comp L = (M.compLpL p (mu.restrict Omega)).comp base)

/-- The point of {lean}`mapL base base' L M h u` is the image under {lean}`L` of the point of
{lean}`u`. -/
@[simp]
theorem prev_mapL (u : WeakDerivStep mu Omega p base) :
    prev base' (mapL base base' L M h u) = L (prev base u) := by
  simp [prev_coe, mapL]

/-- The weak derivative of {lean}`mapL base base' L M h u` is that of {lean}`u` followed by
{lean}`M`. -/
@[simp]
theorem weakFDeriv_mapL (u : WeakDerivStep mu Omega p base) :
    weakFDeriv base' (mapL base base' L M h u) =
      (ContinuousLinearMap.compL ℝ E F F' M).compLpL p (mu.restrict Omega) (weakFDeriv base u) := by
  simp [weakFDeriv_coe, mapL]

/-- If $`A' \circ (M \circ \cdot) = N \circ A`, then reading the weak derivative through {lean}`A'`
after {name}`mapL` is reading it through {lean}`A` and then applying {lean}`N`. -/
theorem compLpL_comp_weakFDerivL_comp_mapL {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] (A : (E →L[ℝ] F) →L[ℝ] G)
    (A' : (E →L[ℝ] F') →L[ℝ] G') (N : G →L[ℝ] G')
    (hA : A'.comp (ContinuousLinearMap.compL ℝ E F F' M) = N.comp A) :
    ((A'.compLpL p (mu.restrict Omega)).comp (weakFDerivL base')).comp (mapL base base' L M h) =
      (N.compLpL p (mu.restrict Omega)).comp
        ((A.compLpL p (mu.restrict Omega)).comp (weakFDerivL base)) := by
  ext1 u
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, weakFDerivL_apply,
    weakFDeriv_mapL, ContinuousLinearMap.compLpL_compLpL, hA]

end Map

section Compat

variable {α D₁ D₂ F₁ F₂ : Type*} {m : MeasurableSpace α} {μ : Measure α} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (ι₁ : D₁ →L[ℝ] F₁) (ι₂ : D₂ →L[ℝ] F₂)

/-! The compatibilities of $`\iota_1 \oplus \iota_2` with the projections onto and inclusions of the
factors, in the form required by {forward}`TauCeti.WeakDerivStep.mapL`. -/

private theorem withLpProd_fst_compat :
    (ι₁.compLpL p μ).comp ((WithLp.fstL q ℝ D₁ D₂).compLpL p μ) =
      ((WithLp.fstL q ℝ F₁ F₂).compLpL p μ).comp ((ι₁.withLpProdMap q ι₂).compLpL p μ) :=
  ContinuousLinearMap.compLpL_comp_compLpL_eq (by ext; simp)

private theorem withLpProd_snd_compat :
    (ι₂.compLpL p μ).comp ((WithLp.sndL q ℝ D₁ D₂).compLpL p μ) =
      ((WithLp.sndL q ℝ F₁ F₂).compLpL p μ).comp ((ι₁.withLpProdMap q ι₂).compLpL p μ) :=
  ContinuousLinearMap.compLpL_comp_compLpL_eq (by ext; simp)

private theorem withLpProd_inl_compat :
    ((ι₁.withLpProdMap q ι₂).compLpL p μ).comp
        ((((WithLp.prodContinuousLinearEquiv q ℝ D₁ D₂).symm :
            D₁ × D₂ →L[ℝ] WithLp q (D₁ × D₂)).comp
              (ContinuousLinearMap.inl ℝ D₁ D₂)).compLpL p μ) =
      ((((WithLp.prodContinuousLinearEquiv q ℝ F₁ F₂).symm :
          F₁ × F₂ →L[ℝ] WithLp q (F₁ × F₂)).comp
            (ContinuousLinearMap.inl ℝ F₁ F₂)).compLpL p μ).comp
        (ι₁.compLpL p μ) :=
  ContinuousLinearMap.compLpL_comp_compLpL_eq (by ext; simp)

private theorem withLpProd_inr_compat :
    ((ι₁.withLpProdMap q ι₂).compLpL p μ).comp
        ((((WithLp.prodContinuousLinearEquiv q ℝ D₁ D₂).symm :
            D₁ × D₂ →L[ℝ] WithLp q (D₁ × D₂)).comp
              (ContinuousLinearMap.inr ℝ D₁ D₂)).compLpL p μ) =
      ((((WithLp.prodContinuousLinearEquiv q ℝ F₁ F₂).symm :
          F₁ × F₂ →L[ℝ] WithLp q (F₁ × F₂)).comp
            (ContinuousLinearMap.inr ℝ F₁ F₂)).compLpL p μ).comp
        (ι₂.compLpL p μ) :=
  ContinuousLinearMap.compLpL_comp_compLpL_eq (by ext; simp)

end Compat

section Prod

variable {D₁ D₂ F₁ F₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [NormedAddCommGroup D₂]
  [NormedSpace ℝ D₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (ι₁ : D₁ →L[ℝ] F₁) (ι₂ : D₂ →L[ℝ] F₂)

/-- The splitting $`u \mapsto (u_1, u_2)` underlying
{forward}`TauCeti.WeakDerivStep.withLpProdEquiv`. -/
private def withLpProdSplit :
    WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
        WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega)) :=
  (mapL _ _ _ _ (withLpProd_fst_compat ι₁ ι₂)).prod (mapL _ _ _ _ (withLpProd_snd_compat ι₁ ι₂))

/-- The pairing $`(u_1, u_2) \mapsto u` underlying the inverse of
{forward}`TauCeti.WeakDerivStep.withLpProdEquiv`. -/
private def withLpProdPair :
    WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
        WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega)) :=
  (mapL _ _ _ _ (withLpProd_inl_compat ι₁ ι₂)).coprod (mapL _ _ _ _ (withLpProd_inr_compat ι₁ ι₂))

private theorem prev_withLpProdSplit
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    (prev _ (withLpProdSplit ι₁ ι₂ u).1, prev _ (withLpProdSplit ι₁ ι₂ u).2) =
      Lp.withLpProdEquiv ℝ q (mu.restrict Omega) (prev _ u) := by
  simp only [withLpProdSplit, ContinuousLinearMap.prod_apply, prev_mapL,
    Lp.withLpProdEquiv_apply]

private theorem prev_withLpProdPair
    (w : WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
      WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega))) :
    prev _ (withLpProdPair (q := q) ι₁ ι₂ w) =
      (Lp.withLpProdEquiv ℝ q (mu.restrict Omega)).symm (prev _ w.1, prev _ w.2) := by
  simp only [withLpProdPair, ContinuousLinearMap.coprod_apply, prev_add, prev_mapL,
    Lp.withLpProdEquiv_symm_apply]

variable [FiniteDimensional ℝ E] [BorelSpace E]

private theorem withLpProdSplit_comp_withLpProdPair :
    (withLpProdSplit (mu := mu) (Omega := Omega) (p := p) (q := q) ι₁ ι₂).comp
      (withLpProdPair ι₁ ι₂) = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h := prev_withLpProdSplit (mu := mu) (Omega := Omega) (p := p) ι₁ ι₂
    (withLpProdPair (mu := mu) (Omega := Omega) (p := p) (q := q) ι₁ ι₂ w)
  rw [prev_withLpProdPair, ContinuousLinearEquiv.apply_symm_apply, Prod.ext_iff] at h
  exact Prod.ext (ext h.1) (ext h.2)

private theorem withLpProdPair_comp_withLpProdSplit :
    (withLpProdPair (mu := mu) (Omega := Omega) (p := p) (q := q) ι₁ ι₂).comp
      (withLpProdSplit ι₁ ι₂) = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  rw [ContinuousLinearMap.comp_apply, prev_withLpProdPair, prev_withLpProdSplit,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

/-- *The graph space over a direct sum is the product of the graph spaces.* For continuous linear
maps {lean}`ι₁ : D₁ →L[ℝ] F₁` and {lean}`ι₂ : D₂ →L[ℝ] F₂`, a path $`u` in
$`L^p(\Omega, \operatorname{WithLp}(q, D_1 \times D_2))` has $`(\iota_1 \oplus \iota_2) \circ u`
weakly differentiable exactly when its components $`u_1` and $`u_2` have $`\iota_1 \circ u_1` and
$`\iota_2 \circ u_2` weakly differentiable. This continuous linear equivalence sends $`u` to
$`(u_1, u_2)`. -/
def withLpProdEquiv :
    WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega)) ≃L[ℝ]
      WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
        WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega)) :=
  .ofContinuousLinearMap (withLpProdSplit ι₁ ι₂) (withLpProdPair ι₁ ι₂)
    (withLpProdSplit_comp_withLpProdPair ι₁ ι₂) (withLpProdPair_comp_withLpProdSplit ι₁ ι₂)

/-- The first component of {lean}`TauCeti.WeakDerivStep.withLpProdEquiv ι₁ ι₂ u` is the path of
first components of {lean}`u`. -/
@[simp]
theorem prev_withLpProdEquiv_fst
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    prev _ (withLpProdEquiv ι₁ ι₂ u).1 =
      (WithLp.fstL q ℝ D₁ D₂).compLpL p (mu.restrict Omega) (prev _ u) :=
  prev_mapL _ _ _ _ _ u

/-- The second component of {lean}`TauCeti.WeakDerivStep.withLpProdEquiv ι₁ ι₂ u` is the path of
second components of {lean}`u`. -/
@[simp]
theorem prev_withLpProdEquiv_snd
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    prev _ (withLpProdEquiv ι₁ ι₂ u).2 =
      (WithLp.sndL q ℝ D₁ D₂).compLpL p (mu.restrict Omega) (prev _ u) :=
  prev_mapL _ _ _ _ _ u

/-- The inverse of {name}`TauCeti.WeakDerivStep.withLpProdEquiv` applied to {lean}`ι₁` and
{lean}`ι₂` pairs the paths of its two arguments. -/
@[simp]
theorem prev_withLpProdEquiv_symm
    (w : WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
      WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega))) :
    prev _ ((withLpProdEquiv (q := q) ι₁ ι₂).symm w) =
      (Lp.withLpProdEquiv ℝ q (mu.restrict Omega)).symm (prev _ w.1, prev _ w.2) :=
  prev_withLpProdPair ι₁ ι₂ w

/-- The weak derivative of the first component of
{lean}`TauCeti.WeakDerivStep.withLpProdEquiv ι₁ ι₂ u` is the first component of the weak derivative
of {lean}`u`. -/
@[simp]
theorem weakFDeriv_withLpProdEquiv_fst
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (withLpProdEquiv ι₁ ι₂ u).1 =
      (ContinuousLinearMap.compL ℝ E _ _ (WithLp.fstL q ℝ F₁ F₂)).compLpL p (mu.restrict Omega)
        (weakFDeriv _ u) :=
  weakFDeriv_mapL _ _ _ _ _ u

/-- The weak derivative of the second component of
{lean}`TauCeti.WeakDerivStep.withLpProdEquiv ι₁ ι₂ u` is the second component of the weak derivative
of {lean}`u`. -/
@[simp]
theorem weakFDeriv_withLpProdEquiv_snd
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (withLpProdEquiv ι₁ ι₂ u).2 =
      (ContinuousLinearMap.compL ℝ E _ _ (WithLp.sndL q ℝ F₁ F₂)).compLpL p (mu.restrict Omega)
        (weakFDeriv _ u) :=
  weakFDeriv_mapL _ _ _ _ _ u

/-- The weak derivative of the inverse of {name}`TauCeti.WeakDerivStep.withLpProdEquiv` applied to
{lean}`ι₁` and {lean}`ι₂` pairs the weak derivatives of its two arguments: it is their sum after the
inclusions of the factors. -/
@[simp]
theorem weakFDeriv_withLpProdEquiv_symm
    (w : WeakDerivStep mu Omega p (ι₁.compLpL p (mu.restrict Omega)) ×
      WeakDerivStep mu Omega p (ι₂.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ ((withLpProdEquiv (q := q) ι₁ ι₂).symm w) =
      (ContinuousLinearMap.compL ℝ E _ _ (((WithLp.prodContinuousLinearEquiv q ℝ F₁ F₂).symm :
          F₁ × F₂ →L[ℝ] WithLp q (F₁ × F₂)).comp (ContinuousLinearMap.inl ℝ F₁ F₂))).compLpL p
          (mu.restrict Omega) (weakFDeriv _ w.1) +
        (ContinuousLinearMap.compL ℝ E _ _ (((WithLp.prodContinuousLinearEquiv q ℝ F₁ F₂).symm :
          F₁ × F₂ →L[ℝ] WithLp q (F₁ × F₂)).comp (ContinuousLinearMap.inr ℝ F₁ F₂))).compLpL p
          (mu.restrict Omega) (weakFDeriv _ w.2) := by
  rw [← weakFDerivL_apply]
  simp only [withLpProdEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, withLpProdPair,
    ContinuousLinearMap.coprod_apply, map_add, weakFDerivL_apply, weakFDeriv_mapL]

end Prod

section Equiv

variable {D D' : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D']
  [NormedSpace ℝ D'] {ι : D →L[ℝ] F} {ι' : D' →L[ℝ] F'} (V : D ≃L[ℝ] D') (U : F ≃L[ℝ] F')

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- *The graph spaces over intertwined embeddings are isomorphic.* If isomorphisms
{lean}`V : D ≃L[ℝ] D'` and {lean}`U : F ≃L[ℝ] F'` intertwine the embeddings,
$`\iota' \circ V = U \circ \iota`, then a path $`u` in $`L^p(\Omega, D)` has $`\iota \circ u` weakly
differentiable exactly when $`V \circ u` has $`\iota' \circ V \circ u` weakly differentiable. This
continuous linear equivalence sends $`u` to $`V \circ u`, and the weak derivative of
$`\iota \circ u` to that of $`U \circ \iota \circ u`. -/
def mapEquiv (h : ι'.comp (V : D →L[ℝ] D') = (U : F →L[ℝ] F').comp ι) :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) ≃L[ℝ]
      WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega)) :=
  .ofContinuousLinearMap
    (mapL _ _ ((V : D →L[ℝ] D').compLpL p (mu.restrict Omega)) (U : F →L[ℝ] F')
      (ContinuousLinearMap.compLpL_comp_compLpL_eq h))
    (mapL _ _ ((V.symm : D' →L[ℝ] D).compLpL p (mu.restrict Omega)) (U.symm : F' →L[ℝ] F)
      (ContinuousLinearMap.compLpL_comp_compLpL_eq ((V.comp_symm_eq_symm_comp_iff U).2 h)))
    (ContinuousLinearMap.ext fun w ↦ ext <| by simp)
    (ContinuousLinearMap.ext fun u ↦ ext <| by simp)

variable (h : ι'.comp (V : D →L[ℝ] D') = (U : F →L[ℝ] F').comp ι)

/-- The path of {lean}`TauCeti.WeakDerivStep.mapEquiv V U h u` is the path of {lean}`u` followed by
{lean}`V`. -/
@[simp]
theorem prev_mapEquiv (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    prev _ (mapEquiv V U h u) = (V : D →L[ℝ] D').compLpL p (mu.restrict Omega) (prev _ u) :=
  prev_mapL _ _ _ _ (ContinuousLinearMap.compLpL_comp_compLpL_eq h) u

/-- The weak derivative of {lean}`TauCeti.WeakDerivStep.mapEquiv V U h u` is that of {lean}`u`
followed by {lean}`U`. -/
@[simp]
theorem weakFDeriv_mapEquiv (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (mapEquiv V U h u) =
      (ContinuousLinearMap.compL ℝ E F F' (U : F →L[ℝ] F')).compLpL p (mu.restrict Omega)
        (weakFDeriv _ u) :=
  weakFDeriv_mapL _ _ _ _ (ContinuousLinearMap.compLpL_comp_compLpL_eq h) u

/-- The path of {lean}`(TauCeti.WeakDerivStep.mapEquiv V U h).symm w` is the path of {lean}`w`
followed by $`V^{-1}`. -/
@[simp]
theorem prev_mapEquiv_symm (w : WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega))) :
    prev _ ((mapEquiv V U h).symm w) =
      (V.symm : D' →L[ℝ] D).compLpL p (mu.restrict Omega) (prev _ w) :=
  prev_mapL _ _ _ _
    (ContinuousLinearMap.compLpL_comp_compLpL_eq ((V.comp_symm_eq_symm_comp_iff U).2 h)) w

/-- The weak derivative of {lean}`(TauCeti.WeakDerivStep.mapEquiv V U h).symm w` is that of
{lean}`w` followed by $`U^{-1}`. -/
@[simp]
theorem weakFDeriv_mapEquiv_symm
    (w : WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ ((mapEquiv V U h).symm w) =
      (ContinuousLinearMap.compL ℝ E F' F (U.symm : F' →L[ℝ] F)).compLpL p (mu.restrict Omega)
        (weakFDeriv _ w) :=
  weakFDeriv_mapL _ _ _ _
    (ContinuousLinearMap.compLpL_comp_compLpL_eq ((V.comp_symm_eq_symm_comp_iff U).2 h)) w

end Equiv

end WeakDerivStep

end TauCeti
