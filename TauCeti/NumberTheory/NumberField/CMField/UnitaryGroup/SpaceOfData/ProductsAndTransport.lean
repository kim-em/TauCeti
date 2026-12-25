/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.Analysis.Complex.RingHomIsometric
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of data and changes of coordinates

Let $`E` be a CM field with Weil data $`(j, \alpha, \upsilon)`. This file treats two constructions
on the spaces of data $`\mathcal{S}(V)` ({name}`TauCeti.WeilData.spaceOfData`).

*Products.* A bijection $`e : n_1 \oplus n_2 \simeq n` with $`s \circ e = s_1 \sqcup s_2` splits
$`\mathbb{A}^n` as $`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2}` ({name}`TauCeti.adelicSplitEquiv`),
along which the adelic Heisenberg datum of the signs $`s` is the product of those of $`s_1` and
$`s_2` ({name}`TauCeti.adelicHeisenbergDatum_adelicSplitEquiv`); both are in
{module}`TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum`. The adelic vacuum splits in the
same way ({forward}`TauCeti.WeilData.adelicVacuum_adelicSplitEquiv`), so the adelic datum and vacuum
of $`s` are the orthogonal sum of those of $`s_1` and $`s_2`
({forward}`TauCeti.WeilData.splitOrthogonalSum`). The tensor product of the orthogonal sum is the
product of data $`(f_1 \boxtimes f_2)(x) = f_1(x_1) f_2(x_2)` ({forward}`TauCeti.WeilData.boxProd`),
a bounded bilinear map $`\mathcal{S}(V_1) \times \mathcal{S}(V_2) \to \mathcal{S}(V)` with
$`\operatorname{vac} \boxtimes \operatorname{vac} = \operatorname{vac}`,
$`\varrho(x)(f_1 \boxtimes f_2) = \varrho(x_1) f_1 \boxtimes \varrho(x_2) f_2`,
$`\|f_1 \boxtimes f_2\| = \|f_1\| \|f_2\|` and
$`\langle f_1 \boxtimes f_2, f_1' \boxtimes f_2'\rangle = \langle f_1, f_1'\rangle \langle f_2, f_2'\rangle`.
It is compatible with the real insertion:
$`(v_1 \otimes f_1) \boxtimes (v_2 \otimes f_2) = (v_1 \boxtimes v_2) \otimes (f_1 \boxtimes f_2)`,
where $`v_1 \boxtimes v_2` is the external product {name}`TauCeti.Fock.boxProd` of Fock vectors
along the induced splitting {name}`TauCeti.Fock.blockSplitEquiv` of the real coordinates.

*Changes of coordinates.* Let $`\sigma` be an isometric ring endomorphism of $`\mathbb{C}` (in the
uses, the identity or complex conjugation). A change of coordinates
{forward}`TauCeti.WeilData.CoordChange` is a pair of a change $`A` of the real coordinates that
keeps the Gaussian and keeps the Fock datum up to $`\sigma`, and an additive homeomorphism $`B` of
the finite coordinates that keeps the finite vacuum and keeps the finite datum
$`\psi_0(\tfrac{1}{2} y^* x)` up to $`\sigma`; the finite vacuum is kept when
$`B(\hat{O}^n) = \hat{O}^{n_1}` and $`B(x)^* B(x) = -x^* x`. Read in the real and finite coordinates
it is an isomorphism $`\varphi : \mathbb{A}^n \simeq \mathbb{A}^{n_1}` that keeps the adelic vacuum
and the adelic Heisenberg datum up to $`\sigma`, and $`D_{\varphi} f = \sigma \circ f \circ \varphi`
({forward}`TauCeti.WeilData.CoordChange.map`) is a norm-preserving bijective $`\sigma`-semilinear
map $`\mathcal{S}(V_1) \to \mathcal{S}(V)` with
$`D_{\varphi}(\varrho(\varphi x) f) = \varrho(x) D_{\varphi} f` and
$`D_{\varphi} \operatorname{vac} = \operatorname{vac}`, compatible with the real insertion.

## Main definitions

* {forward}`TauCeti.WeilData.splitOrthogonalSum`: the adelic datum as an orthogonal sum along the
  splitting.
* {forward}`TauCeti.WeilData.boxProd`: the product $`f_1 \boxtimes f_2` of data.
* {forward}`TauCeti.WeilData.CoordChange`: a change of coordinates, with its isomorphism
  {forward}`TauCeti.WeilData.CoordChange.equiv` of adelic vectors.
* {forward}`TauCeti.WeilData.CoordChange.map`, {forward}`TauCeti.WeilData.CoordChange.realMap`: the
  transport of data and of Fock vectors of the real coordinates along a change of coordinates.

## Main results

* {forward}`TauCeti.WeilData.adelicVacuum_adelicSplitEquiv`: the adelic vacuum along a splitting.
* {forward}`TauCeti.WeilData.boxProd_apply`, {forward}`TauCeti.WeilData.boxProd_dataVacuum`,
  {forward}`TauCeti.WeilData.dataHeisenbergRep_boxProd`, {forward}`TauCeti.WeilData.norm_boxProd`,
  {forward}`TauCeti.WeilData.innerSL_boxProd`, {forward}`TauCeti.WeilData.boxProd_realIntegrated`:
  the product of data.
* {forward}`TauCeti.WeilData.CoordChange.map_adelicHeisenbergDatum_equiv`,
  {forward}`TauCeti.WeilData.CoordChange.adelicVacuum_equiv`: a change of coordinates keeps the
  adelic datum up to $`\sigma` and the adelic vacuum.
* {forward}`TauCeti.WeilData.CoordChange.map_apply`,
  {forward}`TauCeti.WeilData.CoordChange.norm_map`,
  {forward}`TauCeti.WeilData.CoordChange.map_dataVacuum`,
  {forward}`TauCeti.WeilData.CoordChange.map_dataHeisenbergRep`,
  {forward}`TauCeti.WeilData.CoordChange.innerSL_map`,
  {forward}`TauCeti.WeilData.CoordChange.map_bijective`,
  {forward}`TauCeti.WeilData.CoordChange.map_realIntegrated`: the transport of data.
* {forward}`TauCeti.WeilData.CoordChange.norm_realMap`,
  {forward}`TauCeti.WeilData.CoordChange.innerSL_realMap`,
  {forward}`TauCeti.WeilData.CoordChange.realMap_bijective`: the transport of Fock vectors.

The adelic Weil representations of block diagonal elements on products and of intertwined elements
under transport are in
{module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep`.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0), file
[src/Lib/Weil/Construction/ProductsAndTransport.lean][ProductsAndTransport] (New.Space.boxProd,
New.Space.boxProd_val, New.Space.rho_boxProd, New.Space.boxProd_rho,
New.Space.boxProd_vacElem, New.Space.boxProd_integrated, New.CoordChange,
New.CoordChange.beta_phi, New.CoordChange.vacuumFn_apply, New.CoordChange.map,
New.CoordChange.map_rho, New.CoordChange.map_vacElem, New.CoordChange.realMap,
New.CoordChange.map_integrated). That repository descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here both
constructions are instances of the abstract orthogonal sums and transport of reproducing models,
{name}`TauCeti.HeisenbergDatum.OrthogonalSum.tmul` and {name}`TauCeti.ReproducingModel.transport`,
and a change of coordinates is given by its real and finite parts, the isomorphism of adelic vectors
being derived from them.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[ProductsAndTransport]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/ProductsAndTransport.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] {n n₁ n₂ : Type*} {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

variable {e : n₁ ⊕ n₂ ≃ n} [NumberField E]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Products of data -/

/-- In the real and finite coordinates, the splitting of adelic vectors is the splitting of the
real coordinates times the splitting of the finite coordinates. -/
theorem adelicSplitEquiv_coordEquiv (y₁ : InfinitePlace E × n₁ → ℂ) (z₁ : n₁ → 𝔸ᶠ[E])
    (y₂ : InfinitePlace E × n₂ → ℂ) (z₂ : n₂ → 𝔸ᶠ[E]) :
    adelicSplitEquiv E e (W.coordEquiv (y₁, z₁), W.coordEquiv (y₂, z₂)) =
      W.coordEquiv (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂),
        Sum.elim z₁ z₂ ∘ e.symm) := by
  refine Prod.ext (funext fun i ↦ funext fun w ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j | j, rfl⟩ := e.surjective i
    · have h :=
        Fock.coordSumEquiv_apply (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂) (.inl (w, j))
      simp only [Fock.blockSplitEquiv_inl, Sum.elim_inl] at h
      simp [realCoord_apply, h]
    · have h :=
        Fock.coordSumEquiv_apply (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂) (.inr (w, j))
      simp only [Fock.blockSplitEquiv_inr, Sum.elim_inr] at h
      simp [realCoord_apply, h]
  · obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

/-- The splitting of adelic vectors carries a pair of real vectors to the real vector of their
join along the induced splitting of the real coordinates. -/
theorem adelicSplitEquiv_realVec (y₁ : InfinitePlace E × n₁ → ℂ) (y₂ : InfinitePlace E × n₂ → ℂ) :
    adelicSplitEquiv E e (W.realVec y₁, W.realVec y₂) =
      W.realVec (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂)) := by
  have h := W.adelicSplitEquiv_coordEquiv (e := e) y₁ 0 y₂ 0
  simp only [Sum.elim_zero_zero, Pi.zero_comp, coordEquiv_apply, map_zero] at h
  rwa [realVec_apply, realVec_apply, realVec_apply]

end WeilData

variable [Fintype n] [Fintype n₁] [Fintype n₂]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- *The adelic vacuum along a splitting*: the adelic vacuum of $`\mathbb{A}^n` at the vector with
parts $`x_1 \in \mathbb{A}^{n_1}` and $`x_2 \in \mathbb{A}^{n_2}` is the product of the adelic vacua
of $`x_1` and $`x_2`. -/
theorem adelicVacuum_adelicSplitEquiv
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    W.adelicVacuum n (adelicSplitEquiv E e x) = W.adelicVacuum n₁ x.1 * W.adelicVacuum n₂ x.2 := by
  obtain ⟨⟨⟨y₁, z₁⟩, ⟨y₂, z₂⟩⟩, rfl⟩ :
      ∃ p : ((InfinitePlace E × n₁ → ℂ) × (n₁ → 𝔸ᶠ[E])) ×
        ((InfinitePlace E × n₂ → ℂ) × (n₂ → 𝔸ᶠ[E])),
        (W.coordEquiv p.1, W.coordEquiv p.2) = x :=
    ⟨(W.coordEquiv.symm x.1, W.coordEquiv.symm x.2), by simp⟩
  rw [adelicSplitEquiv_coordEquiv, adelicVacuum_coordEquiv, adelicVacuum_coordEquiv,
    adelicVacuum_coordEquiv, Fock.gaussian_coordSumEquiv,
    finiteVacuum_sumElim_comp_symm]
  ring

end WeilData

variable [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

section Product

/-- *The adelic datum along a splitting as an orthogonal sum*: if $`e : n_1 \oplus n_2 \simeq n`
carries the signs {lean}`s` to {lean}`s₁` followed by {lean}`s₂`, the adelic datum and the adelic
vacuum of {lean}`s` are the orthogonal sum of those of {lean}`s₁` and {lean}`s₂` along the splitting
of adelic vectors. -/
def splitOrthogonalSum (hs : s ∘ e = Sum.elim s₁ s₂) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).OrthogonalSum
      (adelicHeisenbergDatum n₁ (W.j / 2) W.half_j_mem_skewAdjoint s₁)
      (adelicHeisenbergDatum n₂ (W.j / 2) W.half_j_mem_skewAdjoint s₂)
      (W.adelicVacuum n) (W.adelicVacuum n₁) (W.adelicVacuum n₂) where
  equiv := adelicSplitEquiv E e
  apply_equiv_equiv := adelicHeisenbergDatum_adelicSplitEquiv _ _ hs
  vacuum_equiv := W.adelicVacuum_adelicSplitEquiv

@[simp]
theorem splitOrthogonalSum_equiv (hs : s ∘ e = Sum.elim s₁ s₂) :
    (W.splitOrthogonalSum hs).equiv = adelicSplitEquiv E e :=
  (rfl)

variable (hs : s ∘ e = Sum.elim s₁ s₂)

/-- The *product of data* $`f_1 \boxtimes f_2` along a splitting $`e : n_1 \oplus n_2 \simeq n`
compatible with the signs: the bounded bilinear map
$`\mathcal{S}(V_1) \times \mathcal{S}(V_2) \to \mathcal{S}(V)` with
$`(f_1 \boxtimes f_2)(x) = f_1(x_1) f_2(x_2)` ({forward}`TauCeti.WeilData.boxProd_apply`), the
tensor product of the orthogonal sum {name}`TauCeti.WeilData.splitOrthogonalSum`. -/
def boxProd : W.spaceOfData s₁ →L[ℂ] W.spaceOfData s₂ →L[ℂ] W.spaceOfData s :=
  (W.splitOrthogonalSum hs).tmul (W.vacuumMeasure n)

/-- The product of data is the tensor product of the orthogonal sum
{name}`TauCeti.WeilData.splitOrthogonalSum`. -/
theorem boxProd_eq : W.boxProd hs = (W.splitOrthogonalSum hs).tmul (W.vacuumMeasure n) :=
  (rfl)

/-- The product of data is the product of functions: $`(f_1 \boxtimes f_2)(x) = f_1(x_1) f_2(x_2)`,
where $`x_1` and $`x_2` are the two parts of {lean}`x`. -/
@[simp]
theorem boxProd_apply (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂)
    (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.boxProd hs f₁ f₂ x =
      f₁ ((adelicSplitEquiv E e).symm x).1 * f₂ ((adelicSplitEquiv E e).symm x).2 :=
  HeisenbergDatum.OrthogonalSum.tmul_apply _ f₁ f₂ x

/-- The product of data at the vector with parts $`x_1` and $`x_2` is $`f_1(x_1) f_2(x_2)`. -/
theorem boxProd_apply_adelicSplitEquiv (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂)
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    W.boxProd hs f₁ f₂ (adelicSplitEquiv E e x) = f₁ x.1 * f₂ x.2 := by
  rw [boxProd_apply, ContinuousAddEquiv.symm_apply_apply]

/-- The product of the vacua is the vacuum:
$`\operatorname{vac} \boxtimes \operatorname{vac} = \operatorname{vac}`. -/
@[simp]
theorem boxProd_dataVacuum : W.boxProd hs (W.dataVacuum s₁) (W.dataVacuum s₂) = W.dataVacuum s := by
  rw [dataVacuum_eq, dataVacuum_eq, dataVacuum_eq]
  exact HeisenbergDatum.OrthogonalSum.tmul_vacuum _

/-- The Heisenberg operators act factorwise on products:
$`\varrho(x)(f_1 \boxtimes f_2) = \varrho(x_1) f_1 \boxtimes \varrho(x_2) f_2`, where $`x_1` and
$`x_2` are the two parts of {lean}`x`. -/
theorem dataHeisenbergRep_boxProd (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.dataHeisenbergRep s x (W.boxProd hs f₁ f₂) =
      W.boxProd hs (W.dataHeisenbergRep s₁ ((adelicSplitEquiv E e).symm x).1 f₁)
        (W.dataHeisenbergRep s₂ ((adelicSplitEquiv E e).symm x).2 f₂) := by
  rw [dataHeisenbergRep_eq, dataHeisenbergRep_eq, dataHeisenbergRep_eq]
  exact HeisenbergDatum.OrthogonalSum.heisenbergRep_tmul _ f₁ f₂ x

/-- A product of Heisenberg translates is a Heisenberg translate of the product:
$`\varrho(y_1) f_1 \boxtimes \varrho(y_2) f_2 = \varrho(y)(f_1 \boxtimes f_2)`, where $`y` is the
vector with parts {lean}`y₁` and {lean}`y₂`. -/
theorem boxProd_dataHeisenbergRep (y₁ : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]))
    (y₂ : (n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) (f₁ : W.spaceOfData s₁)
    (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.dataHeisenbergRep s₁ y₁ f₁) (W.dataHeisenbergRep s₂ y₂ f₂) =
      W.dataHeisenbergRep s (adelicSplitEquiv E e (y₁, y₂)) (W.boxProd hs f₁ f₂) := by
  rw [dataHeisenbergRep_boxProd, ContinuousAddEquiv.symm_apply_apply]

/-- The norm of a product of data is the product of the norms:
$`\|f_1 \boxtimes f_2\| = \|f_1\| \|f_2\|`. -/
theorem norm_boxProd (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    ‖W.boxProd hs f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ :=
  HeisenbergDatum.OrthogonalSum.norm_tmul _ f₁ f₂

/-- The product of data is multiplicative for the inner product:
$`\langle f_1 \boxtimes f_2, f_1' \boxtimes f_2'\rangle = \langle f_1, f_1'\rangle \langle f_2, f_2'\rangle`.
-/
theorem innerSL_boxProd (f₁ f₁' : W.spaceOfData s₁) (f₂ f₂' : W.spaceOfData s₂) :
    ReproducingModel.innerSL (W.boxProd hs f₁ f₂) (W.boxProd hs f₁' f₂') =
      ReproducingModel.innerSL f₁ f₁' * ReproducingModel.innerSL f₂ f₂' :=
  HeisenbergDatum.OrthogonalSum.innerSL_tmul _ f₁ f₁' f₂ f₂'

/-- *Real insertion into products*:
$`(v_1 \otimes f_1) \boxtimes (v_2 \otimes f_2) = (v_1 \boxtimes v_2) \otimes (f_1 \boxtimes f_2)`,
where $`v \otimes f` is the real insertion of a Fock vector $`v` of the real coordinates and
$`v_1 \boxtimes v_2` is the external product of Fock vectors along the induced splitting of the real
coordinates. -/
theorem boxProd_realIntegrated [DecidableEq (InfinitePlace E)]
    (v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₂)) (f₁ : W.spaceOfData s₁)
    (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.realIntegrated s₁ v₁ f₁) (W.realIntegrated s₂ v₂ f₂) =
      W.realIntegrated s (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _ hs) v₁ v₂)
        (W.boxProd hs f₁ f₂) := by
  set F := W.boxProd hs f₁ f₂
  set G : (InfinitePlace E × n₁ → ℂ) × (InfinitePlace E × n₂ → ℂ) → W.spaceOfData s :=
    fun p ↦ W.dataHeisenbergRep s
      (W.realVec (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) p)) F
  -- Inserting `v₂` into the second factor of a product of a translate of `f₁` with `v₂ ⊗ f₂`.
  have h_inner (y₁ : InfinitePlace E × n₁ → ℂ) :
      W.boxProd hs (W.dataHeisenbergRep s₁ (W.realVec y₁) f₁) (W.realIntegrated s₂ v₂ f₂) =
        ∫ y₂, v₂ y₂ • G (y₁, y₂) ∂Fock.measure (InfinitePlace E × n₂) := by
    rw [W.map_realIntegrated_eq_integral_realVec s₂ v₂ f₂
      (W.boxProd hs (W.dataHeisenbergRep s₁ (W.realVec y₁) f₁))]
    simp_rw [G, F, boxProd_dataHeisenbergRep, adelicSplitEquiv_realVec]
  have h_lhs : W.boxProd hs (W.realIntegrated s₁ v₁ f₁) (W.realIntegrated s₂ v₂ f₂) =
      ∫ y₁, v₁ y₁ • ∫ y₂, v₂ y₂ • G (y₁, y₂) ∂Fock.measure (InfinitePlace E × n₂)
        ∂Fock.measure (InfinitePlace E × n₁) := by
    rw [← ContinuousLinearMap.flip_apply (W.boxProd hs),
      W.map_realIntegrated_eq_integral_realVec s₁ v₁ f₁]
    simp_rw [ContinuousLinearMap.flip_apply, h_inner]
  have h_int : Integrable (fun p ↦ (v₁ p.1 * v₂ p.2) • G p)
      ((Fock.measure (InfinitePlace E × n₁)).prod (Fock.measure (InfinitePlace E × n₂))) :=
    have h₁ : Integrable (fun y ↦ v₁ y) (Fock.measure (InfinitePlace E × n₁)) := v₁.integrable
    have h₂ : Integrable (fun y ↦ v₂ y) (Fock.measure (InfinitePlace E × n₂)) := v₂.integrable
    have hG : Continuous G := by fun_prop
    (h₁.mul_prod h₂).smul_bdd ‖F‖ hG.aestronglyMeasurable
      (.of_forall fun p ↦ (HeisenbergDatum.Representation.norm_apply _ _ _).le)
  rw [h_lhs, W.realIntegrated_apply,
    (Fock.coordSum (Fock.blockSign_comp_blockSplitEquiv _ hs)).integral_eq_integral_prod
      (μ₁ := Fock.measure (InfinitePlace E × n₁)) (μ₂ := Fock.measure (InfinitePlace E × n₂)),
    integral_prod _ ?_]
  · simp_rw [Fock.coordSum_equiv, Fock.boxProd_apply, mul_smul, integral_smul, G]
  · simpa [Fock.boxProd_apply, G] using h_int

end Product

/-! ### Changes of coordinates -/

section CoordChange

variable [DecidableEq (InfinitePlace E)]

variable (s s₁) in
/-- A *change of coordinates* from the signs {lean}`s` on {lean}`n` to the signs {lean}`s₁` on
{lean}`n₁`, with twist a ring endomorphism {lean}`σ` of $`\mathbb{C}` (in the uses, the identity or
complex conjugation): a change $`A` of the real coordinates that keeps the Gaussian and carries
{lean}`σ` of the Fock datum of the signs $`(w, i) \mapsto s_1 i` to that of $`(w, i) \mapsto s i`,
and an additive homeomorphism $`B` of the finite coordinates that keeps the finite vacuum and
carries {lean}`σ` of the finite datum to the finite datum,
$`\sigma(\psi_0(\tfrac{1}{2} B(y)^* B(x))) = \psi_0(\tfrac{1}{2} y^* x)`. The finite vacuum is kept
when $`B(\hat{O}^n) = \hat{O}^{n_1}` and $`B(x)^* B(x) = -x^* x`
({name}`TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg`). -/
structure CoordChange (σ : ℂ →+* ℂ) where
  /-- The change $`A` of the real coordinates. -/
  realEquiv : (InfinitePlace E × n → ℂ) ≃ₜ+ (InfinitePlace E × n₁ → ℂ)
  /-- The change $`B` of the finite coordinates. -/
  finEquiv : (n → 𝔸ᶠ[E]) ≃ₜ+ (n₁ → 𝔸ᶠ[E])
  map_heisenbergDatum_realEquiv (x y : InfinitePlace E × n → ℂ) :
    σ (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s₁) (realEquiv x) (realEquiv y)) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y
  gaussian_realEquiv (x : InfinitePlace E × n → ℂ) :
    Fock.gaussian (InfinitePlace E × n₁) (realEquiv x) = Fock.gaussian (InfinitePlace E × n) x
  map_finiteDatum_finEquiv (x y : n → 𝔸ᶠ[E]) :
    σ (W.finiteDatum n₁ (finEquiv x) (finEquiv y)) = W.finiteDatum n x y
  finiteVacuum_finEquiv (z : n → 𝔸ᶠ[E]) : W.finiteVacuum n₁ (finEquiv z) = W.finiteVacuum n z

namespace CoordChange

variable {W} {σ : ℂ →+* ℂ} (D : W.CoordChange s s₁ σ)

/-- The isomorphism $`\varphi : \mathbb{A}^n \simeq \mathbb{A}^{n_1}` of a change of coordinates:
the product $`A \times B` of its real and finite parts, read in the real and finite coordinates. -/
def equiv :
    (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ≃ₜ+ (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]) :=
  W.coordEquiv.symm.trans
    ((ContinuousAddEquiv.mk' (D.realEquiv.toHomeomorph.prodCongr D.finEquiv.toHomeomorph)
      fun x y ↦ Prod.ext (map_add D.realEquiv x.1 y.1) (map_add D.finEquiv x.2 y.2)).trans
        W.coordEquiv)

/-- In the real and finite coordinates, $`\varphi` is $`A \times B`:
$`\varphi(\kappa y, \alpha z) = (\kappa A(y), \alpha B(z))`. -/
theorem equiv_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    D.equiv (W.coordEquiv (y, z)) = W.coordEquiv (D.realEquiv y, D.finEquiv z) := by
  simp [equiv, ContinuousAddEquiv.mk']

/-- $`\varphi` carries the real vector of {lean}`y` to the real vector of $`A(y)`. -/
@[simp]
theorem equiv_realVec (y : InfinitePlace E × n → ℂ) :
    D.equiv (W.realVec y) = W.realVec (D.realEquiv y) := by
  have h := D.equiv_coordEquiv y 0
  simp only [coordEquiv_apply, map_zero] at h
  rwa [realVec_apply, realVec_apply]

/-- $`\varphi` carries the finite vector of {lean}`z` to the finite vector of $`B(z)`. -/
@[simp]
theorem equiv_finVec (z : n → 𝔸ᶠ[E]) : D.equiv (W.finVec z) = W.finVec (D.finEquiv z) := by
  have h := D.equiv_coordEquiv 0 z
  simp only [coordEquiv_apply, map_zero] at h
  rwa [finVec_apply, finVec_apply, ← finCoord_apply, ← finCoord_apply]

/-- A change of coordinates keeps the adelic Heisenberg datum up to {lean}`σ`:
$`\sigma(\beta_{s_1}(\varphi x, \varphi y)) = \beta_s(x, y)`. -/
theorem map_adelicHeisenbergDatum_equiv (x y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    σ (adelicHeisenbergDatum n₁ (W.j / 2) W.half_j_mem_skewAdjoint s₁ (D.equiv x) (D.equiv y)) =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s x y := by
  obtain ⟨⟨x, z⟩, rfl⟩ := W.coordEquiv.surjective x
  obtain ⟨⟨y, z'⟩, rfl⟩ := W.coordEquiv.surjective y
  rw [equiv_coordEquiv, equiv_coordEquiv, adelicHeisenbergDatum_coordEquiv,
    adelicHeisenbergDatum_coordEquiv, ← finiteDatum_apply, ← finiteDatum_apply]
  exact (map_mul σ _ _).trans (congrArg₂ (· * ·) (D.map_heisenbergDatum_realEquiv x y)
    (D.map_finiteDatum_finEquiv z z'))

/-- A change of coordinates keeps the adelic vacuum:
$`\operatorname{vac}(\varphi(x)) = \operatorname{vac}(x)`. -/
@[simp]
theorem adelicVacuum_equiv (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.adelicVacuum n₁ (D.equiv x) = W.adelicVacuum n x := by
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [equiv_coordEquiv, adelicVacuum_coordEquiv, adelicVacuum_coordEquiv, D.gaussian_realEquiv,
    D.finiteVacuum_finEquiv]

variable [RingHomIsometric σ]

/-- The *transport of data* along a change of coordinates: the norm-preserving {lean}`σ`-semilinear
map $`\mathcal{S}(V_1) \to \mathcal{S}(V)`, $`D_{\varphi} f = \sigma \circ f \circ \varphi`. -/
def map : W.spaceOfData s₁ →SL[σ] W.spaceOfData s :=
  ReproducingModel.transport (W.vacuumMeasure n₁) (W.vacuumMeasure n)
    D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv

/-- The transport of data is the transport of reproducing models along $`\varphi`. -/
theorem map_eq :
    D.map = ReproducingModel.transport (W.vacuumMeasure n₁) (W.vacuumMeasure n)
      D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv :=
  (rfl)

/-- The transport of data is $`D_{\varphi} f = \sigma \circ f \circ \varphi`. -/
@[simp]
theorem map_apply (f : W.spaceOfData s₁) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.map f x = σ (f (D.equiv x)) :=
  ReproducingModel.transport_apply _ _ f x

/-- The transport of data preserves the norm. -/
@[simp]
theorem norm_map (f : W.spaceOfData s₁) : ‖D.map f‖ = ‖f‖ :=
  ReproducingModel.norm_transport _ _ f

/-- The transport of data carries the vacuum to the vacuum. -/
@[simp]
theorem map_dataVacuum : D.map (W.dataVacuum s₁) = W.dataVacuum s := by
  rw [dataVacuum_eq, dataVacuum_eq]
  exact ReproducingModel.transport_vacuum _ _

/-- The transport of data intertwines the Heisenberg operators:
$`D_{\varphi}(\varrho(\varphi x) f) = \varrho(x) D_{\varphi} f`. -/
@[simp]
theorem map_dataHeisenbergRep (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s₁) :
    D.map (W.dataHeisenbergRep s₁ (D.equiv x) f) = W.dataHeisenbergRep s x (D.map f) := by
  rw [dataHeisenbergRep_eq, dataHeisenbergRep_eq]
  exact ReproducingModel.transport_heisenbergRep _ _ x f

/-- The transport of data transforms the inner product by {lean}`σ`. -/
@[simp]
theorem innerSL_map (f g : W.spaceOfData s₁) :
    ReproducingModel.innerSL (D.map f) (D.map g) = σ (ReproducingModel.innerSL f g) :=
  ReproducingModel.innerSL_transport _ _ f g

/-- The transport of data is bijective. -/
theorem map_bijective : Function.Bijective D.map :=
  ReproducingModel.transport_bijective _ _

/-- The *transport of Fock vectors* of the real coordinates along the real part $`A` of a change
of coordinates: the norm-preserving {lean}`σ`-semilinear map $`v \mapsto \sigma \circ v \circ A`. -/
def realMap : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁) →SL[σ]
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) :=
  ReproducingModel.transport (Fock.measure (InfinitePlace E × n₁))
    (Fock.measure (InfinitePlace E × n)) D.map_heisenbergDatum_realEquiv D.gaussian_realEquiv

/-- The transport of Fock vectors is the transport of reproducing models along $`A`. -/
theorem realMap_eq :
    D.realMap = ReproducingModel.transport (Fock.measure (InfinitePlace E × n₁))
      (Fock.measure (InfinitePlace E × n)) D.map_heisenbergDatum_realEquiv D.gaussian_realEquiv :=
  (rfl)

/-- The transport of Fock vectors is $`v \mapsto \sigma \circ v \circ A`. -/
@[simp]
theorem realMap_apply (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (y : InfinitePlace E × n → ℂ) : D.realMap v y = σ (v (D.realEquiv y)) :=
  ReproducingModel.transport_apply _ _ v y

/-- The transport of Fock vectors preserves the norm. -/
@[simp]
theorem norm_realMap (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁)) :
    ‖D.realMap v‖ = ‖v‖ :=
  ReproducingModel.norm_transport _ _ v

/-- The transport of Fock vectors transforms the inner product by {lean}`σ`. -/
@[simp]
theorem innerSL_realMap (v w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁)) :
    ReproducingModel.innerSL (D.realMap v) (D.realMap w) = σ (ReproducingModel.innerSL v w) :=
  ReproducingModel.innerSL_transport _ _ v w

/-- The transport of Fock vectors is bijective. -/
theorem realMap_bijective : Function.Bijective D.realMap :=
  ReproducingModel.transport_bijective _ _

/-- The transport of data respects the real insertion:
$`D_{\varphi}(v \otimes f) = (\sigma \circ v \circ A) \otimes D_{\varphi} f`. -/
theorem map_realIntegrated (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (f : W.spaceOfData s₁) :
    D.map (W.realIntegrated s₁ v f) = W.realIntegrated s (D.realMap v) (D.map f) := by
  ext x
  rw [map_apply, ← ReproducingModel.evalCLM_apply (x := D.equiv x),
    W.map_realIntegrated_eq_integral_realVec, ← ReproducingModel.evalCLM_apply (x := x),
    W.map_realIntegrated_eq_integral_realVec, Complex.map_integral_of_isometric,
    ← (ReproducingModel.measurePreserving_of_vacuum
      (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s₁))
      (β' := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n₁))
      (Fock.measure (InfinitePlace E × n)) D.gaussian_realEquiv).integral_comp
      D.realEquiv.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ReproducingModel.evalCLM_apply, smul_eq_mul, map_mul, realMap_apply, ← map_apply,
    ← equiv_realVec, map_dataHeisenbergRep]

end CoordChange

end CoordChange

end WeilData

end TauCeti
