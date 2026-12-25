/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and transport of named data

Let $`S` be a set of finite places disjoint from its conjugate and $`\Psi\cdot` the operator on the
space of data named by a Schwartz–Bruhat function $`\Psi` above $`S`
({name}`TauCeti.WeilData.schrodingerOp`). For a splitting $`e : n_1 \oplus n_2 \simeq n` compatible
with the signs and $`\Theta(x) = \Psi_1(x_1) \Psi_2(x_2)`,
$`(\Psi_1\cdot f_1) \boxtimes (\Psi_2\cdot f_2) = \Theta\cdot(f_1 \boxtimes f_2)`. For a change of
coordinates $`D` whose finite part $`B` satisfies $`B(e_{S'} x) = e_S B(x)` and
$`B(e_{S' \cup \operatorname{conj}(S')} x) = e_{S \cup \operatorname{conj}(S)} B(x)`,
$`D_{\varphi} (\Psi\cdot f) = (\sigma \circ \Psi \circ B)\cdot(D_{\varphi} f)`. With
$`\operatorname{vac} \boxtimes \operatorname{vac} = \operatorname{vac}` and
$`D_{\varphi} \operatorname{vac} = \operatorname{vac}` these give
$`(\Psi_1\cdot\operatorname{vac}) \boxtimes (\Psi_2\cdot\operatorname{vac}) = \Theta\cdot\operatorname{vac}`
and
$`D_{\varphi} (\Psi\cdot\operatorname{vac}) = (\sigma \circ \Psi \circ B)\cdot\operatorname{vac}`.

## Main results

* {forward}`TauCeti.WeilData.boxProd_schrodingerOp`,
  {forward}`TauCeti.WeilData.CoordChange.map_schrodingerOp`: products and transport of named data.
* {forward}`TauCeti.WeilData.boxProd_projOn`, {forward}`TauCeti.WeilData.CoordChange.map_projOn`:
  $`P^S` commutes with $`\boxtimes` and is carried to $`P^{S'}` by $`D_{\varphi}`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Weil/MixedModel/NamedData.lean][NamedData], declarations the source's transport
theorem for the Schrödinger operator under a change of coordinates, the source's theorem on box
products of vacuum projections and the source's theorem on box products of Schrödinger operators.
Here the statements are for arbitrary data, and the character identity and box preservation, fields
of the grh-lean change of coordinates, are derived from the finite datum and the finite vacuum.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[NamedData]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/MixedModel/NamedData.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₁ n₂ : Type*} {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  {S : Set (HeightOneSpectrum (𝓞 E))}

/-! ### Products -/

variable [Fintype n] [Fintype n₁] [Fintype n₂] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  (hs : s ∘ e = Sum.elim s₁ s₂)

/-- The vacuum projections commute with products of data:
$`P^S f_1 \boxtimes P^S f_2 = P^S (f_1 \boxtimes f_2)`. -/
theorem boxProd_projOn (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.projOn s₁ S f₁) (W.projOn s₂ S f₂) = W.projOn s S (W.boxProd hs f₁ f₂) := by
  refine ReproducingModel.ext fun x ↦ ?_
  have h := mem_integralBox_iff_comp_inl_and_comp_inr (e := e) (S ∪ conjPlace ⁻¹' S)
    (W.α⁻¹ • x.2)
  simp only [Pi.smul_comp] at h
  simp only [boxProd_apply, projOn_apply_apply, adelicSplitEquiv_symm_apply]
  split_ifs <;> simp_all

/-- *Products of named data.* Let {lean}`S` be disjoint from its conjugate, {lean}`Ψ₁`, {lean}`Ψ₂`
Schwartz–Bruhat above {lean}`S` and $`\Theta(x) = \Psi_1(x_1) \Psi_2(x_2)`, where $`x_1`, $`x_2` are
the parts of $`x` along $`e : n_1 \oplus n_2 \simeq n`. Then
$`(\Psi_1\cdot f_1) \boxtimes (\Psi_2\cdot f_2) = \Theta\cdot(f_1 \boxtimes f_2)`. -/
theorem boxProd_schrodingerOp (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ₁ : LinearMap.range (W.schrodingerCombination (n := n₁) S))
    (Ψ₂ : LinearMap.range (W.schrodingerCombination (n := n₂) S))
    (Θ : LinearMap.range (W.schrodingerCombination (n := n) S))
    (hΘ : ∀ x, (Θ : (n → 𝔸ᶠ[E]) → ℂ) x =
      (Ψ₁ : (n₁ → 𝔸ᶠ[E]) → ℂ) (x ∘ e ∘ Sum.inl) * (Ψ₂ : (n₂ → 𝔸ᶠ[E]) → ℂ) (x ∘ e ∘ Sum.inr))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.schrodingerOp s₁ hc Ψ₁ f₁) (W.schrodingerOp s₂ hc Ψ₂ f₂) =
      W.schrodingerOp s hc Θ (W.boxProd hs f₁ f₂) := by
  obtain ⟨_, c₁, rfl⟩ := Ψ₁
  obtain ⟨_, c₂, rfl⟩ := Ψ₂
  have hj (y₁ : n₁ → 𝔸ᶠ[E]) (y₂ : n₂ → 𝔸ᶠ[E]) : adelicSplitEquiv E e (W.finVec (projectPlaces
      (S ∪ conjPlace ⁻¹' S) y₁), W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y₂)) =
        W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (Sum.elim y₁ y₂ ∘ e.symm)) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp [finVec_apply, projectPlaces_eq_smul]
  -- `schrodingerOp_schrodingerCombination` computes `Θ·` only for `Θ` presented as the image of
  -- a coefficient vector, so present `Θ` as the combination of the translates by the joined
  -- vectors, with the products of the coefficients.
  have hΘc : Θ = ⟨W.schrodingerCombination S (c₁.sum fun y₁ a₁ ↦ c₂.sum fun y₂ a₂ ↦
      Finsupp.single (Sum.elim y₁ y₂ ∘ e.symm) (a₁ * a₂)), LinearMap.mem_range_self _ _⟩ :=
    Subtype.ext (funext fun x ↦ (hΘ x).trans (W.schrodingerCombination_mul_comp c₁ c₂ x))
  rw [hΘc, schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination,
    schrodingerOp_schrodingerCombination, W.heisenbergCombination_apply c₁,
    W.heisenbergCombination_apply c₂]
  simp only [Finsupp.sum, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    heisenbergCombination_single_apply, boxProd_dataHeisenbergRep, boxProd_projOn,
    hj, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm.trans (by simp only [mul_comm])

/-! ### Transport -/

namespace CoordChange

variable [DecidableEq (InfinitePlace E)] {W} {σ : ℂ →+* ℂ} (D : W.CoordChange s s₁ σ)
  {S' : Set (HeightOneSpectrum (𝓞 E))}

/-- If $`B(e_{T'} x) = e_T B(x)` for all $`x`, then $`B` carries the box $`B_{T'}` onto the box
$`B_T`. -/
theorem finEquiv_mem_integralBox_iff {T T' : Set (HeightOneSpectrum (𝓞 E))}
    (h : ∀ x, D.finEquiv (indicatorOne (K := E) T' • x) = indicatorOne (K := E) T • D.finEquiv x)
    (z : n → 𝔸ᶠ[E]) :
    D.finEquiv z ∈ integralBox T ↔ z ∈ integralBox T' := by
  rw [mem_integralBox_iff, mem_integralBox_iff, projectPlaces_eq_smul, projectPlaces_eq_smul,
    ← mem_piIntegralAdeles, ← mem_piIntegralAdeles, ← h, ← finiteVacuum_ne_zero_iff,
    ← finiteVacuum_ne_zero_iff, D.finiteVacuum_finEquiv]

/-- If $`B` carries the box $`B_{S' \cup \operatorname{conj}(S')}` onto the box
$`B_{S \cup \operatorname{conj}(S)}`, the transport of data intertwines the vacuum projections:
$`D_{\varphi} (P^S f) = P^{S'} (D_{\varphi} f)`. -/
theorem map_projOn [RingHomIsometric σ]
    (h : ∀ z, D.finEquiv z ∈ integralBox (S ∪ conjPlace ⁻¹' S) ↔
      z ∈ integralBox (S' ∪ conjPlace ⁻¹' S')) (f : W.spaceOfData s₁) :
    D.map (W.projOn s₁ S f) = W.projOn s S' (D.map f) := by
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [map_apply, projOn_apply_apply, projOn_apply_apply, map_apply, equiv_coordEquiv]
  split_ifs <;> simp_all [coordEquiv_apply, finCoord_apply]

variable (h₁ : ∀ x, D.finEquiv (indicatorOne (K := E) S' • x) =
    indicatorOne (K := E) S • D.finEquiv x)
  (h₂ : ∀ x, D.finEquiv (star (indicatorOne (K := E) S') • x) =
    star (indicatorOne (K := E) S) • D.finEquiv x)
include h₁ h₂

/-- The Schrödinger translates of the box are transported by $`B`: if $`B(e_{S'} x) = e_S B(x)` and
$`B(\operatorname{conj}(e_{S'}) x) = \operatorname{conj}(e_S) B(x)`, then
$`\sigma((\rho(B w) 1_{B_S})(B x)) = (\rho(w) 1_{B_{S'}})(x)`. -/
theorem map_schrodingerAct_finEquiv (w x : n → 𝔸ᶠ[E]) :
    σ (W.schrodingerAct (indicatorOne (K := E) S) (D.finEquiv w)
        ((integralBox (K := E) (ι := n₁) S : Set (n₁ → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
        (D.finEquiv x)) =
      W.schrodingerAct (indicatorOne (K := E) S') w
        ((integralBox (K := E) (ι := n) S' : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) x := by
  classical
  have hβ := D.map_finiteDatum_finEquiv (2 • x + w) (star (indicatorOne (K := E) S') • w)
  simp only [finiteDatum_apply, map_add, map_nsmul, h₂, star_smul, star_star, smul_dotProduct,
    smul_eq_mul, ← mul_assoc] at hβ
  rw [schrodingerAct_apply, schrodingerAct_apply, map_mul, hβ, ← map_add]
  simp only [Set.indicator_apply, SetLike.mem_coe, D.finEquiv_mem_integralBox_iff h₁]
  split_ifs <;> simp

/-- The transport $`\sigma \circ \Psi \circ B` of a combination $`\Psi` of translates of the box
above {lean}`S` is the combination of the translates by $`B^{-1} y` above {lean}`S'`, with
coefficients $`\sigma a`. -/
theorem map_schrodingerCombination_finEquiv (c : (n₁ → 𝔸ᶠ[E]) →₀ ℂ) (x : n → 𝔸ᶠ[E]) :
    σ (W.schrodingerCombination S c (D.finEquiv x)) = W.schrodingerCombination S'
      (c.sum fun y a ↦ Finsupp.single (D.finEquiv.symm y) (σ a)) x := by
  simp only [map_finsuppSum, schrodingerCombination_single]
  simp only [schrodingerCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [OpenAddSubgroup.coe_toAddSubgroup]
  rw [← D.map_schrodingerAct_finEquiv h₁ h₂, ContinuousAddEquiv.apply_symm_apply]

/-- $`\sigma \circ \Psi \circ B` is Schwartz–Bruhat above {lean}`S'` if {lean}`Ψ` is Schwartz–Bruhat
above {lean}`S`. -/
theorem comp_finEquiv_mem_range_schrodingerCombination
    {Ψ : (n₁ → 𝔸ᶠ[E]) → ℂ} (hΨ : Ψ ∈ LinearMap.range (W.schrodingerCombination S)) :
    (fun x ↦ σ (Ψ (D.finEquiv x))) ∈ LinearMap.range (W.schrodingerCombination (n := n) S') := by
  obtain ⟨c, rfl⟩ := hΨ
  exact ⟨_, funext fun x ↦ (D.map_schrodingerCombination_finEquiv h₁ h₂ c x).symm⟩

omit h₂ in
/-- *Transport of named data.* Let {lean}`S` and {lean}`S'` be disjoint from their conjugates and
let the finite part $`B` of {lean}`D` carry $`e_{S'}` to $`e_S` and
$`e_{S' \cup \operatorname{conj}(S')}` to $`e_{S \cup \operatorname{conj}(S)}`:
$`B(e_{S'} x) = e_S B(x)` and
$`B(e_{S' \cup \operatorname{conj}(S')} x) = e_{S \cup \operatorname{conj}(S)} B(x)`. If {lean}`Ψ`
is Schwartz–Bruhat above {lean}`S` and $`\Psi' = \sigma \circ \Psi \circ B`, then
$`D_{\varphi} (\Psi\cdot f) = \Psi'\cdot(D_{\varphi} f)`. -/
theorem map_schrodingerOp [RingHomIsometric σ]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (hc' : indicatorOne (K := E) S' * star (indicatorOne (K := E) S') = 0)
    (hU : ∀ x, D.finEquiv (indicatorOne (K := E) (S' ∪ conjPlace ⁻¹' S') • x) =
      indicatorOne (K := E) (S ∪ conjPlace ⁻¹' S) • D.finEquiv x)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n₁) S))
    (Ψ' : LinearMap.range (W.schrodingerCombination (n := n) S'))
    (hΨ' : ∀ x, (Ψ' : (n → 𝔸ᶠ[E]) → ℂ) x = σ ((Ψ : (n₁ → 𝔸ᶠ[E]) → ℂ) (D.finEquiv x)))
    (f : W.spaceOfData s₁) :
    D.map (W.schrodingerOp s₁ hc Ψ f) = W.schrodingerOp s hc' Ψ' (D.map f) := by
  obtain ⟨_, c, rfl⟩ := Ψ
  have h₂ (x : n → 𝔸ᶠ[E]) : D.finEquiv (star (indicatorOne (K := E) S') • x) =
      star (indicatorOne (K := E) S) • D.finEquiv x := by
    simpa only [indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero, hc, hc', add_smul,
      map_add, h₁, add_right_inj] using hU x
  have hU' (y : n₁ → 𝔸ᶠ[E]) : D.finEquiv.symm (projectPlaces (S ∪ conjPlace ⁻¹' S) y) =
      projectPlaces (S' ∪ conjPlace ⁻¹' S') (D.finEquiv.symm y) := by
    rw [ContinuousAddEquiv.symm_apply_eq, projectPlaces_eq_smul, projectPlaces_eq_smul, hU,
      ContinuousAddEquiv.apply_symm_apply]
  have hϱ (y : n₁ → 𝔸ᶠ[E]) (g : W.spaceOfData s₁) :
      D.map (W.dataHeisenbergRep s₁ (W.finVec y) g) =
        W.dataHeisenbergRep s (W.finVec (D.finEquiv.symm y)) (D.map g) := by
    rw [← map_dataHeisenbergRep, equiv_finVec, ContinuousAddEquiv.apply_symm_apply]
  have hP := D.map_projOn (D.finEquiv_mem_integralBox_iff hU) f
  -- `schrodingerOp_schrodingerCombination` computes `Ψ'·` only for `Ψ'` presented as the image of
  -- a coefficient vector, so present `Ψ'` as the combination of the translates by `B⁻¹ y` with
  -- coefficients `σ a`.
  have hΨ'c : Ψ' = ⟨W.schrodingerCombination S'
      (c.sum fun y a ↦ Finsupp.single (D.finEquiv.symm y) (σ a)), LinearMap.mem_range_self _ _⟩ :=
    Subtype.ext (funext fun x ↦ (hΨ' x).trans (D.map_schrodingerCombination_finEquiv h₁ h₂ c x))
  rw [hΨ'c, schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination,
    W.heisenbergCombination_apply c]
  simp only [Finsupp.sum, map_sum, map_smulₛₗ, _root_.sum_apply, heisenbergCombination_single_apply,
    hϱ, hP, hU']

end CoordChange

end TauCeti.WeilData
