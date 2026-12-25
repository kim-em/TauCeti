/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction

import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrincipalFinite
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting characters of a CM field

Let $`E` be a CM field with complex conjugation $`x \mapsto \operatorname{conj}(x)` and a CM type
$`\Phi`, which identifies the completion $`E_w` at each infinite place $`w` with $`\mathbb{C}`
through the embedding $`\Phi_w` of $`\Phi` above $`w` ({name}`TauCeti.CMType.completionEmbedding`).
A *splitting character* of $`E` for $`\Phi` is a unitary character $`\upsilon` of the idele class
group $`\mathbb{A}^\times / E^\times` such that

* conjugation inverts it: $`\upsilon(\operatorname{conj}(x)) = \upsilon(x)^{-1}`;
* $`\upsilon(x) = \prod_w \Phi_w(x_w) / |x_w|` whenever the finite part of the idele $`x` is a unit
  of {forward_lean}`Ô`.

Splitting characters split the metaplectic cover over unitary groups: with them the Weil
representation of a unitary group over $`E` is a genuine representation. Conjugation acts on the
idele classes as the nontrivial element $`\operatorname{complexConj}(E)` of
$`\operatorname{Gal}(E / E^+)` ({name}`TauCeti.GlobalNumberFields.ideleClassMulDistribMulAction`).

The two clauses of the second condition are separated here: $`\upsilon` is trivial on the ideles
with infinite part $`1` and finite part in $`\hat{O}^\times`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ofFiniteIdele`), and its
component at an infinite place $`w` is $`z \mapsto \Phi_w(z) / |z|`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.infiniteComponent_apply`). As
$`\upsilon` is trivial on $`E^\times`, the product $`\prod_w \Phi_w(u) / |\Phi_w(u)|` is $`1` for
every unit $`u` of $`\mathcal{O}_E`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.prod_embedding_div_norm_eq_one`);
for $`E = \mathbb{Q}(i)` the unit $`i` violates this, so $`\mathbb{Q}(i)` has no splitting
character.

The formula $`x \mapsto \prod_w \Phi_w(x_w) / |x_w|` of the second condition is a continuous
circle-valued character of the ideles, the phase {forward}`TauCeti.CMType.idelePhase`
{forward_lean}`Φ`, and conjugation inverts it
({forward}`TauCeti.CMType.idelePhase_complexConj_smul`). The second condition says that $`\upsilon`
agrees with the phase on the ideles whose finite part is a unit of {forward_lean}`Ô`, and
{forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting)}`IsSplitting` states it in
this form.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting` {forward_lean}`υ`
  {forward_lean}`Φ`: $`\upsilon` is a splitting character of $`E` for the CM type $`\Phi`.
* {forward}`TauCeti.CMType.idelePhase` {forward_lean}`Φ`: the continuous character
  $`x \mapsto \prod_w \Phi_w(x_w) / |x_w|` of the ideles of $`E`, with values in the circle.

## Main results

* {forward}`TauCeti.CMType.idelePhase_complexConj_smul`: conjugation inverts the phase.
* {forward}`TauCeti.CMType.coe_idelePhase_unitEmbedding`: the phase of a principal idele $`y` is
  $`\prod_w \Phi_w(y) / |\Phi_w(y)|`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_mul_conj`:
  $`\upsilon(x \operatorname{conj}(x)) = 1`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_ofFiniteIdele`: $`\upsilon`
  is trivial on the finite ideles in $`\hat{O}^\times`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finitePart_star`: on finite
  ideles, $`\upsilon(\operatorname{conj}(x)) = \operatorname{conj}(\upsilon(x))`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.integralUnits_le_ker_finitePart_mul_normPow)}`IsSplitting.integralUnits_le_ker_finitePart_mul_normPow`,
  {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.norm_finitePart_mul_normPow_neg_half_sq)}`IsSplitting.norm_finitePart_mul_normPow_neg_half_sq`
  and
  {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finitePart_mul_normPow_star)}`IsSplitting.finitePart_mul_normPow_star`:
  on finite ideles, $`\upsilon |\cdot|^s` is trivial on $`\hat{O}^\times`,
  $`|(\upsilon |\cdot|^{-1/2})(x)|^2 = [x]` for the generalised index $`[x] = |x|^{-1}`, and
  $`(\upsilon |\cdot|^s)(\operatorname{conj}(x)) = \operatorname{conj}((\upsilon |\cdot|^{\operatorname{conj}(s)})(x))`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finiteComponent_apply_eq_one`:
  $`\upsilon` is unramified, its component at a finite place $`v` being trivial on
  $`\mathcal{O}_v^\times`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.infiniteComponent_apply`: the
  component of $`\upsilon` at an infinite place $`w` is $`z \mapsto \Phi_w(z) / |z|`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.infiniteComponent_mul_normPow_neg_half)}`IsSplitting.infiniteComponent_mul_normPow_neg_half`:
  the component of $`\upsilon |\cdot|^{-1/2}` at $`w` is
  $`z \mapsto 1 / \operatorname{conj}(\Phi_w(z))`.
* {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.mul_normPow_neg_half_apply_ofFiniteIdele_unitEmbedding)}`IsSplitting.mul_normPow_neg_half_apply_ofFiniteIdele_unitEmbedding`:
  on the finite part of a diagonal idele, $`\upsilon |\cdot|^{-1/2}` evaluates to the product of the
  conjugate CM embeddings of the generator.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.prod_embedding_div_norm_eq_one`:
  the product of the phases $`\Phi_w(u) / |\Phi_w(u)|` of a global unit $`u` is $`1`.

## References

* S. S. Kudla, _Splitting metaplectic covers of dual reductive pairs_, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, _Theta dichotomy for unitary groups_, J. Amer. Math. Soc.
  9 (1996), §1.

## Attribution

The definition follows the source's definition of splitting characters, New.SplittingChar, in
[src/Lib/Weil/Construction/WeilData.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/Weil/Construction/WeilData.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The
normalization and exponent convention follow the source's definition New.WeilData.chiFinAlgebraic in
[grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean)
of the same repository ([commit 72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)). The
phase {forward}`TauCeti.CMType.idelePhase` is the character $`S` built in the source's existence
proof for splitting characters in
[src/Lib/ClassField/Global/CMSplittingCharacters.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/ClassField/Global/CMSplittingCharacters.lean)
of https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0). The conjugation law
{forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finitePart_mul_normPow_star)}`IsSplitting.finitePart_mul_normPow_star`
generalises the source's conjugation lemma for the finite multiplier in
[src/Lib/Weil/Construction/FiniteMultiplier.lean][FiniteMultiplier] of the same repository and
commit.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[FiniteMultiplier]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField AdeleGaloisAction

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] (Φ : CMType E)

/-- At an infinite place {lean}`w`, the CM coordinate of the conjugate of an idele is the complex
conjugate of its CM coordinate. -/
theorem completionEmbedding_ideleInfiniteCoord_complexConj_smul [IsCMField E]
    (w : InfinitePlace E) (x : IdeleGroup (𝓞 E) E) :
    Φ.completionEmbedding w (w.ideleInfiniteCoord (complexConj E • x)) =
      (starRingEnd ℂ) (Φ.completionEmbedding w (w.ideleInfiniteCoord x)) := by
  have h := w.extensionEmbedding_ideleInfiniteCoord_complexConj_smul x
  rw [completionEmbedding_def]
  split_ifs
  · exact h
  · rw [RingHom.comp_apply, RingHom.comp_apply, h, Complex.conj_conj]

/-- The *phase* $`x \mapsto \prod_w \Phi_w(x_w) / |x_w|` of an idele $`x` of the CM field {lean}`E`,
read in the CM coordinates $`\Phi_w : E_w \to \mathbb{C}`, as a continuous character of the ideles
with values in the circle. -/
noncomputable def idelePhase : IdeleGroup (𝓞 E) E →ₜ* Circle where
  -- stated as an element of `Circle`, not of `Submonoid.unitSphere ℂ`, so that `Circle.coe_mul`
  -- applies to products of phases
  toFun x := show Circle from
    ⟨∏ w : InfinitePlace E, Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
      ‖(w.ideleInfiniteCoord x : w.Completion)‖, by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm, norm_prod, norm_div, Φ.norm_completionEmbedding,
        Complex.norm_real, norm_norm]
      exact Finset.prod_eq_one fun w _ ↦
        div_self (norm_ne_zero_iff.mpr (w.ideleInfiniteCoord x).ne_zero)⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    rw [Circle.coe_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetProd _ fun w _ ↦ ?_) _
    have hc : Continuous fun x : IdeleGroup (𝓞 E) E ↦ (w.ideleInfiniteCoord x : w.Completion) :=
      Units.continuous_val.comp w.continuous_ideleInfiniteCoord
    exact ((Φ.continuous_completionEmbedding w).comp hc).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (w.ideleInfiniteCoord x).ne_zero)

@[simp]
theorem coe_idelePhase_apply (x : IdeleGroup (𝓞 E) E) :
    (Φ.idelePhase x : ℂ) = ∏ w : InfinitePlace E,
      Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖ := (rfl)

/-- The phase of a principal idele is the product of the phases of the CM embeddings. -/
theorem coe_idelePhase_unitEmbedding (y : Eˣ) :
    (Φ.idelePhase (IdeleGroup.unitEmbedding (𝓞 E) E y) : ℂ) =
      ∏ w : InfinitePlace E, Φ.embedding w y / ‖Φ.embedding w y‖ := by
  rw [coe_idelePhase_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [w.ideleInfiniteCoord_unitEmbedding, ← Φ.norm_completionEmbedding]
  simp [Φ.completionEmbedding_algebraMap]

/-- Conjugation inverts the phase: $`\Phi_w(\operatorname{conj}(x_w)) / |x_w|` is the complex
conjugate of $`\Phi_w(x_w) / |x_w|`. -/
@[simp]
theorem idelePhase_complexConj_smul [IsCMField E] (x : IdeleGroup (𝓞 E) E) :
    Φ.idelePhase (complexConj E • x) = (Φ.idelePhase x)⁻¹ := by
  ext
  rw [Circle.coe_inv_eq_conj, coe_idelePhase_apply, coe_idelePhase_apply, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Φ.norm_completionEmbedding, ← Φ.norm_completionEmbedding,
    completionEmbedding_ideleInfiniteCoord_complexConj_smul, map_div₀, Complex.conj_ofReal,
    Complex.norm_conj]

end TauCeti.CMType

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A *splitting character* of the CM field {lean}`E` for the CM type {lean}`Φ`: a Hecke character
{lean}`υ` of {lean}`E` with values of absolute value one, inverted by complex conjugation, and equal
to $`\prod_w \Phi_w(x_w) / |x_w|` at every idele $`x` whose finite part is a unit of
{forward_lean}`Ô`, where $`\Phi_w` is the embedding of $`E_w` in $`\mathbb{C}` extending the
embedding of {lean}`Φ` above the infinite place $`w`. -/
structure IsSplitting (υ : HeckeCharacter E) (Φ : CMType E) : Prop where
  /-- {lean}`υ` is unitary. -/
  norm_apply (c : IdeleClassGroup (𝓞 E) E) : ‖(υ c : ℂ)‖ = 1
  /-- Complex conjugation inverts {lean}`υ`: $`\upsilon(\operatorname{conj}(c)) = \upsilon(c)^{-1}`.
-/
  apply_conj (c : IdeleClassGroup (𝓞 E) E) : υ (complexConj E • c) = (υ c)⁻¹
  /-- At an idele {lean}`x` whose finite part is a unit of {forward_lean}`Ô`, $`\upsilon(x)` is the
  phase $`\prod_w \Phi_w(x_w) / |x_w|` of {lean}`x`. -/
  apply_of_mem_integralUnits (x : IdeleGroup (𝓞 E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ FiniteAdeleRing.integralUnits (𝓞 E) E) :
    (υ x : ℂ) = Φ.idelePhase x

namespace IsSplitting

variable {Φ : CMType E} {υ : HeckeCharacter E}

/-- A splitting character is trivial on the norms $`c \operatorname{conj}(c)` of idele classes. -/
theorem apply_mul_conj (hυ : υ.IsSplitting Φ) (c : IdeleClassGroup (𝓞 E) E) :
    υ (c * complexConj E • c) = 1 := by
  rw [map_mul, hυ.apply_conj, mul_inv_cancel]

/-- A splitting character is trivial on the ideles with infinite part $`1` and finite part a unit of
{forward_lean}`Ô`. -/
theorem apply_ofFiniteIdele (hυ : υ.IsSplitting Φ) {u : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hu : u ∈ FiniteAdeleRing.integralUnits (𝓞 E) E) :
    υ (IdeleGroup.ofFiniteIdele (𝓞 E) E u) = 1 := by
  refine Units.ext ?_
  rw [hυ.apply_of_mem_integralUnits _ (by rwa [IdeleGroup.toFiniteIdele_ofFiniteIdele])]
  simp

open scoped ComplexConjugate in
/-- *A splitting character on conjugate finite ideles.* At the idele with finite part
$`\operatorname{conj}(x)` and infinite part $`1`,
$`\upsilon(\operatorname{conj}(x)) = \operatorname{conj}(\upsilon(x))`, as {lean}`υ` is unitary and
inverted by conjugation. -/
theorem finitePart_star (hυ : υ.IsSplitting Φ) (x : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (υ.finitePart (star x) : ℂ) = conj (υ.finitePart x : ℂ) := by
  simp only [finitePart_apply]
  rw [ofFiniteIdele_star, ← ideleClass_smul_mk, hυ.apply_conj, Units.val_inv_eq_inv_val,
    Complex.inv_eq_conj (hυ.norm_apply _)]

section NormPow

open NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate

/-- For a splitting character {lean}`υ` and every {lean}`s`, $`\upsilon |\cdot|^s` is trivial at the
ideles with finite part a unit of {forward_lean}`Ô` and infinite part $`1`. -/
theorem integralUnits_le_ker_finitePart_mul_normPow (hυ : υ.IsSplitting Φ) (s : ℂ) :
    FiniteAdeleRing.integralUnits (𝓞 E) E ≤ (υ * normPow E s).finitePart.toMonoidHom.ker := by
  intro u hu
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    finitePart_mul_normPow_of_mem_integralUnits _ _ hu]
  ext
  simp [finitePart_apply, hυ.apply_ofFiniteIdele hu]

/-- $`|(\upsilon |\cdot|^{-1/2})(x)|^2 = [x]` on finite ideles, for a splitting character {lean}`υ`.
-/
theorem norm_finitePart_mul_normPow_neg_half_sq (hυ : υ.IsSplitting Φ) (x : 𝔸ᶠ[E]ˣ) :
    ‖((υ * normPow E (-(2⁻¹ : ℂ))).finitePart x : ℂ)‖ ^ 2 = genIndex E (x : 𝔸ᶠ[E]) := by
  rw [norm_finitePart_apply, shift_mul, (shift_eq_zero_iff υ).2 hυ.norm_apply, shift_normPow,
    ← Real.rpow_mul_natCast (by exact_mod_cast genIndex_nonneg _)]
  norm_num

/-- $`(\upsilon |\cdot|^s)(\operatorname{conj}(x))` equals
$`\operatorname{conj}((\upsilon |\cdot|^{\operatorname{conj}(s)})(x))`
on finite ideles, for a splitting character {lean}`υ`. -/
theorem finitePart_mul_normPow_star (hυ : υ.IsSplitting Φ) (s : ℂ) (x : 𝔸ᶠ[E]ˣ) :
    ((υ * normPow E s).finitePart (star x) : ℂ) =
      conj ((υ * normPow E (conj s)).finitePart x : ℂ) := by
  have h_arg : ((genIndex E (x : 𝔸ᶠ[E]) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by exact_mod_cast genIndex_nonneg _)]
    exact Real.pi_pos.ne
  simp only [map_mul, mul_apply, Units.val_mul, finitePart_normPow_apply,
    Units.coe_star, IsCMField.genIndex_star, hυ.finitePart_star]
  rw [← map_neg, Complex.cpow_conj _ _ h_arg, Complex.conj_ofReal, Complex.conj_conj]

end NormPow

/-- *A splitting character is unramified*: its component at a finite place {lean}`v` is trivial on
the units of $`\mathcal{O}_v`, the $`u \in E_v^\times` with $`|u|_v = 1`. -/
theorem finiteComponent_apply_eq_one (hυ : υ.IsSplitting Φ) (v : HeightOneSpectrum (𝓞 E))
    {u : (v.adicCompletion E)ˣ} (hu : Valued.v (u : v.adicCompletion E) = 1) :
    υ.finiteComponent v u = 1 := by
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  refine Units.ext ?_
  rw [hυ.apply_of_mem_integralUnits _ (by
    rw [IdeleGroup.toFiniteIdele_ofAdicCompletion]
    exact FiniteAdeleRing.unitsOfAdicCompletion_mem_integralUnits_iff.2 hu)]
  simp

/-- A splitting character has conductor exponent zero at every finite place. -/
theorem conductorExponent_eq_zero (hυ : υ.IsSplitting Φ) (v : HeightOneSpectrum (𝓞 E)) :
    υ.conductorExponent v = 0 :=
  (conductorExponent_eq_zero_iff υ v).mpr fun _ hu ↦
    hυ.finiteComponent_apply_eq_one v ((v.mem_unitFiltration_zero_adicCompletion_iff).mp hu)

/-- *The component of a splitting character at an infinite place* {lean}`w` is
$`z \mapsto \Phi_w(z) / |z|`. -/
theorem infiniteComponent_apply (hυ : υ.IsSplitting Φ) (w : InfinitePlace E)
    (z : w.Completionˣ) :
    (υ.infiniteComponent w z : ℂ) = Φ.completionEmbedding w z / ‖(z : w.Completion)‖ := by
  rw [HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
    hυ.apply_of_mem_integralUnits _
      (by rw [IdeleGroup.toFiniteIdele_ofCompletion]; exact one_mem _),
    CMType.coe_idelePhase_apply]
  -- the idele concentrated at `w` has components `1` away from `w`
  rw [Finset.prod_eq_single w (fun w' _ hw' ↦ by simp [hw']) (by simp)]
  simp

open NumberField.InfinitePlace in
open scoped ComplexConjugate in
/-- Dividing a splitting character by the square root of the idele norm gives the inverse
conjugate of the CM-type coordinate at each infinite place. -/
theorem infiniteComponent_mul_normPow_neg_half (hυ : υ.IsSplitting Φ)
    (w : InfinitePlace E) (u : w.Completionˣ) :
    ((υ * normPow E (-(2⁻¹ : ℂ))).infiniteComponent w u : ℂ) =
      (conj (Φ.completionEmbedding w u))⁻¹ := by
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  rw [infiniteComponent_mul, mul_apply, Units.val_mul,
    hυ.infiniteComponent_apply, coe_infiniteComponent_normPow_apply,
    completionNormalizedAbsValue_of_isComplex _ hw, Complex.ofReal_pow,
    ofReal_pow_cpow (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat, mul_neg, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_neg_one]
  rw [← Φ.norm_completionEmbedding w (u : w.Completion), ← div_eq_mul_inv, div_div, ← sq,
    ← Complex.mul_conj']
  exact div_mul_cancel_left₀ ((map_ne_zero _).mpr u.ne_zero) _

/-- The normalized splitting character on a principal finite idele is the product of the CM
embeddings evaluated at the conjugate of its generator. -/
theorem mul_normPow_neg_half_apply_ofFiniteIdele_unitEmbedding
    (hυ : υ.IsSplitting Φ) (x : Eˣ) :
    ((υ * normPow E (-(2⁻¹ : ℂ)))
      (IdeleGroup.ofFiniteIdele (𝓞 E) E (FiniteAdeleRing.unitEmbedding (𝓞 E) E x)) : ℂ) =
      ∏ w : InfinitePlace E, Φ.embedding w (complexConj E (x : E)) := by
  rw [apply_ofFiniteIdele_unitEmbedding, Units.val_inv_eq_inv_val, Units.coe_prod]
  simp only [← Finset.prod_inv_distrib, hυ.infiniteComponent_mul_normPow_neg_half, inv_inv,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    CMType.completionEmbedding_algebraMap, complexEmbedding_complexConj]

/-- *The phases of a global unit multiply to one.* For a unit {lean}`u` of $`\mathcal{O}_E`, the
principal idele of {lean}`u` has finite part in $`\hat{O}^\times` and trivial class, so
$`\prod_w \Phi_w(u) / |\Phi_w(u)| = 1`. -/
theorem prod_embedding_div_norm_eq_one (hυ : υ.IsSplitting Φ) (u : (𝓞 E)ˣ) :
    ∏ w : InfinitePlace E, Φ.embedding w (u : E) / ‖Φ.embedding w (u : E)‖ = 1 := by
  set x := IdeleGroup.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) u)
  have hx : IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ FiniteAdeleRing.integralUnits (𝓞 E) E := by
    simp [x]
  -- the principal idele `x` lies in the principal subgroup, so its idele class is trivial
  have hprincipal : (x : IdeleClassGroup (𝓞 E) E) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
  have h := hυ.apply_of_mem_integralUnits x hx
  rw [hprincipal, Φ.coe_idelePhase_unitEmbedding] at h
  simpa using h.symm

end IsSplitting

end TauCeti.GlobalNumberFields.HeckeCharacter
