/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.CharacterExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of splitting characters

Let $`E` be a CM field with complex conjugation $`x \mapsto \operatorname{conj}(x)` and a CM type
$`\Phi`, which identifies the completion $`E_w` at each infinite place $`w` with $`\mathbb{C}`
through the embedding $`\Phi_w`. This file constructs a splitting character of $`E` for $`\Phi`
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting`) when $`E` contains a primitive
fourth and a primitive seventh root of unity (for instance a primitive $`5040`-th root of unity) and
every root of unity of $`E` is $`\delta / \operatorname{conj}(\delta)` for a unit $`\delta` of
$`\mathcal{O}_E` with $`\prod_w \Phi_w(\delta) = 1`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting`).

The character is prescribed as the phase $`x \mapsto \prod_w \Phi_w(x_w) / |x_w|`
({name}`TauCeti.CMType.idelePhase`) on the open subgroup $`U` of ideles whose finite part is a unit
of {forward_lean}`Ô`, and as $`1` on the subgroup $`R` of products
$`y \cdot c \cdot \operatorname{conj}(c)` with $`y \in E^x` and $`c` an idele. The two prescriptions
agree on $`U \sqcap R`
({forward}`TauCeti.CMType.idelePhase_unitEmbedding_mul_mul_complexConj_smul_eq_one`): for
$`x = y \cdot c \cdot \operatorname{conj}(c)` in $`U`, the quotient $`\operatorname{conj}(y) / y` is
an integral element of absolute value one at every embedding, so a root of unity
({forward}`TauCeti.GlobalNumberFields.isOfFinOrder_complexConj_div_of_toFiniteIdele_mem_integralUnits`),
equal to $`\delta / \operatorname{conj}(\delta)`; then $`a = y \cdot \delta` is fixed by
conjugation, and the finite part of $`a \cdot c \cdot \operatorname{conj}(c)` is a unit of
{forward_lean}`Ô` fixed by conjugation, hence a norm $`\operatorname{conj}(t) \cdot t` under the
root of unity hypothesis ({name}`NumberField.IsCMField.exists_star_mul_self_eq_of_isPrimitiveRoot`).
So $`a \cdot z \cdot \operatorname{conj}(z) = 1` for the finite idele $`z = c_f / t`
({forward}`TauCeti.NumberField.IsCMField.exists_algebraMap_mul_mul_star_eq_one_of_mem_integralUnits`),
which forces $`\prod_w \Phi_w(a) > 0`
({name}`TauCeti.NumberField.IsCMField.prod_embedding_pos_of_algebraMap_mul_mul_star_eq_one`), and
the phase of $`x` is that of $`\prod_w \Phi_w(a)`. As the circle is divisible, the character on $`U`
extends to a continuous character of the ideles trivial on $`R`
({name}`MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen`), which descends to the idele
class group as $`R` contains the principal ideles. Conjugation inverts it because
$`x \cdot \operatorname{conj}(x) \in R`.

## Main results

* {forward}`TauCeti.CMType.idelePhase_unitEmbedding_mul_mul_complexConj_smul_eq_one`: the phase is
  $`1` at every $`y \cdot c \cdot \operatorname{conj}(c)` whose finite part is a unit of
  {forward_lean}`Ô`.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting`: existence of a splitting
  character under the root of unity hypotheses.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting_of_isPrimitiveRoot_5040`:
  the same for a CM field containing a primitive $`5040`-th root of unity.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proceedings of the international symposium on algebraic number theory, Tokyo &
  Nikko, 1955 (1956), 1–7.
* A. Raghuram, _Notes on the arithmetic of Hecke L-functions_, arXiv:2207.03399, §4.

## Attribution

The statement and the construction follow the source's main existence theorem and
the source's auxiliary lemma on products over idele units in
[src/Lib/ClassField/Global/CMSplittingCharacters.lean][CMSplittingCharacters] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The positivity input there goes through the Artin map; here it
is the sign constraint proved with the idele Hilbert character.

[CMSplittingCharacters]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/Global/CMSplittingCharacters.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing
open scoped AdeleGaloisAction ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace GlobalNumberFields

/-- Let $`y \in E^x` and let {lean}`c` be an idele such that the finite part of
$`y \cdot c \cdot \operatorname{conj}(c)` is a unit of {forward_lean}`Ô`. Then
$`\operatorname{conj}(y) / y` is a root of unity: it is integral, as the finite part of
$`\operatorname{conj}(y) / y` is that of $`\operatorname{conj}(x) / x` for
$`x = y \cdot c \cdot \operatorname{conj}(c)`, and of absolute value one at every embedding. -/
theorem isOfFinOrder_complexConj_div_of_toFiniteIdele_mem_integralUnits {y : Eˣ}
    {c : IdeleGroup (𝓞 E) E}
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E y *
      (c * complexConj E • c)) ∈ integralUnits (𝓞 E) E) :
    IsOfFinOrder (complexConj E (y : E) / y) := by
  set cf : (FiniteAdeleRing (𝓞 E) E)ˣ := IdeleGroup.toFiniteIdele (𝓞 E) E c
  set u := IdeleGroup.toFiniteIdele (𝓞 E) E
    (IdeleGroup.unitEmbedding (𝓞 E) E y * (c * complexConj E • c))
  have hu : u = FiniteAdeleRing.unitEmbedding (𝓞 E) E y * (cf * star cf) := by
    simp [u, cf]
  set ζ : Eˣ := complexConj E • y / y
  have hζv : (ζ : E) = complexConj E y / y := by simp [ζ, AlgEquiv.smul_units_def]
  have hζ : FiniteAdeleRing.unitEmbedding (𝓞 E) E ζ = star u / u := by
    have hy : star (FiniteAdeleRing.unitEmbedding (𝓞 E) E y) =
        FiniteAdeleRing.unitEmbedding (𝓞 E) E (complexConj E • y) := by
      ext1
      simp [AlgEquiv.smul_units_def]
    rw [hu, star_mul, star_mul, star_star, mul_comm (cf * star cf), hy, mul_div_mul_right_eq_div,
      map_div]
  obtain ⟨v, hv⟩ : ζ ∈ (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E)).range := by
    rw [← comap_unitEmbedding_integralUnits, Subgroup.mem_comap, hζ]
    exact div_mem (star_mem_integralUnits_iff.mpr hx) hx
  rw [← hζv]
  refine isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mpr ⟨?_, ?_⟩
  · rw [← hv]
    exact (v : 𝓞 E).isIntegral_coe
  · have hconj : complexConj E (ζ : E) = (ζ : E)⁻¹ := by
      simp [ζ, AlgEquiv.smul_units_def]
    rw [hconj, mul_inv_cancel₀ ζ.ne_zero]

end GlobalNumberFields

namespace NumberField.IsCMField

open GlobalNumberFields

/-- Suppose that the CM field {lean}`E` contains a primitive fourth and a primitive seventh root of
unity. Let $`a \in E^x` be fixed by conjugation and let {lean}`c` be a finite idele such that
$`a \cdot c \cdot \operatorname{conj}(c)` is a unit of {forward_lean}`Ô`. Then
$`a \cdot z \cdot \operatorname{conj}(z) = 1` for a finite idele $`z`: the unit
$`a \cdot c \cdot \operatorname{conj}(c)` is fixed by conjugation, so it is a norm
$`\operatorname{conj}(t) \cdot t` of a unit $`t` of {forward_lean}`Ô`, and $`z = c / t`. -/
theorem exists_algebraMap_mul_mul_star_eq_one_of_mem_integralUnits {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {a : Eˣ}
    (ha : complexConj E (a : E) = a) {c : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hc : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c) ∈ integralUnits (𝓞 E) E) :
    ∃ z : (FiniteAdeleRing (𝓞 E) E)ˣ,
      algebraMap E (FiniteAdeleRing (𝓞 E) E) a * z * star (z : FiniteAdeleRing (𝓞 E) E) = 1 := by
  have hu : ((FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c) :
      (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) a * (c * star (c : FiniteAdeleRing (𝓞 E) E)) := by
    simp only [Units.val_mul, Units.coe_star, FiniteAdeleRing.unitEmbedding_apply]
  have hustar : star (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c)) =
      FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c) := by
    ext1
    rw [Units.coe_star, hu, star_mul, star_mul, star_star, ← algebraMap_complexConj, ha]
    ring
  obtain ⟨w, hw⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge hc
  have hwv : ((w : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) =
      ↑(FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c)) :=
    congrArg Units.val hw
  obtain ⟨t, ht⟩ := exists_star_mul_self_eq_of_isPrimitiveRoot h₄ h₇ w (Units.ext (Subtype.ext
    (by rw [Units.coe_star, coe_star_integralAdeles, hwv, ← Units.coe_star, hustar])))
  set tf : (FiniteAdeleRing (𝓞 E) E)ˣ :=
    Units.map ((integralAdeles (𝓞 E) E).val.toRingHom : integralAdeles (𝓞 E) E →* _) t
  have htf : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c * star c) = star tf * tf := by
    ext1
    rw [← hwv, ← ht]
    simp [tf]
  refine ⟨c / tf, ?_⟩
  have h : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (c / tf) * star (c / tf) = 1 := by
    rw [← mul_inv_eq_one.mpr htf]
    simp only [div_eq_mul_inv, star_mul, star_inv, mul_inv]
    ac_rfl
  have h' := congrArg Units.val h
  rwa [Units.val_mul, Units.val_mul, Units.coe_star, FiniteAdeleRing.unitEmbedding_apply] at h'

end NumberField.IsCMField

namespace CMType

open GlobalNumberFields

variable {Φ : CMType E} in
/-- *The phase on $`U \sqcap R`.* Suppose that the CM field {lean}`E` contains a primitive fourth
and a primitive seventh root of unity, and that every root of unity of {lean}`E` is
$`\delta / \operatorname{conj}(\delta)` for a unit $`\delta` of $`\mathcal{O}_E` with
$`\prod_w \Phi_w(\delta) = 1`. If $`y \in E^x` and {lean}`c` is an idele such that the finite part
of $`y \cdot c \cdot \operatorname{conj}(c)` is a unit of {forward_lean}`Ô`, then the phase of
$`y \cdot c \cdot \operatorname{conj}(c)` is $`1`. -/
theorem idelePhase_unitEmbedding_mul_mul_complexConj_smul_eq_one {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ)
    {y : Eˣ} {c : IdeleGroup (𝓞 E) E}
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E y *
      (c * complexConj E • c)) ∈ integralUnits (𝓞 E) E) :
    Φ.idelePhase (IdeleGroup.unitEmbedding (𝓞 E) E y * (c * complexConj E • c)) = 1 := by
  -- `conj y / y` is a root of unity `δ / conj δ`, so `a = y δ` is fixed by conjugation
  obtain ⟨δ, hδ, hζδ⟩ :=
    hE _ (isOfFinOrder_complexConj_div_of_toFiniteIdele_mem_integralUnits hx)
  set a : Eˣ := y * Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) δ
  have ha : complexConj E (a : E) = a := by
    have hδ0 : complexConj E (algebraMap (𝓞 E) E δ) ≠ 0 := by simp
    rw [div_eq_div_iff y.ne_zero hδ0] at hζδ
    simp only [a, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul]
    linear_combination hζδ
  -- the finite part of `a · c · conj c` is a unit of `Ô`, so `a · z · conj z = 1` for a finite
  -- idele `z`, and `∏_w Φ_w(a)` is positive
  have hc : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (IdeleGroup.toFiniteIdele (𝓞 E) E c *
      star (IdeleGroup.toFiniteIdele (𝓞 E) E c)) ∈ integralUnits (𝓞 E) E := by
    convert mul_mem hx (unitEmbedding_map_algebraMap_mem_integralUnits δ) using 1
    simp only [a, map_mul, toFiniteIdele_complexConj_smul, IdeleGroup.toFiniteIdele_unitEmbedding]
    ac_rfl
  obtain ⟨z, hz⟩ :=
    NumberField.IsCMField.exists_algebraMap_mul_mul_star_eq_one_of_mem_integralUnits h₄ h₇ ha hc
  have hpos := NumberField.IsCMField.prod_embedding_pos_of_algebraMap_mul_mul_star_eq_one Φ hz
  -- the phase of `y · c · conj c` is that of `y`, whose CM embeddings have the product of `a`
  have hprod : ∏ w : InfinitePlace E, Φ.embedding w (a : E) =
      ∏ w : InfinitePlace E, Φ.embedding w (y : E) := by
    simp [a, Finset.prod_mul_distrib, hδ]
  rw [hprod] at hpos
  rw [map_mul, map_mul, idelePhase_complexConj_smul, mul_inv_cancel, mul_one]
  ext
  rw [coe_idelePhase_unitEmbedding, Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod,
    Complex.norm_of_nonneg' hpos.le, Circle.coe_one, div_self hpos.ne']

end CMType

namespace GlobalNumberFields.HeckeCharacter

/-- *Existence of splitting characters.* Let {lean}`E` be a CM field with a CM type {lean}`Φ`,
containing a primitive fourth and a primitive seventh root of unity, in which every root of unity is
$`\delta / \operatorname{conj}(\delta)` for a unit $`\delta` of $`\mathcal{O}_E` with
$`\prod_w \Phi_w(\delta) = 1`. Then {lean}`E` has a splitting character for {lean}`Φ`. -/
theorem exists_isSplitting (Φ : CMType E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ) :
    ∃ υ : HeckeCharacter E, υ.IsSplitting Φ := by
  -- `U`: the ideles with finite part in `Ô^×`; `R`: the products `y · c · conj c`
  set U : Subgroup (IdeleGroup (𝓞 E) E) :=
    (integralUnits (𝓞 E) E).comap (IdeleGroup.toFiniteIdele (𝓞 E) E)
  have hU : IsOpen (U : Set (IdeleGroup (𝓞 E) E)) :=
    (isOpen_integralUnits (𝓞 E) E).preimage (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E)
  set nrm : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E) E :=
    MonoidHom.id _ * MulDistribMulAction.toMonoidHom _ (complexConj E)
  set R : Subgroup (IdeleGroup (𝓞 E) E) := IdeleGroup.principalSubgroup (𝓞 E) E ⊔ nrm.range
  -- the phase on `U` extends continuously, trivially on `R`, as it is `1` on `U ⊓ R`
  obtain ⟨ψ, hcont, hψU, hψR⟩ := (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen (N := R)
    ((Φ.idelePhase : IdeleGroup (𝓞 E) E →* Circle).domRestrict U) hU).mpr
    ⟨Φ.idelePhase.continuous.comp continuous_subtypeVal, fun x hxR ↦ by
      obtain ⟨p, hp, n, hn, hx⟩ := Subgroup.mem_sup.mp (Subgroup.mem_subgroupOf.mp hxR)
      obtain ⟨y, rfl⟩ := hp
      obtain ⟨c, rfl⟩ := hn
      rw [show nrm c = c * complexConj E • c by simp [nrm]] at hx
      have hxU : IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E y *
          (c * complexConj E • c)) ∈ integralUnits (𝓞 E) E := by
        rw [hx]
        exact x.property
      rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, ← hx]
      exact Φ.idelePhase_unitEmbedding_mul_mul_complexConj_smul_eq_one h₄ h₇ hE hxU⟩
  have hψ (x : IdeleGroup (𝓞 E) E) (hx : x ∈ U) : ψ x = Φ.idelePhase x :=
    DFunLike.congr_fun hψU ⟨x, hx⟩
  have hker : IdeleGroup.principalSubgroup (𝓞 E) E ≤ (Circle.toUnits.comp ψ).ker := fun x hx ↦
    MonoidHom.mem_ker.mpr (by
      rw [MonoidHom.comp_apply, hψR (le_sup_left (b := nrm.range) hx), map_one])
  let υ : HeckeCharacter E :=
    { toMonoidHom := QuotientGroup.lift _ (Circle.toUnits.comp ψ) hker
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (Circle.continuous_toUnits.comp hcont) }
  -- `υ` is `ψ` on idele representatives
  have hυ (x : IdeleGroup (𝓞 E) E) : υ x = Circle.toUnits (ψ x) :=
    QuotientGroup.lift_mk _ hker x
  refine ⟨υ, ⟨fun c ↦ ?_, fun c ↦ ?_, fun x hx ↦ ?_⟩⟩
  · induction c using QuotientGroup.induction_on with | H x => simp [hυ]
  · induction c using QuotientGroup.induction_on with | H x => ?_
    have h : ψ x * ψ (complexConj E • x) = 1 := by
      rw [← map_mul]
      exact hψR (le_sup_right (a := IdeleGroup.principalSubgroup (𝓞 E) E) ⟨x, rfl⟩)
    rw [ideleClass_smul_mk, hυ, hυ, eq_inv_of_mul_eq_one_right h, map_inv]
  · rw [hυ, hψ x hx, Circle.toUnits_apply, Units.val_mk0]

/-- *Existence of splitting characters under the $`5040` condition.* A CM field {lean}`E` with a CM
type {lean}`Φ`, containing a primitive $`5040`-th root of unity, in which every root of unity is
$`\delta / \operatorname{conj}(\delta)` for a unit $`\delta` of $`\mathcal{O}_E` with
$`\prod_w \Phi_w(\delta) = 1`, has a splitting character for {lean}`Φ`. -/
theorem exists_isSplitting_of_isPrimitiveRoot_5040 (Φ : CMType E) {ζ : E}
    (hζ : IsPrimitiveRoot ζ 5040)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ) :
    ∃ υ : HeckeCharacter E, υ.IsSplitting Φ :=
  exists_isSplitting Φ (hζ.pow_of_dvd (by norm_num) (by norm_num : 1260 ∣ 5040))
    (hζ.pow_of_dvd (by norm_num) (by norm_num : 720 ∣ 5040)) hE

end GlobalNumberFields.HeckeCharacter

end TauCeti
