/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.CharacterExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the CM norm-one torus with given weight and tame part

Let $`E` be a CM field with CM type $`\Phi`, and $`U` the ideles of $`E` whose norm to the maximal
real subfield is one. A character $`\chi : U \to S^1` has _weight_ $`e` and _tame part_ $`\psi`, a
family of characters of the residue-field units at the places of a finite set $`Q`, if on every
$`x \in U` with integral finite part
$`\chi(x) = \prod_w \Phi_w(x_w)^{e(w)} \cdot \prod_{v \in Q} \psi_v(x \bmod v)`.

A character of weight $`e` and tame part $`\psi`, trivial on the rational points of $`U`, exists as
soon as the right-hand side is $`1` at the integers $`u` of $`E` with $`u \bar{u} = 1`; these are
the rational points of $`U` with integral finite part. Weights add and tame parts multiply under
products of characters. The critical pairs of
{name (scope := "TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair")}`TauCeti.CriticalPair`
are stated with this predicate.

## Main definitions

* {forward}`TauCeti.CMType.HasWeightTamePart`: $`\chi` has weight $`e` and tame part $`\psi`.

## Main results

* {forward}`TauCeti.CMType.hasWeightTamePart_iff`: the defining formula of
  {forward (full := TauCeti.CMType.HasWeightTamePart)}`HasWeightTamePart`.
* {forward}`TauCeti.CMType.exists_hasWeightTamePart`: existence of an automorphic character of given
  weight and tame part.
* {forward}`TauCeti.CMType.HasWeightTamePart.mul`: weights add and tame parts multiply (also
  {forward (full := TauCeti.CMType.HasWeightTamePart.pow)}`pow`,
  {forward (full := TauCeti.CMType.HasWeightTamePart.zpow)}`zpow`).

## References

* Ported from the source's weight predicate (New.AutChar.HasWeight), its multiplicativity lemma
  (New.AutChar.HasWeight.mul) and its existence lemma for characters of given weight in
  [src/Lib/ClassField/HeckeCharacter/Basic.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/ClassField/HeckeCharacter/Basic.lean)
  of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from lsernau/grh-lean.
* {forward}`TauCeti.CMType.HasWeightTamePart.zpow` has the statement of the source's power lemma
  (New.AutChar.HasWeight.zpow) in
  [grh/src/Lib/ClassField/HeckeCharacter/Basic.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean)
  of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
  [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1); the proof is independent.
* A. Raghuram, _Notes on the Arithmetic of Hecke L-Functions_, arXiv:2207.03399, §4.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Q : Finset (HeightOneSpectrum (𝓞 E))}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The character {lean}`χ` of the norm-one ideles has weight {lean}`e` and tame part {lean}`ψ`
(read in the CM type {lean}`Φ`): on every norm-one idele $`x` with integral finite part, $`\chi(x)`
is the weight character of {lean}`e` at $`x` times the product over $`v \in Q` of
$`\psi_v(x \bmod v)`. -/
def HasWeightTamePart (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (χ : U →ₜ* Circle) : Prop :=
  ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
    χ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩)

variable {Φ : CMType E} {e e' : InfinitePlace E → ℤ}
  {ψ ψ' : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- {lean}`χ` has weight {lean}`e` and tame part {lean}`ψ` exactly when it is given by the weight
character of {lean}`e` times the tame characters $`\psi_v` at every norm-one idele with integral
finite part. -/
theorem hasWeightTamePart_iff {χ : U →ₜ* Circle} : Φ.HasWeightTamePart e ψ χ ↔
    ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
      χ x = Φ.normOneWeightCharacter e x *
        ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) :=
  .rfl

/-- A character of weight {lean}`e` and tame part {lean}`ψ` is the weight character of {lean}`e`
times the tame characters $`\psi_v` at a norm-one idele with integral finite part. -/
theorem HasWeightTamePart.apply {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E) :
    χ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) :=
  h x hx

/-- At a norm-one idele whose finite part is integral and reduces to one at every place of
{lean}`Q`, {lean}`χ` is the weight character of {lean}`e`. -/
theorem HasWeightTamePart.apply_of_integralUnitsReduction_eq_one {χ : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hred : ∀ v : Q,
      v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩ = 1) :
    χ x = Φ.normOneWeightCharacter e x := by
  rw [h.apply x hx]
  simp [hred]

/-- At a norm-one idele with trivial finite part, {lean}`χ` is the weight character of {lean}`e`. -/
theorem HasWeightTamePart.apply_of_toFiniteIdele_eq_one {χ : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    χ x = Φ.normOneWeightCharacter e x := by
  have hx' : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E :=
    hx ▸ (integralUnits (𝓞 E) E).one_mem
  refine h.apply_of_integralUnitsReduction_eq_one x hx' fun v ↦ ?_
  simp [show (⟨_, hx'⟩ : integralUnits (𝓞 E) E) = 1 from Subtype.ext hx]

/-- The trivial character has weight $`0` and trivial tame part. -/
theorem hasWeightTamePart_one : Φ.HasWeightTamePart (Q := Q) 0 1 1 := by
  intro x hx
  simp

/-- The product of characters of weights {lean}`e`, {lean}`e'` and tame parts {lean}`ψ`, {lean}`ψ'`
has weight $`e + e'` and tame part $`\psi \psi'`. -/
theorem HasWeightTamePart.mul {χ χ' : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ)
    (h' : Φ.HasWeightTamePart e' ψ' χ') : Φ.HasWeightTamePart (e + e') (ψ * ψ') (χ * χ') := by
  intro x hx
  rw [mul_apply, h x hx, h' x hx, normOneWeightCharacter_add,
    mul_apply]
  simp only [Pi.mul_apply, MonoidHom.mul_apply, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- The inverse of a character of weight {lean}`e` and tame part {lean}`ψ` has weight $`-e` and tame
part $`\psi^{-1}`. -/
theorem HasWeightTamePart.inv {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) :
    Φ.HasWeightTamePart (-e) ψ⁻¹ χ⁻¹ := by
  intro x hx
  rw [inv_apply, h x hx, normOneWeightCharacter_neg,
    inv_apply]
  simp only [Pi.inv_apply, MonoidHom.inv_apply, Finset.prod_inv_distrib, mul_inv]

/-- The {lean}`n`-th power of a character of weight {lean}`e` and tame part {lean}`ψ` has weight
$`n \cdot e` and tame part $`\psi^n`. -/
theorem HasWeightTamePart.pow {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (n : ℕ) :
    Φ.HasWeightTamePart (n • e) (ψ ^ n) (χ ^ n) := by
  induction n with
  | zero => simpa using hasWeightTamePart_one
  | succ n ih => simpa only [succ_nsmul, pow_succ] using ih.mul h

/-- The {lean}`n`-th power of a character of weight {lean}`e` and tame part {lean}`ψ`, for an
integer {lean}`n`, has weight $`n \cdot e` and tame part $`\psi^n`. -/
theorem HasWeightTamePart.zpow {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (n : ℤ) :
    Φ.HasWeightTamePart (n • e) (ψ ^ n) (χ ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast] using h.pow n
  | negSucc n => simpa only [negSucc_zsmul, zpow_negSucc] using (h.pow (n + 1)).inv

/-- *Existence of a character of given weight and tame part.* Suppose that
$`\prod_w \Phi_w(u)^{e(w)} \cdot \prod_{v \in Q} \psi_v(u \bmod v) = 1` for every integer $`u` of
{lean}`E` with $`u \bar{u} = 1`, that is, for every $`u \in E^x` whose principal idele has norm one
and integral finite part. Then some continuous character of the norm-one ideles, trivial on the
principal ones, has weight {lean}`e` and tame part {lean}`ψ`. -/
theorem exists_hasWeightTamePart (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (h : ∀ (u : Eˣ), IdeleGroup.unitEmbedding (𝓞 E) E u ∈ U →
      ∀ hu : FiniteAdeleRing.unitEmbedding (𝓞 E) E u ∈ integralUnits (𝓞 E) E,
        (∏ w, Φ.embedding w u ^ e w) *
          ∏ v : Q, (ψ v (v.val.integralUnitsReduction ⟨_, hu⟩) : ℂ) = 1) :
    ∃ χ : U →ₜ* Circle,
      (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        Φ.HasWeightTamePart e ψ χ := by
  -- The norm-one ideles with integral finite part form an open subgroup `H`, on which the
  -- prescribed formula defines a continuous character `χ₀`.
  let toFin : U →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
    (IdeleGroup.toFiniteIdele (𝓞 E) E).comp (Subgroup.subtype _)
  let H : Subgroup U := (integralUnits (𝓞 E) E).comap toFin
  have hH : IsOpen (H : Set U) := (isOpen_integralUnits (𝓞 E) E).preimage
    ((IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal)
  let g : H →* integralUnits (𝓞 E) E := (toFin.comp H.subtype).codRestrict _ fun x ↦ x.property
  have hg : Continuous g := ((IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  let χ₀ : H →* Circle := (Φ.normOneWeightCharacter e).toMonoidHom.comp H.subtype *
    ∏ v : Q, ((ψ v).comp v.val.integralUnitsReduction).comp g
  have hχ₀ (x : H) : χ₀ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction (g x)) := by
    simp [χ₀]
  have hc : Continuous χ₀ := by
    refine Continuous.congr ?_ fun x ↦ (hχ₀ x).symm
    exact ((Φ.normOneWeightCharacter e).continuous.comp continuous_subtypeVal).mul
      (continuous_finsetProd _ fun v _ ↦
        (v.val.continuous_comp_integralUnitsReduction (ψ v)).comp hg)
  -- By hypothesis `χ₀` kills the principal ideles in `H`, so it extends to all of `U`.
  let P : Subgroup U := (IdeleGroup.principalSubgroup (𝓞 E) E).comap (Subgroup.subtype _)
  have hP : P.subgroupOf H ≤ χ₀.ker := by
    rintro ⟨⟨x, hxU⟩, hxH⟩ hxP
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp hxP)
    -- Membership in `H` says that the finite idele `toFin x` is integral.
    have hgx : g ⟨⟨_, hxU⟩, hxH⟩ = ⟨FiniteAdeleRing.unitEmbedding (𝓞 E) E u,
        IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 E) E u ▸ hxH⟩ :=
      Subtype.ext (IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 E) E u)
    rw [MonoidHom.mem_ker, hχ₀, hgx, ← Circle.coe_eq_one, Circle.coe_mul,
      coe_normOneWeightCharacter_unitEmbedding, Circle.coe_prod]
    exact h u hxU _
  obtain ⟨χ, hχc, hχH, hχP⟩ :=
    (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen (N := P) χ₀ hH).mpr ⟨hc, hP⟩
  refine ⟨⟨χ, hχc⟩, fun x hx ↦ hχP hx, fun x hx ↦ ?_⟩
  -- On `H` the extension is `χ₀`; `χ.domRestrict H` and `g` evaluate definitionally to `χ x`
  -- and to the finite idele of `x`.
  exact (DFunLike.congr_fun hχH ⟨x, hx⟩).trans (hχ₀ ⟨x, hx⟩)

end TauCeti.CMType
