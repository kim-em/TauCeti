/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import scripts.DocRoles

set_option doc.verso true

/-!
# Split tame characters of the CM norm-one torus

Let $`E` be a CM field with CM type $`\Phi`, and $`U` the ideles of $`E` of norm one to the maximal
real subfield. A character $`\nu : U \to S^1` trivial on the principal norm-one ideles, that is a
character of $`[U(1)]`, is _split tame_ of weight $`e` with tame part $`\psi` on a finite set $`S`
of finite places ({forward}`TauCeti.CMType.IsSplitTame`) if $`\nu` has weight $`e` and tame part
$`\psi` on $`S`, every $`\psi_v` is nontrivial, $`S` is nonempty and contains no place together with
its conjugate, and every component of $`e` is positive. So $`\nu` is tame at the places of $`S` and
unramified off $`S`, and the places of $`S` are split
({forward}`TauCeti.CMType.IsSplitTame.conjPlace_ne`).

A split tame character is tame for the modulus $`\prod_{v \in S} v`, with the character
$`x \mapsto \prod_{v \in S} \psi_v(x \bmod v)` of $`(\mathcal{O}_E / \prod_{v \in S} v)^x`
({forward}`TauCeti.CMType.IsSplitTame.isTameFor`, from
{name}`TauCeti.CMType.HasWeightTamePart.isTameFor_prod_asIdeal`).

## Main definitions

* {forward}`TauCeti.CMType.IsSplitTame`: $`\nu` is split tame of weight $`e` with tame part $`\psi`.

## Main results

* {forward}`TauCeti.CMType.IsSplitTame.conjPlace_ne`: the places of $`S` are split.
* {forward}`TauCeti.CMType.IsSplitTame.isTameFor`: a split tame character is tame for
  $`\prod_{v \in S} v`.

## References

* Adapted from the source's split tame character structure in
  [src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean][SplitTameCharacters] of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from lsernau/grh-lean.
  There the character and its tame part are bundled in a structure, with the tame part defined at
  every finite place and nontrivial exactly on $`S`; here the tame part is indexed by $`S`, as in
  {name}`TauCeti.CMType.HasWeightTamePart`, and the notion is a predicate.

[SplitTameCharacters]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

variable (Φ e) in
/-- {lean}`ν` is *split tame* of weight {lean}`e` with tame part {lean}`ψ` on the finite set
{lean}`S` of finite places: {lean}`ν` is trivial on the principal norm-one ideles, has weight
{lean}`e` and tame part {lean}`ψ` on {lean}`S`, every $`\psi_v` is nontrivial, {lean}`S` is nonempty
and contains no place together with its conjugate, and every component of {lean}`e` is positive. -/
structure IsSplitTame
    (ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (ν : U →ₜ* Circle) : Prop where
  /-- {lean}`ν` is trivial on the principal norm-one ideles. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : ν x = 1
  /-- {lean}`ν` has weight {lean}`e` and tame part {lean}`ψ` on {lean}`S`. -/
  hasWeightTamePart : Φ.HasWeightTamePart e ψ ν
  /-- Every residue character $`\psi_v`, $`v \in S`, is nontrivial. -/
  ne_one (v : S) : ψ v ≠ 1
  /-- At least one place is ramified. -/
  nonempty : S.Nonempty
  /-- No place of {lean}`S` has its conjugate in {lean}`S`. -/
  conjPlace_notMem : ∀ v ∈ S, v.conjPlace ∉ S
  /-- Every component of the weight is positive. -/
  weight_pos (τ : InfinitePlace E) : 0 < e τ

namespace IsSplitTame

variable {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle}

/-- The places at which a split tame character is ramified are split: each differs from its
conjugate. -/
theorem conjPlace_ne (h : Φ.IsSplitTame e ψ ν) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ S) :
    v.conjPlace ≠ v :=
  fun heq ↦ h.conjPlace_notMem v hv (by rwa [heq])

/-- A split tame character with tame part {lean}`ψ` on {lean}`S` is tame for the modulus
$`\prod_{v \in S} v`, with the character $`x \mapsto \prod_{v \in S} \psi_v(x \bmod v)`. -/
theorem isTameFor (h : Φ.IsSplitTame e ψ ν) :
    Φ.IsTameFor (∏ v ∈ S, v.asIdeal) ν e (tamePartCharacter _
      (fun _ hv ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv) ψ) :=
  h.hasWeightTamePart.isTameFor_prod_asIdeal h.ne_one h.nonempty

end IsSplitTame

end TauCeti.CMType
