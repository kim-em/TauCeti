/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the CM norm-one torus on determinants of $`K_0`

Let $`E` be a CM field with CM type $`\Phi`, $`U` the ideles of $`E` of norm one to the maximal real
subfield, and $`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})` the integral points of the finite
adelic unitary group. The determinant of $`g \in G_f`, with infinite components $`1`, is a point of
$`U` ({name}`TauCeti.finiteAdelicUnitaryGroup.detNormOne`).

If $`\nu : U \to S^1` has weight $`e` and tame part $`\psi` on a finite set $`Q` of places, then for
$`k \in K_0`, $`\nu(\det k) = \prod_{v \in Q} \psi_v(\det(k \bmod v))`. If $`\nu` is tame for an
ideal $`\mathfrak{m}` with character $`\chi` ({name}`TauCeti.CMType.IsTameFor`), then
$`\nu(\det k) = \chi(\det(k \bmod \mathfrak{m}))`.

## Main results

* {forward}`TauCeti.CMType.HasWeightTamePart.apply_detNormOne`:
  $`\nu(\det k) = \prod_{v \in Q} \psi_v(\det(k \bmod v))`.
* {forward}`TauCeti.CMType.IsTameFor.apply_detNormOne`:
  $`\nu(\det k) = \chi(\det(k \bmod \mathfrak{m}))`.

## References

* Ported from the source's lemma expressing a weighted automorphic character on determinants through
  the character of its tame part and the source's lemma on tame characters applied to determinants
  in [src/Lib/ClassField/HeckeCharacter/TameModulus.lean][TameModulus], with the determinant formula
  of the source's lemma writing a weighted automorphic character on determinants as a product over
  places in [src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean][SplitTameCharacters], of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from lsernau/grh-lean.

[TameModulus]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/TameModulus.lean
[SplitTameCharacters]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- *Characters on determinants of $`K_0`.* If {lean}`ν` has weight {lean}`e` and tame part
{lean}`ψ` on {lean}`Q`, then for $`k \in K_0`,
$`\nu(\det k) = \prod_{v \in Q} \psi_v(\det(k \bmod v))`. -/
theorem HasWeightTamePart.apply_detNormOne {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) = ∏ v : Q, ψ v (GeneralLinearGroup.det (residueProj E ι v.val k)) := by
  have hk : IdeleGroup.toFiniteIdele (𝓞 E) E (detNormOne E ι k : IdeleGroup (𝓞 E) E) ∈
      integralUnits (𝓞 E) E := by
    rw [coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact det_mem_integralUnits k
  -- The infinite components of `det k` are `1`, so the weight character is trivial there.
  have hw : Φ.normOneWeightCharacter e (detNormOne E ι k) = 1 := by
    rw [← Circle.coe_eq_one, coe_normOneWeightCharacter_apply, coe_detNormOne]
    simp
  rw [h.apply _ hk, hw, one_mul]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) ?_
  rw [← integralUnitsReduction_det]
  congr 1
  exact Subtype.ext <| (congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E) (coe_detNormOne _)).trans
    (IdeleGroup.toFiniteIdele_ofFiniteIdele (𝓞 E) E _)

namespace IsTameFor

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- *Tame characters on determinants of $`K_0`.* If {lean}`ν` is tame for {lean}`𝔪` with character
{lean}`χ`, then $`\nu(\det k) = \chi(\det(k \bmod \mathfrak{m}))` for $`k \in K_0`, where
$`k \bmod \mathfrak{m}` is read in $`\operatorname{GL}_n(\mathcal{O}_E / \mathfrak{m})` through
$`\mathcal{O}_E / \mathfrak{m} \simeq \hat{O} / \mathfrak{m}\hat{O}`. -/
theorem apply_detNormOne (h : Φ.IsTameFor 𝔪 ν d χ) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) =
      χ (Units.map (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E h.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det (integralAdelicUnitaryReduction E ι 𝔪 k))) := by
  obtain ⟨-, Q, hQ, ψ, hν, -, rfl⟩ := isTameFor_iff.1 h
  rw [hν.apply_detNormOne, tamePartCharacter_apply]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) (Units.ext ?_)
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  rw [residueProj_apply, integralProj_integralAdelicUnitaryGroupEquiv,
    integralAdelicUnitaryReduction_apply, MulEquiv.symm_apply_apply,
    GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  simp

end IsTameFor

end TauCeti.CMType
