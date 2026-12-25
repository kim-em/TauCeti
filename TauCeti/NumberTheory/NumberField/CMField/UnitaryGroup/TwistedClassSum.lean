/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.UltrametricFourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.ResidueReduction
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted class sums on the finite adelic points of $`U(1)`

Let $`E` be a CM field, $`S` a finite set of finite places of $`E` and $`G_f = U(1)(\mathbb{A}_f)`
the finite adelic unitary group of rank one, which is commutative. Let $`\Gamma \le G_f` contain the
rational points $`U(1)(E)`, let $`K \le G_f` contain the principal level $`K(\prod_{v \in S} v)`,
and suppose that $`\Gamma \backslash G_f / K = G_f / (\Gamma \sqcup K)` is finite. For every
function $`s` on $`G_f`, every ultrametric place $`\iota` of $`\mathbb{C}` and every choice of
representatives $`g` of the classes, there are a point $`z` and a weight-zero tame character $`\chi`
of $`[U(1)]` with tame part trivial off $`S` such that
$`|\iota(s(1))| \le \left|\iota\left(\sum_g \chi(\det(g z)) s(g z) / \#(\Gamma \backslash G_f / K)\right)\right|`.

The abstract pigeonhole is {name}`Subgroup.exists_norm_le_norm_twistedClassSum`. The character it
produces is a character of the finite group $`G_f / (\Gamma \sqcup K)`; the finite part
$`u \mapsto u_f` of a norm-one idele ({name}`TauCeti.finiteAdelicUnitaryGroup.ofNormOne`) pulls it
back to $`[U(1)]`. The pullback is trivial on the principal ideles, as $`\Gamma` contains the
rational points, and continuous, as $`K` contains the open principal level. On integral ideles it is
trivial on the kernel of reduction at $`S`, so it is the product of residue characters at the places
of $`S` ({name}`MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy`).

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.exists_normOneTameCharacter_apply_detNormOneIdele`: a
  character of $`U(1)(\mathbb{A}_f)` trivial on $`H \supseteq U(1)(E) K(\prod_{v \in S} v)` with
  $`H` of finite index is $`\chi \circ \det` for a weight-zero tame character $`\chi` at $`S`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.exists_norm_le_norm_twistedClassSum`: the twisted
  class-sum bound.

## References

This follows the source's lemma on the norm of the twisted class sum and
[New.rationalU1_sup_integralU1_le_comap][TwistedValueHeights-74] in
[grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean][TwistedValueHeights], and
[New.AutChar.exists_mem_tameChars][Basic-637] in
[grh/src/Lib/ClassField/HeckeCharacter/Basic.lean][Basic], of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC).

[TwistedValueHeights]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TwistedValueHeights-74]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean#L74
[Basic-637]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean#L637
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing IsMulCommutative

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- *Characters of the classes of $`U(1)(\mathbb{A}_f)` come from tame characters.* Let
$`H \le U(1)(\mathbb{A}_f)` be of finite index, contain the rational points and the principal level
$`K(\prod_{v \in S} v)`, and let {lean}`χ` be a character trivial on {lean}`H`. Then
$`\chi = \xi \circ \det` for a weight-zero tame character $`\xi` of $`[U(1)]` whose tame part is
trivial off {lean}`S`. -/
theorem exists_normOneTameCharacter_apply_detNormOneIdele
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {H : Subgroup (finiteAdelicUnitaryGroup E Unit)} [Finite (finiteAdelicUnitaryGroup E Unit ⧸ H)]
    (hΓ : ∀ (γ : Eˣ) (g : finiteAdelicUnitaryGroup E Unit),
      (g : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (FiniteAdeleRing.unitEmbedding _ E γ) →
        g ∈ H)
    (hK : principalUnitaryLevel E Unit (∏ v ∈ S, v.asIdeal) ≤ H)
    (χ : finiteAdelicUnitaryGroup E Unit →* ℂˣ) (hχ : H ≤ χ.ker) :
    ∃ ξ : NormOneTameCharacter (maximalRealSubfield E) E S, ∀ g,
      (ξ.toContinuousMonoidHom (detNormOneIdele E g) : ℂ) = χ g := by
  classical
  -- The values of `χ` are roots of unity, of order dividing the index of `H`.
  have hnorm (g) : (χ g : ℂ) ∈ Submonoid.unitSphere ℂ := by
    have hg : g ^ Nat.card (_ ⧸ H) ∈ H := by
      simpa only [Subgroup.index_eq_card] using H.pow_index_mem g
    refine mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one ?_
      (Nat.card_pos (α := finiteAdelicUnitaryGroup E Unit ⧸ H)).ne')
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ hg, Units.val_one]
  -- The pullback `χ₀ = χ ∘ ofNormOne` as a `Circle`-valued character, and its evaluation rule.
  let χ₀ : normOneIdeles (maximalRealSubfield E) E →* Circle :=
    (((Units.coeHom ℂ).comp χ).codRestrict (Submonoid.unitSphere ℂ) hnorm).comp (ofNormOne E)
  have hχ₀_apply (x) : (χ₀ x : ℂ) = χ (ofNormOne E x) := rfl
  have hχ₀ (x) (hx : ofNormOne E x ∈ H) : χ₀ x = 1 :=
    Circle.ext (by rw [hχ₀_apply, MonoidHom.mem_ker.mp (hχ hx), Units.val_one, Circle.coe_one])
  -- `χ₀` is trivial on the preimage of the open principal level, so it is continuous.
  have hN : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ ↦ v.ne_bot
  have hcont : Continuous χ₀ := by
    refine continuous_of_continuousAt_one χ₀ (tendsto_const_nhds.congr' ?_)
    filter_upwards [continuous_ofNormOne.continuousAt.preimage_mem_nhds
      ((isOpen_principalUnitaryLevel hN).mem_nhds (by simp))] with x hx
    exact (map_one χ₀).trans (hχ₀ x (hK hx)).symm
  -- On integral ideles, `χ₀` factors through the reduction at the places of `S`.
  obtain ⟨F, hF⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy
    (normOneResidueReduction (maximalRealSubfield E) E S)
    (χ₀.comp (normOneIntegralIdeles _ E).subtype)).2 fun x hx ↦
      hχ₀ x (hK (ofNormOne_mem_principalUnitaryLevel x hx))
  -- `Γ` contains the rational points, so `χ₀` is trivial on the principal ideles.
  have hprin (x : normOneIdeles (maximalRealSubfield E) E)
      (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : χ₀ x = 1 := by
    obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp hx
    exact hχ₀ x (hΓ γ _ (by rw [coe_ofNormOne, ← hγ, IdeleGroup.toFiniteIdele_unitEmbedding]))
  refine ⟨⟨⟨χ₀, hcont⟩, hprin, fun w ↦ F.comp (MonoidHom.mulSingle
      (fun w : S ↦ (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ) w),
    fun x hx ↦ ?_⟩, fun g ↦ ?_⟩
  · have hx' := mem_normOneIntegralIdeles.2 hx
    have h := DFunLike.congr_fun hF ⟨x, hx'⟩
    rw [MonoidHom.comp_apply, ← Finset.univ_prod_mulSingle
      (normOneResidueReduction (maximalRealSubfield E) E S ⟨x, hx'⟩), map_prod] at h
    simpa using h.symm
  · -- `ξ` evaluates as `χ₀`, being built from it above.
    exact (hχ₀_apply (detNormOneIdele E g)).trans (by rw [ofNormOne_detNormOneIdele])

/-- *The twisted class-sum bound for $`U(1)`.* Let $`\Gamma \le U(1)(\mathbb{A}_f)` contain the
rational points, let {lean}`K` contain the principal level $`K(\prod_{v \in S} v)`, and let
{lean}`rep` choose representatives of the finitely many classes
$`\Gamma \backslash U(1)(\mathbb{A}_f) / K = U(1)(\mathbb{A}_f) / (\Gamma \sqcup K)`. For every
function {lean}`s` and every ring homomorphism {lean}`ι` from $`\mathbb{C}` to an ultrametric field,
there are a point $`z` and a weight-zero tame character $`\xi` at {lean}`S` such that the class sum
of $`g \mapsto \xi(\det(g z)) s(g z)`, divided by the number of classes, has norm under {lean}`ι` at
least {lean}`‖ι (s 1)‖`. -/
theorem exists_norm_le_norm_twistedClassSum {F : Type*} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) (S : Finset (HeightOneSpectrum (𝓞 E)))
    {Γ K : Subgroup (finiteAdelicUnitaryGroup E Unit)}
    (hΓ : ∀ (γ : Eˣ) (g : finiteAdelicUnitaryGroup E Unit),
      (g : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (FiniteAdeleRing.unitEmbedding _ E γ) →
        g ∈ Γ)
    (hK : principalUnitaryLevel E Unit (∏ v ∈ S, v.asIdeal) ≤ K)
    [Fintype (finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K)]
    (rep : finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K → finiteAdelicUnitaryGroup E Unit)
    (hrep : ∀ q, QuotientGroup.mk (rep q) = q) (s : finiteAdelicUnitaryGroup E Unit → ℂ) :
    ∃ (z : finiteAdelicUnitaryGroup E Unit) (ξ : NormOneTameCharacter (maximalRealSubfield E) E S),
      ‖ι (s 1)‖ ≤ ‖ι ((Fintype.card (finiteAdelicUnitaryGroup E Unit ⧸ Γ ⊔ K) : ℂ)⁻¹ *
        ∑ q, (ξ.toContinuousMonoidHom (detNormOneIdele E (rep q * z)) : ℂ) * s (rep q * z))‖ := by
  obtain ⟨z, χ, hχ, hle⟩ := (Γ ⊔ K).exists_norm_le_norm_twistedClassSum ι rep hrep s 1
  obtain ⟨ξ, hξ⟩ := exists_normOneTameCharacter_apply_detNormOneIdele
    (fun γ g hg ↦ Subgroup.mem_sup_left (hΓ γ g hg)) (hK.trans le_sup_right) χ hχ
  exact ⟨z, ξ, by simpa only [hξ] using hle⟩

end TauCeti.finiteAdelicUnitaryGroup
