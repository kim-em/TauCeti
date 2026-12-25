/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne

import TauCeti.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Harish-Chandra map of an adelic group

Let $`K` be a number field and $`G = \operatorname{Spec} H` an affine group scheme over $`K`, given
by a Hopf algebra $`H`, with group of rational characters $`X^*_K(G)`, the group-like elements of
$`H`. The *Harish-Chandra map* is the homomorphism
```
H_G : G(𝔸_K) → a_G = Hom_ℤ(X*_K(G), ℝ),    ⟨H_G(x), χ⟩ = log ‖χ(x)‖,
```
where $`\chi(x) \in \mathbb{A}_K^\times` is the value of the character $`\chi` at the adelic point
$`x` ({name}`GroupLike.characterValue`) and $`\|\cdot\|` is the idele norm. Since $`a_G` is written
additively and $`G(\mathbb{A}_K)` multiplicatively, $`H_G` takes values in {name}`Multiplicative`
$`a_G`.

Its kernel is the norm-one subgroup $`G(\mathbb{A}_K)^1` ({name}`TauCeti.AdelicPoints.normOne`). So
$`H_G` vanishes on the rational points, by the product formula, and on every compact subgroup. It is
natural: for a homomorphism $`G \to G'` with coordinate map $`\varphi : H' \to H`, the map
$`\varphi_{\mathbb{A}}` it induces on adelic points ({name}`BialgHom.mapDomain`) satisfies
$`H_{G'} \circ \varphi_{\mathbb{A}} = a(\varphi) \circ H_G`, where $`a(\varphi) : a_G \to a_{G'}` is
{name}`TauCeti.RealCharacterSpace.map`. When $`X^*_K(G)` is finitely generated, $`H_G` is continuous
for the vector space topology of $`a_G`. For the multiplicative group, whose characters are the
powers of the coordinate $`T`, it is the logarithm of the idele norm, and it is continuous.

## Main declarations

* {forward}`TauCeti.AdelicPoints.harishChandra`: the Harish-Chandra map $`H_G`, with
  {forward}`TauCeti.AdelicPoints.harishChandra_apply`:
  $`\langle H_G(x), \chi\rangle = \log \|\chi(x)\|`.
* {forward}`TauCeti.AdelicPoints.ker_harishChandra`: its kernel is the norm-one subgroup.
* {forward}`TauCeti.AdelicPoints.harishChandra_diagonal`,
  {forward}`TauCeti.AdelicPoints.harishChandra_eq_one_of_isCompact`: it vanishes on rational points
  and on compact subgroups.
* {forward}`TauCeti.AdelicPoints.harishChandra_mapDomain`: naturality,
  $`H_{G'} \circ \varphi_{\mathbb{A}} = a(\varphi) \circ H_G`.
* {forward}`TauCeti.AdelicPoints.continuous_harishChandra`: continuity, for finitely generated
  characters.
* {forward}`TauCeti.AdelicPoints.harishChandra_apply_groupLikeT`: for $`\mathbb{G}_m`, the pairing
  with the coordinate character is the logarithm of the idele norm.

## References

* J. Arthur, _An introduction to the trace formula_, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped NNReal LaurentPolynomial

namespace TauCeti.AdelicPoints

open GlobalNumberFields

variable (K H : Type*) [Field K] [NumberField K] [Semiring H] [HopfAlgebra K H]

/-- The *Harish-Chandra map* $`H_G : G(\mathbb{A}_K) \to a_G` of $`G = \operatorname{Spec} H`,
defined by $`\langle H_G(x), \chi\rangle = \log \|\chi(x)\|` for every rational character $`\chi`,
where $`\|\cdot\|` is the idele norm. As $`a_G` is written additively, it is a homomorphism to
{name}`Multiplicative` $`a_G`. -/
def harishChandra : AdelicPoints (𝓞 K) K H →* Multiplicative (RealCharacterSpace K H) where
  toFun x := .ofAdd <| RealCharacterSpace.mk
    (fun χ ↦ Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K) x) : ℝ≥0)) fun χ ψ ↦ by
      rw [GroupLike.characterValue_mul, map_mul, NNReal.log_units_mul]
  map_one' := by
    refine congrArg Multiplicative.ofAdd (RealCharacterSpace.ext fun χ ↦ ?_)
    simp
  map_mul' x y := by
    refine congrArg Multiplicative.ofAdd (RealCharacterSpace.ext fun χ ↦ ?_)
    simp only [RealCharacterSpace.mk_apply, toAdd_ofAdd,
      RealCharacterSpace.add_apply, map_mul, NNReal.log_units_mul]

variable {K H}

/-- $`\langle H_G(x), \chi\rangle = \log \|\chi(x)\|`. -/
@[simp]
theorem harishChandra_apply (x : AdelicPoints (𝓞 K) K H) (χ : GroupLike K H) :
    (harishChandra K H x).toAdd χ =
      Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K) x) : ℝ≥0) :=
  RealCharacterSpace.mk_apply _ _ χ

/-- An adelic point lies in the kernel of the Harish-Chandra map exactly when every rational
character has value of idele norm one there. -/
theorem harishChandra_eq_one_iff {x : AdelicPoints (𝓞 K) K H} :
    harishChandra K H x = 1 ↔ ∀ χ : GroupLike K H, ideleNorm (χ.characterValue _ x) = 1 := by
  rw [← toAdd_eq_zero]
  refine ⟨fun h χ ↦ ?_, fun h ↦ RealCharacterSpace.ext fun χ ↦ ?_⟩
  · refine Units.ext <| NNReal.coe_injective <| Real.eq_one_of_pos_of_log_eq_zero
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) ?_
    rw [← harishChandra_apply, h, RealCharacterSpace.zero_apply]
  · rw [harishChandra_apply, h χ, RealCharacterSpace.zero_apply]
    simp

variable (K H) in
/-- *The kernel of the Harish-Chandra map is the norm-one subgroup* $`G(\mathbb{A}_K)^1`. -/
theorem ker_harishChandra : (harishChandra K H).ker = normOne K H := by
  ext x
  rw [MonoidHom.mem_ker, harishChandra_eq_one_iff, mem_normOne_iff]

/-- *The Harish-Chandra map vanishes on rational points*, by the product formula. -/
@[simp]
theorem harishChandra_diagonal (g : WithConv (H →ₐ[K] K)) :
    harishChandra K H (diagonal (𝓞 K) K H g) = 1 := by
  rw [← MonoidHom.mem_ker, ker_harishChandra]
  exact diagonal_mem_normOne g

/-- *The Harish-Chandra map vanishes on compact subgroups.* -/
theorem harishChandra_eq_one_of_isCompact {U : Subgroup (AdelicPoints (𝓞 K) K H)}
    (hU : IsCompact (U : Set (AdelicPoints (𝓞 K) K H))) {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ U) : harishChandra K H x = 1 := by
  rw [← MonoidHom.mem_ker, ker_harishChandra]
  exact le_normOne_of_isCompact hU hx

/-- *Naturality of the Harish-Chandra map.* For a homomorphism $`G \to G'` with coordinate map
$`\varphi : H' \to H`, the induced map $`\varphi_{\mathbb{A}}` on adelic points satisfies
$`H_{G'} \circ \varphi_{\mathbb{A}} = a(\varphi) \circ H_G`. -/
theorem harishChandra_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra K H']
    (φ : H' →ₐc[K] H) (x : AdelicPoints (𝓞 K) K H) :
    harishChandra K H' (φ.mapDomain x) =
      .ofAdd (RealCharacterSpace.map φ (harishChandra K H x).toAdd) := by
  apply Multiplicative.toAdd.injective
  ext χ'
  rw [toAdd_ofAdd, RealCharacterSpace.map_apply, harishChandra_apply, harishChandra_apply,
    GroupLike.characterValue_mapDomain]

variable (K H) in
/-- *Continuity of the Harish-Chandra map.* When the rational characters of $`G` are finitely
generated, $`H_G` is continuous for the vector space topology of $`a_G`. -/
@[fun_prop]
theorem continuous_harishChandra [Group.FG (GroupLike K H)] : Continuous (harishChandra K H) := by
  have h (χ : GroupLike K H) : Continuous fun x ↦ (harishChandra K H x).toAdd χ := by
    simp only [harishChandra_apply]
    refine Real.continuousOn_log.comp_continuous ?_ fun x ↦ by simp
    exact NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
      continuous_ideleNorm.comp χ.continuous_characterValue
  exact continuous_ofAdd.comp (f := fun x ↦ (harishChandra K H x).toAdd)
    (RealCharacterSpace.continuous_iff.2 h)

/-- *The Harish-Chandra map of $`\mathbb{G}_m`.* For the multiplicative group, whose adelic points
are the ideles through {name}`TauCeti.MultiplicativeGroup.pointsMulEquiv`, the pairing of $`H_G(x)`
with the coordinate character $`T` is the logarithm of the idele norm of {lean}`x`. -/
theorem harishChandra_apply_groupLikeT (x : AdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (harishChandra K K[T;T⁻¹] x).toAdd (MultiplicativeGroup.groupLikeT K) =
      Real.log (ideleNorm (MultiplicativeGroup.pointsMulEquiv x) : ℝ≥0) := by
  rw [harishChandra_apply, MultiplicativeGroup.characterValue_groupLikeT]

end TauCeti.AdelicPoints
