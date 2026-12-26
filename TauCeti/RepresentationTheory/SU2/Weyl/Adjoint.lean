/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MaximalTorus
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl group of $`\operatorname{SU}(2)` on the Lie algebra of its maximal torus

Let $`G = \operatorname{SU}(2)` be the Lie group {lean}`TauCeti.GLSpecialUnitary (Fin 2) ℂ`, with
its native Lie algebra of left-invariant derivations and adjoint action {name}`TauCeti.Lie.Ad`, and
let $`T` be its diagonal maximal torus $`\{\operatorname{diag}(e^{is}, e^{-is})\}`
({name}`TauCeti.SU2.nativeTorus`), with Lie algebra $`\mathfrak{t}`. This file computes how the
elements of $`T` and the Weyl element $`n` act on $`\mathfrak{t}`.

* $`\operatorname{Ad}(T)` is trivial on $`\mathfrak{t}`, because $`T` is commutative
  ({name}`TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup`).
* The element $`n = [[0, 1], [-1, 0]]`, the inverse of the quarter turn
  {name}`TauCeti.SU2.weylElement`, normalizes $`T` and conjugates every $`t \in T` to $`t^{-1}`. So
  it acts on $`\mathfrak{t}` by $`-1` ({forward}`TauCeti.SU2.Ad_nativeWeylElement_apply_of_mem`): if
  $`\exp(s Y) \in T` for all $`s`, then
  $`\exp(s \operatorname{Ad}_n Y) = n \exp(s Y) n^{-1} = \exp(-s Y)`, and a one-parameter subgroup
  determines its generator.

Hence $`X = \operatorname{diag}(i, -i)` ({name}`TauCeti.SU2.torusGenerator`) and $`-X` are two
elements of $`\mathfrak{t}` conjugate under {name}`TauCeti.Lie.Ad`, by the element $`n` of the
normalizer $`N(T)` ({forward}`TauCeti.SU2.Ad_nativeWeylElement_torusGenerator`), but by no element
of $`T` ({forward}`TauCeti.SU2.Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus`). This is the
simplest instance of
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit")}`TauCeti.Lie.IsMaximalTorus.exists_mem_normalizer_Ad_eq`,
which says that two elements of $`\mathfrak{t}` conjugate under {name}`TauCeti.Lie.Ad` are conjugate
under the normalizer: its conclusion cannot be strengthened to an element of the torus itself.

## Main definitions

* {forward}`TauCeti.SU2.nativeWeylElement`: the element $`[[0, 1], [-1, 0]]` of the Lie group
  $`\operatorname{SU}(2)`.

## Main results

* {forward}`TauCeti.SU2.nativeWeylElement_mem_normalizer`: $`n` normalizes the torus.
* {forward}`TauCeti.SU2.Ad_nativeWeylElement_apply_of_mem`: $`\operatorname{Ad}_n` acts on
  $`\mathfrak{t}` by $`-1`.
* {forward}`TauCeti.SU2.Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus`: no element of the torus
  conjugates $`X` to $`-X`.

## References

* A. Alexandrino and R. Bettiol, _Lie Groups and Geometric Aspects of Isometric Actions_,
  Springer, 2015, Section 4.3 (Weyl group orbits in the Lie algebra of a maximal torus).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter IV, Section 1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SU2

-- Use the operator-norm topology under which `GL(2, ℂ)` and `SU(2)` are Lie groups, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

open Lie

/-- The element $`n = [[0, 1], [-1, 0]]` of the Lie group $`\operatorname{SU}(2)`: the inverse of
the quarter turn {name}`TauCeti.SU2.weylElement`. It normalizes the diagonal torus and represents
the nontrivial element of the Weyl group. -/
def nativeWeylElement : GLSpecialUnitary (Fin 2) ℂ :=
  (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm weylElement⁻¹

/-- The matrix of {name}`TauCeti.SU2.nativeWeylElement` is $`[[0, 1], [-1, 0]]`. -/
@[simp]
theorem coe_nativeWeylElement :
    (((nativeWeylElement : GL (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  rw [nativeWeylElement, GLSpecialUnitary.coe_continuousMulEquiv_symm_apply,
    coe_weylElement_inv]

/-- *Conjugation by $`n` inverts the diagonal torus*: $`n t n^{-1} = t^{-1}` for every $`t \in T`.
-/
theorem nativeWeylElement_conj_of_mem {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) : nativeWeylElement * t * nativeWeylElement⁻¹ = t⁻¹ := by
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp (mem_nativeTorus_iff.mp ht)
  apply (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).injective
  rw [map_mul, map_mul, map_inv, map_inv, nativeWeylElement, ContinuousMulEquiv.apply_symm_apply,
    inv_inv, ← hz, weylElement_inv_conj_torusHom, map_inv]

/-- The element {lean}`n` normalizes the diagonal torus. -/
theorem nativeWeylElement_mem_normalizer :
    nativeWeylElement ∈ Subgroup.normalizer (nativeTorus : Set (GLSpecialUnitary (Fin 2) ℂ)) := by
  rw [nativeTorus_eq_map, ← Subgroup.map_equiv_normalizer_eq]
  exact Subgroup.mem_map_of_mem _ (inv_mem weylElement_mem_normalizer)

/-- *$`n` acts on $`\mathfrak{t}` by $`-1`*: $`\operatorname{Ad}_n Y = -Y` for every {lean}`Y` in
the Lie algebra of the diagonal torus. -/
theorem Ad_nativeWeylElement_apply_of_mem
    {Y : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)}
    (hY : Y ∈ lieSubalgebraOfSubgroup nativeTorus) :
    Ad nativeWeylElement Y = -Y := by
  have hexp := (mem_lieSubalgebraOfSubgroup isTorus_nativeTorus.isClosed).mp hY
  apply oneParameterSubgroup_injective
  refine ContinuousMonoidHom.ext fun s ↦ ?_
  rw [← ofAdd_toAdd s, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← conj_lieExp, nativeWeylElement_conj_of_mem (hexp _), smul_neg, lieExp_neg]

/-- *$`X` and $`-X` are conjugate by the normalizer*: $`\operatorname{Ad}_n X = -X` for
$`X = \operatorname{diag}(i, -i)`. -/
theorem Ad_nativeWeylElement_torusGenerator :
    Ad nativeWeylElement torusGenerator = -torusGenerator :=
  Ad_nativeWeylElement_apply_of_mem torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus

/-- *No element of the torus conjugates $`X` to $`-X`*, since $`\operatorname{Ad}(T)` is trivial on
$`\mathfrak{t}` and $`X \ne 0`. So the conjugating element of
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit")}`TauCeti.Lie.IsMaximalTorus.exists_mem_normalizer_Ad_eq`
cannot in general be taken in the torus. -/
theorem Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) : Ad t torusGenerator ≠ -torusGenerator := by
  rw [Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup ht
    torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus]
  intro h
  -- Over `ℝ`, `X = -X` forces `2 • X = 0`, hence `X = 0`.
  have h2 : (2 : ℝ) • torusGenerator = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact torusGenerator_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end SU2

end TauCeti
