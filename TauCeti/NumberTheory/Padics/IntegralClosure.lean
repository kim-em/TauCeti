/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Algebra
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.NumberTheory.Padics.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms on the integers of an intermediate field over $`\mathbb{Q}_p`

Let $`\Omega` be a normed field which is a normed $`\mathbb{Q}_p`-algebra, with a compatible
$`\mathbb{Z}_p`-algebra structure, and let $`\mathbb{Q}_p \subseteq K \subseteq \Omega` be an
intermediate field, for instance a level of the local cyclotomic tower. Its ring of integers
$`\operatorname{integralClosure}(\mathbb{Z}_p, K)` carries the norm inherited from $`\Omega`. Such a
norm is ultrametric, because it is bounded on the natural numbers.

This file records the basic metric structure of $`\operatorname{integralClosure}(\mathbb{Z}_p, K)`:

* the scalar map $`\mathbb{Z}_p \to \operatorname{integralClosure}(\mathbb{Z}_p, K)` preserves
  norms, so it is an isometry and $`\operatorname{integralClosure}(\mathbb{Z}_p, K)` is a
  topological $`\mathbb{Z}_p`-module;
* every element has norm at most one, so every unit has norm one;
* the norm topology is linear: the open balls about zero are ideals.

## Main results

* {forward}`TauCeti.norm_algebraMap_integralClosure`:
  $`\|(a : \operatorname{integralClosure}(\mathbb{Z}_p, K))\| = \|a\|` for $`a : \mathbb{Z}_p`.
* {forward}`TauCeti.norm_integralClosure_le_one`: $`\|x\| \le 1` for
  $`x : \operatorname{integralClosure}(\mathbb{Z}_p, K)`.
* {forward}`TauCeti.norm_integralClosure_eq_one_of_isUnit`: units of
  $`\operatorname{integralClosure}(\mathbb{Z}_p, K)` have norm one.
* The instances the instance {name}`ContinuousSMul` of $`\mathbb{Z}_p` on {name}`integralClosure`
  $`(\mathbb{Z}_p, K)` and
  $`\operatorname{IsLinearTopology}(\operatorname{integralClosure}(\mathbb{Z}_p, K), \operatorname{integralClosure}(\mathbb{Z}_p, K))`.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The norm of a {lean}`p`-adic integer in the integers of an intermediate field
$`\mathbb{Q}_p \subseteq K \subseteq \Omega` is its {lean}`p`-adic norm. -/
theorem norm_algebraMap_integralClosure (K : IntermediateField ℚ_[p] Ω) (a : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a‖ = ‖a‖ := by
  have h : ((algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a : K) : Ω) = algebraMap ℤ_[p] Ω a := by
    simp [IsScalarTower.algebraMap_apply ℤ_[p] K Ω]
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm, h, PadicInt.norm_algebraMap]

/-- The scalar map $`\mathbb{Z}_p \to \operatorname{integralClosure}(\mathbb{Z}_p, K)` into the
integers of an intermediate field $`\mathbb{Q}_p \subseteq K \subseteq \Omega` is an isometry. -/
theorem isometry_algebraMap_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    Isometry (algebraMap ℤ_[p] (integralClosure ℤ_[p] K)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap_integralClosure p Ω K)

/-- The integers of an intermediate field $`\mathbb{Q}_p \subseteq K \subseteq \Omega` are a
topological $`\mathbb{Z}_p`-module. -/
instance continuousSMul_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    ContinuousSMul ℤ_[p] (integralClosure ℤ_[p] K) :=
  continuousSMul_of_algebraMap _ _ (isometry_algebraMap_integralClosure p Ω K).continuous

/-- Every element of the integers of an intermediate field
$`\mathbb{Q}_p \subseteq K \subseteq \Omega` has norm at most one. -/
theorem norm_integralClosure_le_one {K : IntermediateField ℚ_[p] Ω}
    (x : integralClosure ℤ_[p] K) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  have hx : IsIntegral ℤ_[p] (x : Ω) := x.property.algebraMap
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
  exact IsUltrametricDist.isNonarchimedean_norm.apply_le_one_of_isIntegral_of_isPowMul_of_mul_le
    norm_nonneg norm_mul_le (fun x n _ ↦ norm_pow x n)
    (fun a ↦ (PadicInt.norm_algebraMap a).trans_le (PadicInt.norm_le_one a)) hx

/-- Every unit of the integers of an intermediate field $`\mathbb{Q}_p \subseteq K \subseteq \Omega`
has norm one. -/
theorem norm_integralClosure_eq_one_of_isUnit {K : IntermediateField ℚ_[p] Ω}
    {x : integralClosure ℤ_[p] K} (hx : IsUnit x) : ‖x‖ = 1 :=
  norm_map_eq_one_of_isUnit (φ := (integralClosure ℤ_[p] _).val.toRingHom)
    (norm_integralClosure_le_one p Ω) hx

/-- The norm topology on the integers of an intermediate field
$`\mathbb{Q}_p \subseteq K \subseteq \Omega` is linear: the open balls about zero are ideals, since
every element has norm at most one. -/
instance isLinearTopology_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    IsLinearTopology (integralClosure ℤ_[p] K) (integralClosure ℤ_[p] K) :=
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  isLinearTopology_of_norm_le_one (norm_integralClosure_le_one p Ω)

end TauCeti
