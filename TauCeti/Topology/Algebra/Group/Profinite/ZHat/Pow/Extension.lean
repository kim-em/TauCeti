/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import Mathlib.Topology.Instances.ZMod
import TauCeti.Analysis.Normed.Field.UnitSphere
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Which powers $`n \mapsto a^n` extend continuously to $`\hat{\mathbb{Z}}`

An element $`a` of a topological monoid $`M` is the value at
{name (full := TauCeti.zHat.gen)}`zHat.gen` of a continuous homomorphism $`\hat{\mathbb{Z}} \to M`
exactly when $`n \mapsto a^n` extends continuously from $`\mathbb{Z}` to $`\hat{\mathbb{Z}}`. This
is the hypothesis under which an unramified character $`\Phi \mapsto a` of the absolute Galois group
of a local field exists. Every element of finite order extends
({forward}`TauCeti.zHat.exists_hom_gen_of_isOfFinOrder`): it is the image of a generator of a finite
discrete cyclic group, to which {name (full := TauCeti.zHat.lift)}`zHat.lift` applies. This file
decides the question in three cases.

* *Normed division rings.* A continuous homomorphism from a compact group such as
  $`\hat{\mathbb{Z}}` into a normed division ring takes values of norm $`1`
  ({name}`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group`). Conversely, in a proper
  ultrametric normed division ring, such as a finite extension of $`\mathbb{Q}_{\mathcal{l}}`, the
  unit sphere is a compact totally disconnected group, so every $`a` with $`\|a\| = 1` lifts. Hence
  $`n \mapsto a^n` extends exactly when $`a` is a unit of the valuation ring.
* *Discrete groups.* The image of the compact group $`\hat{\mathbb{Z}}` in a discrete group is
  finite, so $`a` has finite order ({name}`ContinuousMonoidHom.isOfFinOrder_apply_of_compactSpace`).
  In particular an element of infinite order, such as $`1 + \mathcal{l}` in a discrete group, never
  extends.
* *Normed rings without small subgroups.* In a normed ring whose norm is homogeneous under integer
  scalars, such as $`\mathbb{C}`, every value of a continuous homomorphism from a profinite group
  such as $`\hat{\mathbb{Z}}` has finite order
  ({name}`ContinuousMonoidHom.isOfFinOrder_apply_of_compactSpace_of_totallyDisconnectedSpace`).
  Hence in $`\mathbb{C}`, $`n \mapsto \alpha^n` extends exactly when $`\alpha` is a root of unity.

## Main results

* {forward}`TauCeti.zHat.exists_hom_gen_iff_norm_eq_one`: in a proper ultrametric normed division
  ring, $`n \mapsto a^n` extends continuously to $`\hat{\mathbb{Z}}` iff $`\|a\| = 1`.
* {forward}`TauCeti.zHat.exists_hom_gen_iff_isOfFinOrder`: in a discrete group, $`n \mapsto a^n`
  extends continuously to $`\hat{\mathbb{Z}}` iff $`a` has finite order.
* {forward}`TauCeti.zHat.exists_hom_gen_iff_isOfFinOrder_of_normSMulClass`: in a normed ring whose
  norm is homogeneous under integer scalars, such as $`\mathbb{C}`, $`n \mapsto a^n` extends
  continuously to $`\hat{\mathbb{Z}}` iff $`a` has finite order.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), 297–433; arXiv:1207.4224v2, pp. 7–8.
-/

public section

open Metric

namespace TauCeti

namespace zHat

universe u v

/-- *Elements of finite order extend to $`\hat{\mathbb{Z}}`.* In a topological monoid, an element
{lean}`a` of finite order is the value at {name}`zHat.gen` of a continuous homomorphism
$`\hat{\mathbb{Z}} \to M`: it factors through the finite discrete group
{lean}`Multiplicative (ZMod (orderOf a))`, to which {name}`zHat.lift` applies. -/
theorem exists_hom_gen_of_isOfFinOrder {M : Type v} [Monoid M] [TopologicalSpace M]
    {a : M} (ha : IsOfFinOrder a) : ∃ ψ : zHat.{u} →ₜ* M, ψ gen = a := by
  let n : ℕ+ := ⟨orderOf a, ha.orderOf_pos⟩
  let g : {g : ℤ →+ Additive Mˣ // g n = 0} := ⟨zmultiplesHom _ (.ofMul ha.unit), by
    simp [← ofMul_pow, n, Units.ext_iff, pow_orderOf_eq_one]⟩
  let χ : Multiplicative (ZMod n) →ₜ* M :=
    ⟨(Units.coeHom M).comp (ZMod.lift n g).toMultiplicativeLeft, continuous_of_discreteTopology⟩
  refine ⟨χ.comp (lift (.ofAdd 1)), ?_⟩
  simpa [χ, g] using congrArg (fun x ↦ ((x.toMul : Mˣ) : M)) (ZMod.lift_coe n g 1)

section NormedDivisionRing

variable {𝕜 : Type v} [NormedDivisionRing 𝕜]

/-- *Extension to $`\hat{\mathbb{Z}}` in a local field.* In a proper ultrametric normed division
ring (for example a finite extension of $`\mathbb{Q}_{\mathcal{l}}`), $`n \mapsto a^n` extends to a
continuous homomorphism $`\hat{\mathbb{Z}} \to \mathbb{k}` exactly when $`\|a\| = 1`, that is when
{lean}`a` is a unit of the valuation ring. -/
theorem exists_hom_gen_iff_norm_eq_one [ProperSpace 𝕜] [IsUltrametricDist 𝕜] (a : 𝕜) :
    (∃ ψ : zHat.{u} →ₜ* 𝕜, ψ gen = a) ↔ ‖a‖ = 1 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.norm_apply_eq_one_of_compactSpace_of_group gen, fun ha ↦ ?_⟩
  let s : sphere (0 : 𝕜) 1 := ⟨a, by simpa using ha⟩
  refine ⟨(ContinuousMonoidHom.unitSphereSubtype 𝕜).comp (lift s), ?_⟩
  rw [_root_.ContinuousMonoidHom.comp_toFun, lift_gen, ContinuousMonoidHom.unitSphereSubtype_apply]

end NormedDivisionRing

section Discrete

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- *Extension to $`\hat{\mathbb{Z}}` in a discrete group.* In a discrete group, $`n \mapsto a^n`
extends to a continuous homomorphism $`\hat{\mathbb{Z}} \to G` exactly when {lean}`a` has finite
order. -/
theorem exists_hom_gen_iff_isOfFinOrder (a : G) :
    (∃ ψ : zHat.{u} →ₜ* G, ψ gen = a) ↔ IsOfFinOrder a :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isOfFinOrder_apply_of_compactSpace gen, exists_hom_gen_of_isOfFinOrder⟩

end Discrete

section NormedRing

variable {A : Type v} [NormedRing A] [NormSMulClass ℤ A]

/-- *Extension to $`\hat{\mathbb{Z}}` in a normed ring.* In a normed ring whose norm is homogeneous
under integer scalars, such as $`\mathbb{C}`, $`n \mapsto a^n` extends to a continuous homomorphism
$`\hat{\mathbb{Z}} \to A` exactly when {lean}`a` has finite order; in $`\mathbb{C}`, when {lean}`a`
is a root of unity. -/
theorem exists_hom_gen_iff_isOfFinOrder_of_normSMulClass (a : A) :
    (∃ ψ : zHat.{u} →ₜ* A, ψ gen = a) ↔ IsOfFinOrder a :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸
    ψ.isOfFinOrder_apply_of_compactSpace_of_totallyDisconnectedSpace gen,
    exists_hom_gen_of_isOfFinOrder⟩

end NormedRing

end zHat

end TauCeti
