/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Strong continuity of the holomorphic discrete series

The weight-$`n` action $`\pi_n` of $`\operatorname{SL}(2, \mathbb{R})` on the weighted Bergman space
$`A^2_n` of the upper half-plane ({name}`TauCeti.holomorphicDiscreteSeries`) is strongly continuous:
every orbit $`g \mapsto \pi_n(g) u` is continuous. Together with unitarity this makes $`\pi_n` a
unitary representation of the locally compact group $`\operatorname{SL}(2, \mathbb{R})`, and for
even $`n` of $`\operatorname{PSL}(2, \mathbb{R})`. For $`n \ge 2` this is the holomorphic discrete
series; for $`n \le 1` the space $`A^2_n` is zero.

The proof goes through the reproducing kernel. Pairing with the kernel vector $`K_{\tau}` of a point
$`\tau \in \mathbb{H}` evaluates at $`\tau`, so
$`\langle K_{\tau}, \pi_n(g) u \rangle = j(g^{-1}, \tau)^{-n} u(g^{-1} \cdot \tau)`, which is
continuous in $`g` because $`u` is holomorphic on $`\mathbb{H}` and
$`\operatorname{SL}(2, \mathbb{R})` acts continuously. The kernel vectors span a dense subspace
({name}`RKHS.kerFun_dense`), and continuity of a unitary family is tested on matrix coefficients
against a set with dense span
({name}`TauCeti.StrongUnitary.continuous_iff_forall_continuous_inner_of_dense_span`).

## Main results

* {forward_lean (ns := TauCeti)}`(holomorphicDiscreteSeriesStrongUnitary n :
  Matrix.SpecialLinearGroup (Fin 2) ℝ →* StrongUnitary ℂ (discreteSeriesSpace n))` with
  {forward}`TauCeti.continuous_holomorphicDiscreteSeriesStrongUnitary`, continuity for the strong
  operator topology, and the same for $`\operatorname{PSL}(2, \mathbb{R})` and even $`n`
  ({forward}`TauCeti.continuous_holomorphicDiscreteSeriesPSL_apply`,
  {forward}`TauCeti.continuous_holomorphicDiscreteSeriesPSLStrongUnitary`).
* {forward}`TauCeti.continuous_inner_holomorphicDiscreteSeries`: the matrix coefficients are
  continuous.
* {forward}`TauCeti.continuous_holomorphicDiscreteSeries_apply`: the orbits $`g \mapsto \pi_n(g) u`
  are continuous.
* {forward_lean}`TauCeti.holomorphicDiscreteSeriesContRepresentation n`: $`\pi_n` as a
  {name}`ContRepresentation`, which is unitary
  ({forward}`TauCeti.isUnitary_holomorphicDiscreteSeriesContRepresentation`).

## References

* Goodman–de la Harpe–Jones, _Coxeter Graphs and Towers of Algebras_, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of
  $`\operatorname{PSL}_2(\mathbb{R})`).
-/

public noncomputable section

open MeasureTheory Set UpperHalfPlane Matrix.SpecialLinearGroup Filter Topology
open scoped InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- For a point $`\tau \in \mathbb{H}`, the value
$`(\pi_n(g) u)(\tau) = j(g^{-1}, \tau)^{-n} u(g^{-1} \cdot \tau)` is continuous in
$`g \in \operatorname{SL}(2, \mathbb{R})`. -/
theorem continuous_representative_holomorphicDiscreteSeries (u : discreteSeriesSpace n) (τ : ℍ) :
    Continuous fun g : SL(2, ℝ) ↦
      WeightedBergmanSpace.representative (holomorphicDiscreteSeries n g u) τ := by
  simp_rw [representative_holomorphicDiscreteSeries]
  have hdenom : Continuous fun g : SL(2, ℝ) ↦ denom (mapGL ℝ g⁻¹) τ := by
    simp only [denom, mapGL_coe_matrix]
    fun_prop
  have hdenom0 (g : SL(2, ℝ)) : denom (mapGL ℝ g⁻¹) τ ≠ 0 :=
    denom_ne_zero _ τ
  refine ((hdenom.pow n).inv₀ fun g ↦ pow_ne_zero n (hdenom0 g)).mul ?_
  exact (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn
    |>.comp_continuous (continuous_coe.comp (continuous_inv.smul continuous_const))
      fun g ↦ (g⁻¹ • τ).im_pos

/-- Pairing with a kernel vector:
$`g \mapsto \langle K_{\tau}, \pi_n(g) u \rangle = (\pi_n(g) u)(\tau)` is continuous. -/
private theorem continuous_inner_kerFun (u : discreteSeriesSpace n) (τ : upperHalfPlaneOpens)
    (c : ℂ) :
    Continuous fun g : SL(2, ℝ) ↦
      ⟪RKHS.kerFun (discreteSeriesSpace n) τ c, holomorphicDiscreteSeries n g u⟫_ℂ := by
  simp_rw [RKHS.kerFun_inner, WeightedBergmanSpace.coe_eq_representative]
  have h := continuous_representative_holomorphicDiscreteSeries u
    (homeomorphUpperHalfPlaneOpens.symm τ)
  rw [coe_homeomorphUpperHalfPlaneOpens_symm_apply] at h
  exact continuous_const.inner h

/-- *The weight-{lean}`n` action of $`\operatorname{SL}(2, \mathbb{R})` on $`A^2_n`* as a
homomorphism to the unitary group of $`A^2_n` with its strong operator topology. For $`n \ge 2` this
is the holomorphic discrete series of weight {lean}`n`; for $`n \le 1` the space $`A^2_n` is zero.
-/
def holomorphicDiscreteSeriesStrongUnitary (n : ℕ) :
    SL(2, ℝ) →* StrongUnitary ℂ (discreteSeriesSpace n) :=
  StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp (holomorphicDiscreteSeries n)

@[simp]
theorem holomorphicDiscreteSeriesStrongUnitary_apply (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesStrongUnitary n g u = holomorphicDiscreteSeries n g u :=
  StrongUnitary.linearIsometryEquiv_symm_apply _ _

/-- *Strong continuity of the holomorphic discrete series*: $`\pi_n` is continuous into the unitary
group with the strong operator topology. -/
theorem continuous_holomorphicDiscreteSeriesStrongUnitary (n : ℕ) :
    Continuous (holomorphicDiscreteSeriesStrongUnitary n) := by
  refine (StrongUnitary.continuous_iff_forall_continuous_inner_of_dense_span
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (RKHS.kerFun_dense _))).2 ?_
  rintro _ ⟨τ, c, rfl⟩ u
  simpa using continuous_inner_kerFun u τ c

/-- *Weak continuity.* Every matrix coefficient $`g \mapsto \langle \xi, \pi_n(g) u \rangle` is
continuous. -/
theorem continuous_inner_holomorphicDiscreteSeries (ξ u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ ⟪ξ, holomorphicDiscreteSeries n g u⟫_ℂ := by
  simpa using
    StrongUnitary.continuous_iff_forall_continuous_inner.1
      (continuous_holomorphicDiscreteSeriesStrongUnitary n) ξ u

/-- *Strong continuity of the holomorphic discrete series*: every orbit $`g \mapsto \pi_n(g) u` is
continuous. -/
theorem continuous_holomorphicDiscreteSeries_apply (u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ holomorphicDiscreteSeries n g u := by
  simpa using
    (StrongUnitary.continuous_iff_forall_continuous.1
      (continuous_holomorphicDiscreteSeriesStrongUnitary n)) u

/-- *The holomorphic discrete series as a continuous representation*: the weight-{lean}`n` action of
$`\operatorname{SL}(2, \mathbb{R})` on $`A^2_n` by continuous linear maps, obtained from
{lean}`TauCeti.holomorphicDiscreteSeriesStrongUnitary n`. -/
def holomorphicDiscreteSeriesContRepresentation (n : ℕ) :
    ContRepresentation ℂ SL(2, ℝ) (discreteSeriesSpace n) :=
  StrongUnitary.toContRepresentation (holomorphicDiscreteSeriesStrongUnitary n)

/-- {lean}`TauCeti.holomorphicDiscreteSeriesContRepresentation n g` acts as $`\pi_n(g)`. -/
@[simp]
theorem holomorphicDiscreteSeriesContRepresentation_apply (g : SL(2, ℝ))
    (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesContRepresentation n g u = holomorphicDiscreteSeries n g u := by
  rw [holomorphicDiscreteSeriesContRepresentation, StrongUnitary.toContRepresentation_apply_apply,
    holomorphicDiscreteSeriesStrongUnitary_apply]

/-- {lean}`TauCeti.holomorphicDiscreteSeriesContRepresentation n` is unitary. -/
theorem isUnitary_holomorphicDiscreteSeriesContRepresentation :
    (holomorphicDiscreteSeriesContRepresentation n).IsUnitary :=
  StrongUnitary.isUnitary_toContRepresentation _

/-- *The weight-{lean}`n` action of $`\operatorname{PSL}(2, \mathbb{R})` on $`A^2_n`* for even
{lean}`n`, as a homomorphism to the unitary group of $`A^2_n` with its strong operator topology. For
$`n \ge 2` this is the holomorphic discrete series of $`\operatorname{PSL}(2, \mathbb{R})`; for
$`n = 0` the space $`A^2_n` is zero. -/
def holomorphicDiscreteSeriesPSLStrongUnitary (n : ℕ) (hn : Even n) :
    PSL(2, ℝ) →* StrongUnitary ℂ (discreteSeriesSpace n) :=
  StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp (holomorphicDiscreteSeriesPSL n hn)

@[simp]
theorem holomorphicDiscreteSeriesPSLStrongUnitary_apply (hn : Even n) (g : PSL(2, ℝ))
    (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesPSLStrongUnitary n hn g u = holomorphicDiscreteSeriesPSL n hn g u :=
  StrongUnitary.linearIsometryEquiv_symm_apply _ _

/-- For even {lean}`n`, the representation of $`\operatorname{PSL}(2, \mathbb{R})` (with the
quotient topology) is strongly continuous. -/
theorem continuous_holomorphicDiscreteSeriesPSLStrongUnitary (hn : Even n) :
    Continuous (holomorphicDiscreteSeriesPSLStrongUnitary n hn) := by
  refine (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
  convert continuous_holomorphicDiscreteSeriesStrongUnitary n using 1
  ext g u
  simp

/-- For even {lean}`n`, every orbit $`g \mapsto \pi_n(g) u` of $`\operatorname{PSL}(2, \mathbb{R})`
is continuous. -/
theorem continuous_holomorphicDiscreteSeriesPSL_apply (hn : Even n) (u : discreteSeriesSpace n) :
    Continuous fun g : PSL(2, ℝ) ↦ holomorphicDiscreteSeriesPSL n hn g u := by
  simpa using
    (StrongUnitary.continuous_iff_forall_continuous.1
      (continuous_holomorphicDiscreteSeriesPSLStrongUnitary hn)) u

end TauCeti
