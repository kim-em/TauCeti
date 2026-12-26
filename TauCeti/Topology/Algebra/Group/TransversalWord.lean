/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the transversal word

For a subgroup $`U` of a group $`G` and a map $`t : G / U \to G`, the transversal word
$`\ell^t_u(\gamma) = t(u)^{-1} \cdot \gamma \cdot t(\gamma^{-1} \cdot u)` of {name}`TauCeti.lWord`
is a purely group-theoretic construction. If multiplication on $`G` is separately continuous and
$`U` is _open_, then $`\gamma \mapsto \mathcal{l}^t_u(\gamma)` is continuous
({forward}`TauCeti.continuous_lWord`). Openness of $`U` makes $`G / U` discrete, so
$`\gamma \mapsto \gamma^{-1} \cdot u`, and hence $`\gamma \mapsto t (\gamma^{-1} \cdot u)`, is
locally constant. On each such neighborhood the word has the form
$`\gamma \mapsto c_1 \cdot \gamma \cdot c_2` for fixed $`c_1` and $`c_2`, which is continuous by
separate continuity of multiplication. No continuity is required of $`t` itself. The variant
{forward}`TauCeti.continuous_lWord_inv_smul` lets the coset index itself be translated by a second
group variable, which is the shape the degree-two corestriction sum is indexed by.

The continuity results live here, separate from the group-theoretic transversal calculus in
{module}`TauCeti.GroupTheory.TransversalWord`.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (U : Subgroup G) (t : G ⧸ U → G)

private theorem continuous_lWord_mul [DiscreteTopology (G ⧸ U)] :
    Continuous (fun p : G × ((G ⧸ U) × (G ⧸ U)) =>
      (t p.2.1)⁻¹ * p.1 * t p.2.2) :=
  continuous_prod_of_discrete_right.mpr fun v => by
    simpa using (continuous_const_mul ((t v.1)⁻¹)).mul_const (t v.2)

/-- For an _open_ subgroup {lean}`U` the transversal word $`\gamma \mapsto \mathcal{l}^t_u(\gamma)`
is continuous, for any map {lean}`t` at all: the quotient $`G / U` is discrete, so
$`\gamma \mapsto t (\gamma^{-1} \cdot u)` is locally constant. -/
theorem continuous_lWord (hU : IsOpen (U : Set G)) (u : G ⧸ U) : Continuous (lWord U t u) := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  have h : lWord U t u = fun γ : G => (t u)⁻¹ * γ * t (γ⁻¹ • u) := funext (lWord_def U t u)
  rw [h]
  exact (continuous_lWord_mul U t).comp
    (continuous_id.prodMk
      (continuous_const.prodMk (U.continuous_inv_smul_const u)))

/-- For an _open_ subgroup {lean}`U` the transversal word is continuous jointly in its group
variable and in a coset index translated by a second group variable:
$`(\gamma, \eta) \mapsto \mathcal{l}^t_{\gamma^{-1} \cdot u}(\eta)`. Here both
$`\gamma \mapsto t (\gamma^{-1} \cdot u)` and
$`(\gamma, \eta) \mapsto t (\eta^{-1} \cdot \gamma^{-1} \cdot u)` are locally constant, again
because $`G / U` is discrete, so no continuity is required of {lean}`t` itself. -/
theorem continuous_lWord_inv_smul (hU : IsOpen (U : Set G)) (u : G ⧸ U) :
    Continuous fun q : G × G => lWord U t (q.1⁻¹ • u) q.2 := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  have h : (fun q : G × G => lWord U t (q.1⁻¹ • u) q.2) =
      fun q : G × G => (t (q.1⁻¹ • u))⁻¹ * q.2 * t (q.2⁻¹ • q.1⁻¹ • u) :=
    funext fun q => lWord_def U t _ _
  rw [h]
  have hfst : Continuous fun q : G × G => (q.1⁻¹ • u : G ⧸ U) :=
    (U.continuous_inv_smul_const u).comp continuous_fst
  have hsnd : Continuous fun q : G × G => (q.2⁻¹ • q.1⁻¹ • u : G ⧸ U) :=
    U.continuous_inv_smul.comp (continuous_snd.prodMk hfst)
  exact (continuous_lWord_mul U t).comp (continuous_snd.prodMk (hfst.prodMk hsnd))

end TauCeti
