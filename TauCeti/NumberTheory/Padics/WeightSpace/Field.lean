/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.NumberTheory.Padics.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights with values in a normed field over $`\mathbb{Q}_p`

Put $`q = p` for odd $`p` and $`q = 4` for $`p = 2`, and
$`\Delta = (\mathbb{Z}/q\mathbb{Z})^\times`. For a complete ultrametric normed commutative
$`\mathbb{Z}_p`-algebra $`R`, {name}`TauCeti.weightSpaceEquiv` applied to $`p` and $`R` parametrises
the weights $`\kappa : \mathbb{Z}_p^x \to R^x` by their finite part $`\eta`, a monoid homomorphism
from $`\Delta` to $`R^\times` and their coordinate $`T_{\kappa}`, which ranges over the
topologically nilpotent elements of $`R`. This file reads that parametrisation over a complete
normed field $`K` over $`\mathbb{Q}_p`, such as $`\mathbb{C}_p` or a finite extension of
$`\mathbb{Q}_p`.

Over such a field the norm is multiplicative, so the topologically nilpotent elements are exactly
the elements of the open unit disc $`\|t\| < 1`. The weights with values in $`K` are therefore the
pairs of a character of $`\Delta` and a point of the open unit disc
({forward}`TauCeti.weightSpaceEquivBall` applied to $`p` and $`K`). The field $`K` need not carry a
$`\mathbb{Z}_p`-algebra instance: the one used to build the equivalence is the restriction of
scalars of its $`\mathbb{Q}_p`-algebra structure, and the equivalence is characterised by the finite
part and the coordinate alone ({forward}`TauCeti.weightSpaceEquivBall_apply`,
{forward}`TauCeti.WeightSpace.finiteChar_weightSpaceEquivBall_symm`,
{forward}`TauCeti.WeightSpace.coord_weightSpaceEquivBall_symm`).

The group $`\Delta` is finite abelian, and its section $`\omega : \Delta \to \mathbb{Z}_p^x` embeds
it into the roots of unity of $`\mathbb{Q}_p`, hence of any field $`K` over $`\mathbb{Q}_p`. So $`K`
has enough roots of unity for $`\Delta` (the instance
{name}`TauCeti.hasEnoughRootsOfUnity_exponent_zmodUnits`, next to $`\omega`), and the characters of
$`\Delta` with values in $`K^x` form a group isomorphic to $`\Delta` (Mathlib's
{name}`CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity`). The weights with values in $`K`, in
particular in $`\mathbb{C}_p`, are thus $`|\Delta|` copies of the open unit disc,
$`|\Delta| = \varphi(q)` being $`p - 1` for odd $`p` and $`2` for $`p = 2`
({forward}`TauCeti.nonempty_weightSpace_equiv_prod_ball`). This identification of sets is not
canonical, because the isomorphism between $`\Delta` and its character group is not; the analytic
structure on the space of weights is not constructed here.

## Main definitions

* {forward}`TauCeti.weightSpaceEquivBall` applied to $`p` and $`K`: for a complete normed field $`K`
  over $`\mathbb{Q}_p`, the parametrisation $`\kappa \mapsto (\eta, T_{\kappa})` of the weights with
  values in $`K` by the characters of $`\Delta` and the open unit disc of $`K`.

## Main results

* {forward}`TauCeti.nonempty_weightSpace_equiv_prod_ball`: over a complete normed field over
  $`\mathbb{Q}_p`, such as $`\mathbb{C}_p`, the weights are in bijection with $`\Delta` times the
  open unit disc.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Remark 3.47.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section Field

variable (p) (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- *The weights with values in a normed field over $`\mathbb{Q}_p`.* For a complete normed field
{lean}`K` over $`\mathbb{Q}_p`, such as $`\mathbb{C}_p`, a weight $`\kappa` is determined by its
finite part $`\eta = \kappa \circ \omega`, a monoid homomorphism from
$`(\mathbb{Z}/q\mathbb{Z})^\times` to $`K^\times` and its coordinate
$`T_{\kappa} = \kappa(\gamma) - 1`, which lies in the open unit disc of {lean}`K`, and every such
pair arises. -/
noncomputable def weightSpaceEquivBall :
    WeightSpace p K ≃ ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1 :=
  letI : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  haveI := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  (weightSpaceEquiv p K).trans <| .prodCongr (.refl _) <| .subtypeEquivRight fun _ ↦ by
    rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, mem_ball_zero_iff]

variable {p K}

@[simp]
theorem weightSpaceEquivBall_apply (κ : WeightSpace p K) :
    weightSpaceEquivBall p K κ = (κ.finiteChar, ⟨κ.coord,
      mem_ball_zero_iff.2 κ.norm_coord_lt_one_of_normedAlgebra⟩) := by
  simp [weightSpaceEquivBall, Subtype.ext_iff]

@[simp]
theorem WeightSpace.finiteChar_weightSpaceEquivBall_symm
    (ηt : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1) :
    ((weightSpaceEquivBall p K).symm ηt).finiteChar = ηt.1 := by
  have h := congrArg Prod.fst ((weightSpaceEquivBall p K).apply_symm_apply ηt)
  rwa [weightSpaceEquivBall_apply] at h

@[simp]
theorem WeightSpace.coord_weightSpaceEquivBall_symm
    (ηt : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Kˣ) × Metric.ball (0 : K) 1) :
    ((weightSpaceEquivBall p K).symm ηt).coord = ηt.2 := by
  have h := congrArg (fun ηt ↦ (ηt.2 : K)) ((weightSpaceEquivBall p K).apply_symm_apply ηt)
  rwa [weightSpaceEquivBall_apply] at h

variable (p K) in
/-- *The weights with values in $`\mathbb{C}_p` are $`|\Delta|` copies of the open unit disc.* For a
complete normed field {lean}`K` over $`\mathbb{Q}_p`, such as $`\mathbb{C}_p`, the weights with
values in {lean}`K` are in bijection with
$`(\mathbb{Z}/q\mathbb{Z})^\times \times \{t \in K : \|t\| < 1\}`. The bijection is not canonical:
it composes {lean}`TauCeti.weightSpaceEquivBall p K` with a choice of isomorphism between
$`(\mathbb{Z}/q\mathbb{Z})^\times` and its group of $`K^x`-valued characters. -/
theorem nonempty_weightSpace_equiv_prod_ball :
    Nonempty (WeightSpace p K ≃ (ZMod (p ^ padicUnitsDepth p))ˣ × Metric.ball (0 : K) 1) := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (ZMod (p ^ padicUnitsDepth p))ˣ K
  exact ⟨(weightSpaceEquivBall p K).trans (.prodCongr e.toEquiv (.refl _))⟩

/-- The weights with values in `ℂ_p` are `|Δ|` copies of the open unit disc of `ℂ_p`. -/
example : Nonempty (WeightSpace p ℂ_[p] ≃
    (ZMod (p ^ padicUnitsDepth p))ˣ × Metric.ball (0 : ℂ_[p]) 1) :=
  nonempty_weightSpace_equiv_prod_ball p ℂ_[p]

end Field

end TauCeti
