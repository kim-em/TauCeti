/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chevalley commutator formula on the points of a Chevalley datum

For a Chevalley datum $`D` and a commutative ring $`A`, the root subgroups $`x_{\alpha}` of
the group of points $`D(A)`
({name (full := TauCeti.DynkinType.ChevalleyDatum.points)}`ChevalleyDatum.points`) satisfy
Chevalley's commutator formula

```
⁅x_α(u), x_β(v)⁆ = x_α(u) x_β(v) x_α(u)⁻¹ x_β(v)⁻¹ = ∏ x_{iα+jβ}(c_{ij} uⁱ vʲ),
```

the product over the roots $`i\alpha + j\beta` with $`i, j > 0` in increasing $`i + j`. This file
records it on the points of $`D`, with the coefficients given by the structure constants
$`N_{\alpha,\beta}` of the pinned Chevalley system, whenever at most two roots $`i\alpha + j\beta`
occur:

* if $`\alpha + \beta` is neither a root nor zero, $`x_{\alpha}(u)` and $`x_{\beta}(v)` commute;
* if $`\alpha + \beta` is a root but $`2\alpha + \beta` and $`\alpha + 2\beta` are not,
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v)`;
* if $`\alpha + \beta` and $`2\alpha + \beta` are roots but $`3\alpha + \beta` and
  $`\alpha + 2\beta` are not,
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v) \, x_{2\alpha+\beta}(M_{\alpha,\beta,2} u^2 v)`
  with $`M_{\alpha,\beta,2} = N_{\alpha,\beta} N_{\alpha,\alpha+\beta} / 2`, an exact division;
* if $`\alpha + \beta` and $`\alpha + 2\beta` are roots but $`2\alpha + \beta` and
  $`\alpha + 3\beta` are not,
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v) \, x_{\alpha+2\beta}(-M_{\beta,\alpha,2} u v^2)`.

These cover all pairs of roots $`\alpha \ne -\beta` in the types $`A`, $`B`, $`C`, $`D`, $`E` and
$`F_4`; the remaining pairs of type $`G_2` are in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.G2`. The formulas hold over
every commutative ring, including rings of characteristic two and three. The first three are the
identities {name}`TauCeti.DynkinType.commute_chevalleyRootSubgroup`,
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_root_eq_add` and
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add` on
the lattice of $`D`, written in its weight basis. The fourth is the third with the roles of
$`\alpha` and $`\beta` exchanged; its coefficient of $`x_{\alpha+2\beta}` is
$`c_{12} = -M_{\beta,\alpha,2}`, with the sign fixed by the convention
$`[x, y] = x y x^{-1} y^{-1}`.

## Main results

* {forward}`TauCeti.DynkinType.ChevalleyDatum.commute_rootSubgroup`: root subgroups of roots whose
  sum is neither a root nor zero commute.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.pairwise_commute_rootSubgroupPoints_of_degree_pos`:
  root subgroups of roots of positive degree, no two of which add up to a root, commute pairwise.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commute_rootSubgroup_of_root_eq_add`: $`x_{\alpha}`
  and $`x_{\gamma}` commute when $`\gamma = \alpha + \beta` is a root and $`\alpha + \gamma` is not.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_root_eq_add`: the
  one-factor commutator formula.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.rootSubgroup_mul_rootSubgroup_of_root_eq_add`: the
  one-factor commutator formula in the form
  $`x_{\alpha}(u) \cdot x_{\beta}(v) = x_{\gamma}(N(u, v)) \cdot (x_{\beta}(v) \cdot x_{\alpha}(u))`.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add`:
  the two-factor commutator formula along the root string $`\beta`, $`\alpha + \beta`,
  $`2\alpha + \beta`.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_root_eq_add_two_nsmul`:
  the two-factor commutator formula along the root string $`\alpha`, $`\alpha + \beta`,
  $`\alpha + 2\beta`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
-/

public section

open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {α β γ δ : Fin t.numRoots}

/-- *Root subgroups commute when the roots do not sum to a root.* If $`\alpha + \beta` is neither a
root nor zero, then $`x_{\alpha}(u)` and $`x_{\beta}(v)` commute in the points of {name}`D` over
every commutative ring. -/
theorem commute_rootSubgroup
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (h₀ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0)
    (A : Type v) [CommRing A] (u v : A) :
    Commute (D.rootSubgroupPoints α A (Multiplicative.ofAdd u))
      (D.rootSubgroupPoints β A (Multiplicative.ofAdd v)) := by
  refine Commute.of_map (D.points A).subtype_injective ?_
  simp only [Subgroup.coe_subtype, coe_rootSubgroupPoints]
  exact (commute_chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator h h₀ (CommAlgCat.of ℤ A) u v).map _

/-- *A root subgroup commutes with the root subgroup of a root sum that ends its string.* If
$`\gamma = \alpha + \beta` is a root and $`\alpha + \gamma` is not, then $`x_{\alpha}(u)` and
$`x_{\gamma}(v)` commute in the points of {name}`D` over every commutative ring. -/
theorem commute_rootSubgroup_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : Type v) [CommRing A] (u v : A) :
    Commute (D.rootSubgroupPoints α A (Multiplicative.ofAdd u))
      (D.rootSubgroupPoints γ A (Multiplicative.ofAdd v)) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  refine D.commute_rootSubgroup hα (fun hz => ?_) A u v
  have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
  have hcoeff := (LinearIndependent.pair_iff.mp hli) (2 : ℤ) 1
    (by simpa only [hγ, two_smul, one_smul, add_assoc] using hz)
  norm_num at hcoeff

/-- Root subgroups at roots of positive degree, no two of which add up to a root, commute
pairwise. -/
theorem pairwise_commute_rootSubgroupPoints_of_degree_pos {S : Set (Fin t.numRoots)}
    (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hdegree : ∀ γ ∈ S, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hsum : S.Pairwise fun β γ => (t.simplyConnectedRootDatum ht).root β +
      (t.simplyConnectedRootDatum ht).root γ ∉ Set.range (t.simplyConnectedRootDatum ht).root)
    {A : Type v} [CommRing A] :
    S.Pairwise fun β γ => ∀ u v : Multiplicative A,
      Commute (D.rootSubgroupPoints β A u) (D.rootSubgroupPoints γ A v) := by
  intro β hβ γ hγ hne u v
  refine D.commute_rootSubgroup (hsum hβ hγ hne) (fun h₀ => ?_) A u.toAdd v.toAdd
  have h := add_pos (hdegree β hβ) (hdegree γ hγ)
  rw [← map_add, h₀, map_zero] at h
  exact lt_irrefl _ h

/-- *The one-factor Chevalley commutator formula.* If $`\gamma = \alpha + \beta` is a root while
$`2\alpha + \beta` and $`\alpha + 2\beta` are not, then
$`[x_{\alpha}(u), x_{\beta}(v)] = x_{\gamma}(N_{\alpha,\beta} u v)` in the points of {name}`D` over
every commutative ring. -/
theorem commutatorElement_rootSubgroup_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  rw [← map_commutatorElement, commutatorElement_chevalleyRootSubgroup_of_root_eq_add
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator hγ hα hβ (CommAlgCat.of ℤ A) u v]

/-- *The commutator formula as a commutation rule.* If $`\gamma = \alpha + \beta` is a root while
$`2\alpha + \beta` and $`\alpha + 2\beta` are not, then
$`x_{\alpha}(u) \cdot x_{\beta}(v) = x_{\gamma}(N_{\alpha,\beta}(u, v)) \cdot (x_{\beta}(v) \cdot x_{\alpha}(u))`
in the points of {name}`D` over every commutative ring. -/
theorem rootSubgroup_mul_rootSubgroup_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : Type v) [CommRing A] (u v : A) :
    D.rootSubgroupPoints α A (Multiplicative.ofAdd u) *
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v) =
      D.rootSubgroupPoints γ A
          (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        (D.rootSubgroupPoints β A (Multiplicative.ofAdd v) *
          D.rootSubgroupPoints α A (Multiplicative.ofAdd u)) := by
  rw [← D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ A u v, commutatorElement_def]
  group

/-- *The two-factor Chevalley commutator formula.* If $`\gamma = \alpha + \beta` and
$`\delta = 2\alpha + \beta` are roots while $`3\alpha + \beta` and $`\alpha + 2\beta` are not, then
in the points of {name}`D` over every commutative ring

```
⁅x_α(u), x_β(v)⁆ = x_γ(N_{α,β} u v) x_δ(M u² v),    M = N_{α,β} N_{α,γ} / 2,
```

where $`M` is the integer with $`(ad e_{\alpha})^2 e_{\beta} / 2 = M e_{\delta}`; the division is
exact. -/
theorem commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : 3 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        D.rootSubgroupPoints δ A
          (Multiplicative.ofAdd
            (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
              (u ^ 2 * v))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  have hδ' : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ := by
    rw [hδ, hγ]; module
  have hαδ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root δ =
      3 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β := by
    rw [hδ]; module
  have hβγ : (t.simplyConnectedRootDatum ht).root β + (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β := by
    rw [hγ]; module
  rw [← map_commutatorElement, ← map_mul,
    commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator hγ hδ'
      (hαδ ▸ hα) (hβγ ▸ hβ) (CommAlgCat.of ℤ A) u v]

/-- *The two-factor Chevalley commutator formula, long root first.* If $`\gamma = \alpha + \beta`
and $`\delta = \alpha + 2\beta` are roots while $`2\alpha + \beta` and $`\alpha + 3\beta` are not,
then in the points of {name}`D` over every commutative ring

```
⁅x_α(u), x_β(v)⁆ = x_γ(N_{α,β} u v) x_δ(-M u v²),    M = N_{β,α} N_{β,γ} / 2,
```

where $`M` is the integer with $`(ad e_{\beta})^2 e_{\alpha} / 2 = M e_{\delta}`; the division is
exact. This is {name}`commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add` with the roles of
{lean}`α` and {lean}`β` exchanged: the coefficient of $`x_{\delta}` is
$`c_{12} = -M_{\beta,\alpha,2}`. -/
theorem commutatorElement_rootSubgroup_of_root_eq_add_two_nsmul
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β)
    (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 3 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        D.rootSubgroupPoints δ A
          (Multiplicative.ofAdd
            ((-(t.structureConstant ht β α * t.structureConstant ht β γ / 2) : ℤ) *
              (u * v ^ 2))) := by
  let P := t.simplyConnectedRootDatum ht
  have := t.isReduced_simplyConnectedRootDatum ht
  -- `x_α` commutes with `x_γ` and `x_δ`: `α + γ = 2α + β` and `α + δ = 2γ` are not roots.
  have hαγ (s w : Multiplicative A) :
      Commute (D.rootSubgroupPoints α A s) (D.rootSubgroupPoints γ A w) :=
    D.commute_rootSubgroup_of_root_eq_add hγ (by rwa [hγ, ← add_assoc, ← two_nsmul]) A
      s.toAdd w.toAdd
  have hαδ (s w : Multiplicative A) :
      Commute (D.rootSubgroupPoints α A s) (D.rootSubgroupPoints δ A w) := by
    obtain ⟨hsum, hzero⟩ :=
      P.root_add_root_notMem_range_root_and_ne_zero_of_root_eq_add_of_root_eq_add
        (hγ.trans (add_comm _ _)) (by rw [hδ, hγ]; module)
    exact D.commute_rootSubgroup hsum hzero A s.toAdd w.toAdd
  -- Conjugating the formula with `β` first, at the parameter `-u`, by `x_α(u)` fixes both factors.
  have hconj : ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
      D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints α A (Multiplicative.ofAdd u) *
        ⁅D.rootSubgroupPoints β A (Multiplicative.ofAdd v),
          D.rootSubgroupPoints α A (Multiplicative.ofAdd (-u))⁆ *
        (D.rootSubgroupPoints α A (Multiplicative.ofAdd u))⁻¹ := by
    simp only [commutatorElement_def, ofAdd_neg, map_inv, inv_inv]
    group
  have hc : (t.structureConstant ht β α : A) * (v * -u) =
      (t.structureConstant ht α β : A) * (u * v) := by
    rw [structureConstant_skew (ht := ht) α β, Int.cast_neg]
    ring
  have hd : ((t.structureConstant ht β α * t.structureConstant ht β γ / 2 : ℤ) : A) *
      (v ^ 2 * -u) =
      ((-(t.structureConstant ht β α * t.structureConstant ht β γ / 2) : ℤ) : A) * (u * v ^ 2) := by
    push_cast
    ring
  rw [hconj, D.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add (α := β) (β := α)
    (hγ.trans (add_comm _ _)) (hδ.trans (add_comm _ _)) (by rwa [add_comm])
    (by rwa [add_comm]) A v (-u), ((hαγ _ _).mul_right (hαδ _ _)).eq,
    mul_inv_cancel_right, hc, hd]

end TauCeti.DynkinType.ChevalleyDatum
