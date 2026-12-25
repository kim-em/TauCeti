/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.Topology.Algebra.Group.Filtration.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper filtration of the absolute Galois group as a group filtration

For a nonarchimedean local field $`K`, the absolute upper ramification groups
{name}`TauCeti.localAbsoluteUpperRamificationGroup` of $`K` at $`v` are defined for $`v` in
$`\operatorname{RamificationIndexDomain} = [-1, \infty)`. This file packages them as a real-indexed
{name}`TauCeti.GroupFiltration` $`F_K` of $`\operatorname{absoluteGaloisGroup}(K)`, whose step at
$`u` is $`G_K(u)` for $`u \ge -1` and the whole group $`G_K` for $`u < -1`. The steps are closed and
normal, and they decrease, so every construction for filtered groups applies: quotient filtrations,
Herbrand functions $`\psi_H` of subgroups $`H` read through the indices $`[G_K : G_K(t)\cdot H]`,
and filtered isomorphisms.

The special values of the absolute upper filtration become statements about $`F_K`: it is the whole
group up to $`-1`, its step at $`0` is the inertia subgroup, its right limit at $`0` is the wild
inertia subgroup, and it is separated.

For a normal intermediate field $`M` of {name}`AlgebraicClosure` $`K` over $`K`, the quotient
filtration of $`F_K` on the quotient of $`G_K` by {name}`IntermediateField.fixingSubgroup` of $`M`
is carried by the identification of this quotient with $`\operatorname{Gal}(M/K)`,
{name}`TauCeti.absoluteGaloisGroupQuotientEquivOfEq`, onto the upper filtration of
$`\operatorname{Gal}(M/K)`: the inverse limit of the upper ramification groups of the finite Galois
subextensions of $`M/K`. When $`M/K` is finite Galois, with any compatible local-field structure on
$`M`, it is carried onto {name}`TauCeti.LocalFieldsRamification.upperRamificationGroup` for $`M/K`.
Every quotient filtration is the whole quotient up to $`-1`, and when the subgroup contains the
inertia subgroup, as the fixing subgroup of an unramified $`M` does, every step of index $`u \ge 0`
is trivial.

The quotient statements are made for a subgroup $`H` of $`\operatorname{absoluteGaloisGroup}(K)`
together with a proof of $`H = \operatorname{fixingSubgroup}(M)`, as for
{name}`TauCeti.absoluteGaloisGroupQuotientEquivOfEq`: the fixing subgroup itself is a subgroup of
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)`, whose instances are not those of
$`\operatorname{absoluteGaloisGroup}(K)` up to instance search.

## Main definitions

* {forward}`TauCeti.localAbsoluteUpperFiltration` $`K`: the upper filtration $`F_K` of
  $`\operatorname{absoluteGaloisGroup}(K)`.

## Main results

* {forward}`TauCeti.localAbsoluteUpperFiltration_coe`,
  {forward}`TauCeti.localAbsoluteUpperFiltration_eq_top_of_le_neg_one`: the steps of $`F_K`.
* {forward}`TauCeti.localAbsoluteUpperFiltration_zero`,
  {forward}`TauCeti.upperLimit_localAbsoluteUpperFiltration_zero`: the step at $`0` is inertia and
  the right limit at $`0` is wild inertia.
* {forward}`TauCeti.iInf_localAbsoluteUpperFiltration`: $`F_K` is separated.
* {forward}`TauCeti.map_quotient_localAbsoluteUpperFiltration`,
  {forward}`TauCeti.map_quotient_localAbsoluteUpperFiltration_of_finite`: the quotient filtration on
  $`G_K / \operatorname{fixingSubgroup}(M)`, identified with $`\operatorname{Gal}(M/K)` by an
  isomorphism of topological groups is the upper filtration of $`\operatorname{Gal}(M/K)`.
* {forward}`TauCeti.quotient_localAbsoluteUpperFiltration_eq_top_of_le_neg_one`,
  {forward}`TauCeti.quotient_localAbsoluteUpperFiltration_eq_bot`: every quotient filtration is
  everything up to $`-1`, and a quotient by a subgroup containing inertia is trivial from index $`0`
  on.

## References

* J.-P. Serre, _Local Fields_, GTM 67, Chapter IV, §3.
* S.-H. Hyeon, _The m-step solvable anabelian geometry of mixed-characteristic local fields_,
  J. London Math. Soc. (2) *112* (2025), e70402, §2.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti

open LocalFieldsRamification

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- *The upper filtration $`F_K` of the absolute Galois group* of a nonarchimedean local field
{lean}`K`, as a {name}`GroupFiltration`: its step at $`u` is the absolute upper ramification group
$`G_K(u)` for $`u \ge -1`, and the whole group $`G_K = G_K(-1)` for $`u < -1`. -/
def localAbsoluteUpperFiltration : GroupFiltration (Field.absoluteGaloisGroup K) where
  toFun u := localAbsoluteUpperRamificationGroup K (Set.projIci (-1) u)
  antitone' _ _ h := localAbsoluteUpperRamificationGroup_antitone K (Set.monotone_projIci h)
  isClosed' _ := isClosed_localAbsoluteUpperRamificationGroup K _
  normal' _ := inferInstance

variable {K}

/-- *The steps of $`F_K` at indices $`v \ge -1`* are the absolute upper ramification groups. -/
@[simp]
theorem localAbsoluteUpperFiltration_coe (v : RamificationIndexDomain) :
    localAbsoluteUpperFiltration K v = localAbsoluteUpperRamificationGroup K v :=
  congrArg (localAbsoluteUpperRamificationGroup K) (Set.projIci_coe v)

/-- The step of $`F_K` at an index $`u \ge -1` is $`G_K(u)`. -/
theorem localAbsoluteUpperFiltration_of_neg_one_le {u : ℝ} (hu : -1 ≤ u) :
    localAbsoluteUpperFiltration K u = localAbsoluteUpperRamificationGroup K ⟨u, hu⟩ :=
  congrArg (localAbsoluteUpperRamificationGroup K) (Set.projIci_of_mem hu)

/-- *$`F_K` is the whole group up to $`-1`.* -/
theorem localAbsoluteUpperFiltration_eq_top_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
    localAbsoluteUpperFiltration K u = ⊤ := by
  rw [← localAbsoluteUpperRamificationGroup_neg_one K]
  exact congrArg (localAbsoluteUpperRamificationGroup K) (Set.projIci_of_le hu)

variable (K)

/-- *The step of $`F_K` at $`0` is the inertia subgroup.* -/
@[simp]
theorem localAbsoluteUpperFiltration_zero :
    localAbsoluteUpperFiltration K 0 = inertiaSubgroup K :=
  (localAbsoluteUpperFiltration_of_neg_one_le (by norm_num)).trans
    (localAbsoluteUpperRamificationGroup_zero K)

/-- *The right limit of $`F_K` at $`0` is the wild inertia subgroup*: the closure of the union of
the steps $`G_K(u)`, $`u > 0`, is $`P_K`. -/
@[simp]
theorem upperLimit_localAbsoluteUpperFiltration_zero :
    (localAbsoluteUpperFiltration K).upperLimit 0 = wildInertiaSubgroup K := by
  refine SetLike.coe_injective ?_
  rw [GroupFiltration.coe_upperLimit,
    ← closure_biUnion_pos_localAbsoluteUpperRamificationGroup K]
  congr 1
  ext σ
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨u, hu, hσ⟩
    have hu' : -1 ≤ u := by linarith
    rw [localAbsoluteUpperFiltration_of_neg_one_le hu'] at hσ
    exact ⟨⟨u, hu'⟩, hu, hσ⟩
  · rintro ⟨v, hv, hσ⟩
    exact ⟨v, hv, by rwa [localAbsoluteUpperFiltration_coe]⟩

/-- *$`F_K` is separated*: the intersection of all of its steps is trivial. -/
@[simp]
theorem iInf_localAbsoluteUpperFiltration :
    ⨅ u : ℝ, localAbsoluteUpperFiltration K u = ⊥ := by
  rw [eq_bot_iff, ← iInf_localAbsoluteUpperRamificationGroup K]
  exact le_iInf fun v ↦ (iInf_le _ (v : ℝ)).trans (localAbsoluteUpperFiltration_coe v).le

/-! ### Quotient filtrations on Galois groups of normal subextensions -/

variable {K} {H : Subgroup (Field.absoluteGaloisGroup K)} [H.Normal]
  [IsClosed (H : Set (Field.absoluteGaloisGroup K))]

/-- *The quotient of $`F_K` on $`\operatorname{Gal}(M/K)` is its upper filtration.* For a normal
intermediate field {lean}`M` of {name}`AlgebraicClosure` $`K` over $`K`, possibly infinite, and
{lean}`H = M.fixingSubgroup`, the identification $`G_K / H \simeq_{t*} \operatorname{Gal}(M/K)`
carries the step of index $`v \ge -1` of the quotient filtration onto the inverse limit of the upper
ramification groups $`\operatorname{Gal}(N/K)^v` over the finite Galois subextensions $`N` of
$`M/K`. -/
theorem map_quotient_localAbsoluteUpperFiltration {M : IntermediateField K (AlgebraicClosure K)}
    [Normal K M] (hH : H = M.fixingSubgroup) (v : RamificationIndexDomain) :
    ((localAbsoluteUpperFiltration K).quotient H v).map
        (absoluteGaloisGroupQuotientEquivOfEq hH).toMulEquiv.toMonoidHom =
      ⨅ N : FiniteGaloisIntermediateField K M,
        (finiteGaloisUpperRamificationGroup K M N v).comap (AlgEquiv.restrictNormalHom N) := by
  refine ((localAbsoluteUpperFiltration K).map_quotient_eq_map _ (AlgEquiv.restrictNormalHom M)
    (fun σ ↦ absoluteGaloisGroupQuotientEquivOfEq_mk hH σ) v).trans ?_
  rw [localAbsoluteUpperFiltration_coe]
  exact map_restrictNormalHom_localAbsoluteUpperRamificationGroup_eq_iInf M v

/-- *The quotient of $`F_K` on a finite Galois level is its upper filtration.* For a finite Galois
intermediate field {lean}`M` of {name}`AlgebraicClosure` $`K` over $`K` with a compatible
local-field structure, and {lean}`H = M.fixingSubgroup`, the identification
$`G_K / H \simeq_{t*} \operatorname{Gal}(M/K)` carries the step of index $`v \ge -1` of the quotient
filtration onto $`\operatorname{Gal}(M/K)^v`. -/
theorem map_quotient_localAbsoluteUpperFiltration_of_finite
    {M : IntermediateField K (AlgebraicClosure K)} [Module.Finite K M] [IsGalois K M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension K M]
    (hH : H = M.fixingSubgroup) (v : RamificationIndexDomain) :
    ((localAbsoluteUpperFiltration K).quotient H v).map
        (absoluteGaloisGroupQuotientEquivOfEq hH).toMulEquiv.toMonoidHom =
      upperRamificationGroup K M v := by
  refine ((localAbsoluteUpperFiltration K).map_quotient_eq_map _ (AlgEquiv.restrictNormalHom M)
    (fun σ ↦ absoluteGaloisGroupQuotientEquivOfEq_mk hH σ) v).trans ?_
  rw [localAbsoluteUpperFiltration_coe]
  exact map_restrictNormalHom_localAbsoluteUpperRamificationGroup M v

/-- *Quotients of $`F_K` are everything up to $`-1`*: every step of index $`u \le -1` of the
quotient filtration on $`G_K / H` is the whole quotient. -/
theorem quotient_localAbsoluteUpperFiltration_eq_top_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
    (localAbsoluteUpperFiltration K).quotient H u = ⊤ := by
  rw [GroupFiltration.quotient_apply, localAbsoluteUpperFiltration_eq_top_of_le_neg_one hu]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)

/-- *Unramified quotients of $`F_K` are trivial from index $`0` on.* If {lean}`H` contains the
inertia subgroup, as {name}`IntermediateField.fixingSubgroup` of $`M` does for $`M` in the maximal
unramified extension of {lean}`K`, then every step of index $`u \ge 0` of the quotient filtration on
$`G_K / H` is trivial.
-/
theorem quotient_localAbsoluteUpperFiltration_eq_bot (hH : inertiaSubgroup K ≤ H) {u : ℝ}
    (hu : 0 ≤ u) : (localAbsoluteUpperFiltration K).quotient H u = ⊥ := by
  rw [GroupFiltration.quotient_eq_bot_iff]
  exact ((localAbsoluteUpperFiltration K).antitone hu).trans
    ((localAbsoluteUpperFiltration_zero K).trans_le hH)

end TauCeti
