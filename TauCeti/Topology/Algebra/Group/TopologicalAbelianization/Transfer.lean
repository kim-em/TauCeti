/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
public import TauCeti.Topology.Algebra.Group.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuous transfer between topological abelianizations

Let $`H` be an open subgroup of finite index of a topological group $`G`. Mathlib's
{name}`MonoidHom.transfer` of the projection $`H \to H^{ab}` onto the topological abelianization
$`H^{ab} = H / \operatorname{closure}([H, H])` is continuous ({name}`TauCeti.continuous_transfer`).
Its target is a commutative group in which points are closed, so it kills the closure of the
commutator subgroup of $`G` and descends to a continuous homomorphism

$$`\operatorname{TopologicalAbelianization.transfer}\ H\ hH : G^{ab} \to_{t*} H^{ab}.`

This is the *transfer (Verlagerung)* of profinite group theory, the topological counterpart of
{name (scope := "TauCeti.GroupTheory.Abelianization.Transfer")}`Group.Abelianization.transfer`; in a
compact group every open subgroup has finite index. In local class field theory, for a finite
extension $`L/K` the transfer from the abelianized absolute Galois group of $`K` to that of $`L`
corresponds under reciprocity to the inclusion $`K^x \subseteq L^x`.

The transfer is natural for topological group isomorphisms
({forward (full := TopologicalAbelianization.transfer_topologicalAbelianizationCongr)}`transfer_topologicalAbelianizationCongr`),
transitive in towers $`K \le H \le G`
({forward (full := TopologicalAbelianization.map_transfer_transfer)}`map_transfer_transfer`), the
identity for $`H = G` ({forward (full := TopologicalAbelianization.transfer_top)}`transfer_top`),
and followed by the map induced by the inclusion $`H \le G` it is the $`[G : H]`-th power map
({forward (full := TopologicalAbelianization.map_subtype_transfer)}`map_subtype_transfer`). For $`G`
commutative it is $`x \mapsto x^{[G : H]}` read in $`H`
({forward (full := TopologicalAbelianization.transfer_mk_of_isMulCommutative)}`transfer_mk_of_isMulCommutative`).
For $`H` normal its image is fixed by the conjugation action of $`G / H` on $`H^{ab}`
({forward (full := TopologicalAbelianization.smul_transfer)}`smul_transfer`), and on the class of an
element of $`H` it is the norm of that action
({forward (full := TopologicalAbelianization.transfer_mk_of_mem)}`transfer_mk_of_mem`).

## Main definitions

* {forward}`TopologicalAbelianization.transfer` applied to $`H` and hH: the continuous transfer
  $`G^{ab} \to_{t*} H^{ab}` to an open subgroup $`H` of finite index.

## Main results

* {forward}`TopologicalAbelianization.transfer_mk`,
  {forward}`TopologicalAbelianization.transfer_comp_mk'`: on the class of $`g : G`, the transfer is
  Mathlib's {name}`MonoidHom.transfer` of the projection $`H \to H^{ab}`.
* {forward}`TopologicalAbelianization.lift_transfer_mk`: the transfer of a continuous homomorphism
  from $`H` to a commutative $`T_1` group factors through
  {forward}`TopologicalAbelianization.transfer` applied to $`H` and hH.
* {forward}`TopologicalAbelianization.transfer_topologicalAbelianizationCongr`: naturality for an
  isomorphism $`G \simeq_{t*} G'` of topological groups carrying $`H` onto $`H'`.
* {forward}`TopologicalAbelianization.map_transfer_transfer`: transitivity for $`K \le H \le G`.
* {forward}`TopologicalAbelianization.transfer_top`,
  {forward}`TopologicalAbelianization.map_subtype_transfer`,
  {forward}`TopologicalAbelianization.transfer_mk_of_isMulCommutative`: the transfer to $`G` itself,
  the transfer followed by the inclusion, and the transfer of a commutative group.
* {forward}`TopologicalAbelianization.smul_transfer`,
  {forward}`TopologicalAbelianization.transfer_mk_of_mem`: for normal $`H`, the image of the
  transfer lies in the invariants of $`G / H` acting on $`H^{ab}` by conjugation, and on $`H` the
  transfer is the norm of this action.

For normal $`H`, invariance of the image comes from {name}`MonoidHom.apply_transfer_eq_self_of_conj`
and the norm formula from {name}`MonoidHom.transfer_apply_of_mem`; compare the pro-$`p` transfer
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Transfer.Basic")}`TauCeti.abelianizationProPTransfer`
to the maximal pro-$`p` quotient, whose
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Transfer.Basic")}`TauCeti.smul_abelianizationProPTransfer`
and
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Transfer.Basic")}`TauCeti.abelianizationProPTransfer_apply_of_mem`
are the analogous statements.

## References

* J.-P. Serre, _Local Fields_, Chapter VII, §8 (the transfer) and Chapter XI, §3 (the transfer
  and reciprocity).
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.5.9).
-/

public section

namespace TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Transfer

variable (H : Subgroup G) [H.FiniteIndex] (hH : IsOpen (H : Set G))

/-- The *continuous transfer* from $`G^{ab}` to $`H^{ab}` between topological abelianizations, for
an open subgroup {lean}`H` of finite index in {lean}`G`: Mathlib's {name}`MonoidHom.transfer` of the
projection $`H \to H^{ab}`, which is continuous and hence kills the closure of the commutator
subgroup of {lean}`G`. -/
noncomputable def transfer : TopologicalAbelianization G →ₜ* TopologicalAbelianization H :=
  lift ⟨MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure),
    TauCeti.continuous_transfer hH QuotientGroup.continuous_mk⟩

/-- On the class of $`g : G`, the continuous transfer is Mathlib's {name}`MonoidHom.transfer` of the
projection $`H \to H^{ab}`. -/
theorem transfer_mk (g : G) :
    transfer H hH (g : TopologicalAbelianization G) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure) g :=
  lift_mk _ g

/-- The continuous transfer after the projection $`G \to G^{ab}` is Mathlib's
{name}`MonoidHom.transfer` of the projection $`H \to H^{ab}`. -/
theorem transfer_comp_mk' :
    (transfer H hH : TopologicalAbelianization G →* TopologicalAbelianization H).comp
        (QuotientGroup.mk' (commutator G).topologicalClosure : G →* TopologicalAbelianization G) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure) :=
  MonoidHom.ext (transfer_mk H hH)

/-- *The transfer of a continuous homomorphism factors through the continuous transfer.* For a
continuous homomorphism {lean}`ϕ` from {lean}`H` to a commutative $`T_1` group, Mathlib's transfer
of {lean}`ϕ` is the continuous transfer followed by the homomorphism from $`H^{ab}` to $`A` induced
by {lean}`ϕ`. -/
theorem lift_transfer_mk {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (ϕ : H →ₜ* A) (g : G) :
    lift ϕ (transfer H hH (g : TopologicalAbelianization G)) =
      MonoidHom.transfer (ϕ : H →* A) g := by
  rw [transfer_mk, ← coe_lift_comp_mk' ϕ, MonoidHom.transfer_comp, MonoidHom.comp_apply,
    MonoidHom.coe_ofClass]

/-- *Naturality of the transfer.* A topological group isomorphism {lean}`e : G ≃ₜ* G'` carrying
{lean}`H` onto {lean}`H'` intertwines the transfers to {lean}`H` and to {lean}`H'`:
$`\operatorname{Ver}_{G',H'} \circ e^{ab} = (e|_H)^{ab} \circ \operatorname{Ver}_{G,H}`. -/
theorem transfer_topologicalAbelianizationCongr {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (e : G ≃ₜ* G') {H' : Subgroup G'} [H'.FiniteIndex]
    (hH' : IsOpen (H' : Set G'))
    (he : H.map e.toMulEquiv.toMonoidHom = H') (x : TopologicalAbelianization G) :
    transfer H' hH' (e.topologicalAbelianizationCongr x) =
      (e.ofSubgroups H H' he).topologicalAbelianizationCongr (transfer H hH x) := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  let ψ : H →* TopologicalAbelianization H' :=
    ((e.ofSubgroups H H' he).topologicalAbelianizationCongr : _ →* _).comp
      (QuotientGroup.mk' (commutator H).topologicalClosure)
  have key := MonoidHom.transfer_apply_of_mulEquiv ψ e.toMulEquiv he
    (QuotientGroup.mk' (commutator H').topologicalClosure) (fun h ↦ ?_) g
  · rw [MonoidHom.transfer_comp] at key
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, transfer_mk, transfer_mk]
    exact key
  · simp only [ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [MonoidHom.coe_ofClass, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
    exact congrArg _ (Subtype.ext (ContinuousMulEquiv.coe_ofSubgroups_apply e he h).symm)

/-- The transfer to the improper subgroup $`\top \le G` is the isomorphism
$`G^{ab} \simeq_{t*} (\top)^{ab}` induced by {lean}`G ≃ₜ* (⊤ : Subgroup G)`. -/
@[simp]
theorem transfer_top (x : TopologicalAbelianization G) :
    transfer (⊤ : Subgroup G) isOpen_univ x =
      Subgroup.topContinuousMulEquiv.symm.topologicalAbelianizationCongr x := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [transfer_mk, MonoidHom.transfer_top, ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    QuotientGroup.mk'_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- *The transfer followed by the inclusion is a power.* The continuous transfer to {lean}`H`
followed by the map from $`H^{ab}` to $`G^{ab}` induced by the inclusion raises every element of
$`G^{ab}` to the $`[G : H]`-th power. -/
@[simp]
theorem map_subtype_transfer (x : TopologicalAbelianization G) :
    map H.subtype continuous_subtypeVal (transfer H hH x) = x ^ H.index := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [transfer_mk, ← MonoidHom.comp_apply, ← MonoidHom.transfer_comp,
    map_comp_mk' H.subtype continuous_subtypeVal, MonoidHom.transfer_comp_subtype,
    QuotientGroup.mk'_apply]

open scoped IsMulCommutative in
/-- *The transfer of a commutative group* sends the class of {lean}`g` to the class of
$`g^{[G : H]}`, an element of {lean}`H`. -/
theorem transfer_mk_of_isMulCommutative [IsMulCommutative G] (g : G) :
    transfer H hH (g : TopologicalAbelianization G) =
      ((⟨g ^ H.index, MonoidHom.transfer_eq_pow_aux g
        fun k g₀ _ ↦ inv_mul_cancel_comm g₀ (g ^ k)⟩ : H) : TopologicalAbelianization H) := by
  rw [transfer_mk]
  exact MonoidHom.transfer_eq_pow _ g fun k g₀ _ ↦ inv_mul_cancel_comm g₀ (g ^ k)

/-- *The image of the transfer is invariant.* For normal {lean}`H`, the conjugation action of
$`G / H` on $`H^{ab}` fixes every value of the transfer. -/
@[simp]
theorem smul_transfer [H.Normal] (q : G ⧸ H) (x : TopologicalAbelianization G) :
    q • transfer H hH x = transfer H hH x := by
  induction q using QuotientGroup.induction_on with | H a => ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [transfer_mk]
  exact MonoidHom.apply_transfer_eq_self_of_conj _ a
    (MulDistribMulAction.toMonoidHom (TopologicalAbelianization H) (a : G ⧸ H))
    (fun h ↦ mk_smul_mk H a h) g

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- *On a normal subgroup the transfer is the norm.* For normal {lean}`H` and $`h \in H`, the
transfer of the class of {lean}`h` is the product of the conjugates $`q \cdot [h]` over
$`q \in G / H`. -/
theorem transfer_mk_of_mem [H.Normal] (h : H) :
    transfer H hH ((h : G) : TopologicalAbelianization G) =
      ∏ q : G ⧸ H, q • (h : TopologicalAbelianization H) := by
  rw [transfer_mk, MonoidHom.transfer_apply_of_mem]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [QuotientGroup.mk'_apply, ← mk_smul_mk, QuotientGroup.out_eq']

end Transfer

/-- *Transitivity of the transfer.* For subgroups $`K \le H \le G` with {lean}`K` open of finite
index (so that {lean}`H` is open of finite index too), transferring from {lean}`G` to {lean}`H` and
then from {lean}`H` to {lean}`K.subgroupOf H` agrees, after the isomorphism
{lean}`K.subgroupOf H ≃* K`, with transferring directly from {lean}`G` to {lean}`K`. -/
theorem map_transfer_transfer {K H : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex]
    (hK : IsOpen (K : Set G)) (x : TopologicalAbelianization G) :
    haveI := Subgroup.finiteIndex_of_le hKH
    map (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
        (transfer (K.subgroupOf H) (hK.preimage continuous_subtypeVal)
          (transfer H (Subgroup.isOpen_mono hKH hK) x)) =
      transfer K hK x := by
  have := Subgroup.finiteIndex_of_le hKH
  induction x using QuotientGroup.induction_on with | H g => ?_
  have key := DFunLike.congr_fun
    (MonoidHom.transfer_transfer hKH (QuotientGroup.mk' (commutator K).topologicalClosure)) g
  rw [← map_comp_mk' (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _),
    MonoidHom.transfer_comp, MonoidHom.transfer_comp,
    ← transfer_comp_mk' (K.subgroupOf H) (hK.preimage continuous_subtypeVal),
    MonoidHom.transfer_comp] at key
  rw [transfer_mk, transfer_mk]
  exact key

end TopologicalAbelianization
