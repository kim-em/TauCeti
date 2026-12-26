/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.Topology.FiberBundle.MapFiber
public import TauCeti.Topology.FiberBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Local triviality of reductions of structure group

Let $`e` be a trivialization of a map $`\operatorname{proj} : Z \to B` with model fibre a
topological group $`G`, equivariant for a right action of $`G` on $`Z` preserving
$`\operatorname{proj}`: $`e(z \cdot g) = (\operatorname{proj}(z), e(z)_2 \cdot g)` over the base set
of $`e`. Let $`H` be a subgroup of $`G` and $`S` a set of points of $`Z` that the right action
carries into itself by exactly the elements of $`H`: for $`p \in S`, $`p \cdot g \in S` if and only
if $`g \in H`. Such a set is a candidate reduction of the structure group to $`H`.

If on an open subset $`U` of the base set of $`e` the points $`e^{-1}(y, c(y))` lie in $`S` for a
continuous correction $`c : B \to G`, then $`S` is trivial over $`U` with fibre $`H`, equivariantly
for the right action of $`H`
({forward}`Bundle.Trivialization.exists_trivialization_of_continuousOn_symm_mem`): a point $`p` of
$`S` over $`y` goes to $`(y, c(y)^{-1} \cdot e(p)_2)`, and its second coordinate lies in $`H`.

This is the local step shared by reductions of the orthonormal frame bundle
({name (scope := "TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Basic")}`TauCeti.OrthonormalFrameBundle.exists_trivialization_of_continuousOn_smul_mem`)
and of principal bundles
({name (scope := "TauCeti.Topology.FiberBundle.Principal.Reduction")}`TauCeti.PrincipalBundle.exists_trivialization_of_continuousOn_section_mem`).

When such trivializations cover the base ({forward}`TauCeti.IsLocallyTrivialReduction`
$`\operatorname{proj}` $`H` $`S`), the fibres of $`S` over $`B` ({name}`TauCeti.MapFiber`) form a
fibre bundle with fibre $`H` ({forward}`TauCeti.IsLocallyTrivialReduction.fiberBundle`), and a
principal $`H`-bundle when the action of $`G` on $`Z` is an action preserving $`\operatorname{proj}`
({forward}`TauCeti.IsLocallyTrivialReduction.principalBundle`).

## Main definitions

* {forward}`TauCeti.reductionMulAction`: the right action of $`H` on a set $`S` that $`H` carries
  into itself.
* {forward}`TauCeti.IsLocallyTrivialReduction` $`\operatorname{proj}` $`H` $`S`: every point of the
  base lies in the base set of an $`H`-equivariant trivialization of $`S`.
* {forward}`TauCeti.IsLocallyTrivialReduction.atlas`,
  {forward}`TauCeti.IsLocallyTrivialReduction.fiberBundle`: the atlas of chosen equivariant
  trivializations, and the fibre bundle of $`S` it defines.

## Main results

* {forward}`Bundle.Trivialization.exists_trivialization_of_continuousOn_symm_mem`: a set stable
  under exactly a subgroup $`H` is trivial with fibre $`H`, equivariantly, wherever an equivariant
  trivialization can be corrected into it continuously.
* {forward}`TauCeti.IsLocallyTrivialReduction.principalBundle`: a locally trivial reduction is a
  principal $`H`-bundle.

## References

* S. Kobayashi, K. Nomizu, _Foundations of Differential Geometry I_, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group).
-/

public section

noncomputable section

open MulOpposite Set

namespace Bundle.Trivialization

variable {B Z G : Type*} [Group G] {H : Subgroup G}

variable (H) in
open scoped Classical in
/-- An element of {lean}`G`, as an element of {lean}`H` when it is one, and $`1` otherwise. -/
private def toSubgroup (g : G) : H :=
  if h : g ∈ H then ⟨g, h⟩ else 1

private theorem coe_toSubgroup {g : G} (hg : g ∈ H) : (toSubgroup H g : G) = g := by
  simp [toSubgroup, hg]

variable [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace G] [SMul Gᵐᵒᵖ Z]
  {proj : Z → B} {e : Trivialization G proj} {S : Set Z} {U : Set B} {c : B → G}

variable (e c) in
open scoped Classical in
/-- The inverse map of {forward}`Bundle.Trivialization.reductionTrivialization`: it sends $`(y, h)`
to $`e^{-1}(y, c(y) \cdot h)` when this lies in {lean}`S`, and to {lean}`p₀` otherwise. -/
private def reductionTrivializationInv (p₀ : S) (q : B × H) : S :=
  if h : e.toOpenPartialHomeomorph.symm (q.1, c q.1 * q.2) ∈ S then ⟨_, h⟩ else p₀

variable (hproj : ∀ (g : G) (p : Z), proj (op g • p) = proj p)
  (he : ∀ (g : G) (p : Z), proj p ∈ e.baseSet → (e (op g • p)).2 = (e p).2 * g)
  (hS : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H) (hUe : U ⊆ e.baseSet)
  (hcS : ∀ y ∈ U, e.toOpenPartialHomeomorph.symm (y, c y) ∈ S)

include hproj he hS hUe hcS

/-- Over {lean}`U`, the fibre coordinate of a point of {lean}`S`, multiplied by the inverse
correction, lies in {lean}`H`. -/
private theorem inv_mul_mem {p : Z} (hp : proj p ∈ U) (h : p ∈ S) :
    (c (proj p))⁻¹ * (e p).2 ∈ H := by
  rw [← hS _ (hcS _ hp), e.op_smul_symm hproj he (hUe hp), mul_inv_cancel_left]
  rwa [e.symm_apply_mk_proj (e.mem_source.2 (hUe hp))]

/-- Over {lean}`U`, the inverse of {lean}`e` at the correction times an element of {lean}`H` lies in
{lean}`S`. -/
private theorem symm_mul_mem {y : B} (hy : y ∈ U) {g : G} (hg : g ∈ H) :
    e.toOpenPartialHomeomorph.symm (y, c y * g) ∈ S := by
  rw [← e.op_smul_symm hproj he (hUe hy)]
  exact (hS _ (hcS y hy) g).2 hg

private theorem coe_reductionTrivializationInv (p₀ : S) {q : B × H} (hq : q.1 ∈ U) :
    (reductionTrivializationInv e c p₀ q : Z) =
      e.toOpenPartialHomeomorph.symm (q.1, c q.1 * q.2) := by
  rw [reductionTrivializationInv,
    dite_eq_left (symm_mul_mem hproj he hS hUe hcS hq q.2.property)]

variable [IsTopologicalGroup G] (hU : IsOpen U) (hc : ContinuousOn c U)

variable (U) in
/-- The trivialization of {lean}`S` over {lean}`U` with fibre {lean}`H`: a point $`p` over $`y` goes
to $`(y, c(y)^{-1} \cdot e(p)_2)`. The point {lean}`p₀` of {lean}`S` is a junk value of the inverse
off its target. -/
private def reductionTrivialization (p₀ : S) : Trivialization H (fun p : S ↦ proj p) where
  toFun p := (proj p, toSubgroup H ((c (proj p))⁻¹ * (e p).2))
  invFun := reductionTrivializationInv e c p₀
  source := {p | proj p ∈ U}
  target := U ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' q hq := by
    rw [mem_ofPred_eq, coe_reductionTrivializationInv hproj he hS hUe hcS p₀ hq.1,
      e.proj_symm_apply' (hUe hq.1)]
    exact hq.1
  left_inv' p hp := by
    apply Subtype.ext
    rw [coe_reductionTrivializationInv (q := (proj p, _)) hproj he hS hUe hcS p₀ hp,
      coe_toSubgroup (inv_mul_mem hproj he hS hUe hcS hp p.property), mul_inv_cancel_left]
    exact e.symm_apply_mk_proj (e.mem_source.2 (hUe hp))
  right_inv' := by
    rintro ⟨y, g⟩ hq
    rw [Prod.mk.injEq, coe_reductionTrivializationInv hproj he hS hUe hcS p₀ hq.1,
      e.proj_symm_apply' (hUe hq.1), e.apply_symm_apply' (hUe hq.1), inv_mul_cancel_left]
    exact ⟨rfl, Subtype.ext (coe_toSubgroup g.property)⟩
  open_source := (e.isOpen_preimage hU hUe).preimage continuous_subtypeVal
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    have hproj' : ContinuousOn (fun p : S ↦ proj p) {p | proj p ∈ U} :=
      e.continuousOn_proj.comp continuous_subtypeVal.continuousOn
        fun _ hp ↦ e.mem_source.2 (hUe hp)
    refine hproj'.prodMk (Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (ContinuousOn.congr ?_ fun p hp ↦ coe_toSubgroup (inv_mul_mem hproj he hS hUe hcS hp
        p.property)))
    exact ((hc.comp hproj' fun _ hp ↦ hp).inv).mul (continuous_snd.comp_continuousOn
      (e.continuousOn_toFun.comp continuous_subtypeVal.continuousOn
        fun _ hp ↦ e.mem_source.2 (hUe hp)))
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      (f := fun q : B × H ↦ e.toOpenPartialHomeomorph.symm (q.1, c q.1 * q.2)) ?_
      fun q hq ↦ coe_reductionTrivializationInv hproj he hS hUe hcS p₀ hq.1)
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_fst.prodMk ?_)
      fun _ hq ↦ e.mem_target.2 (hUe hq.1)
    exact (hc.comp continuousOn_fst mapsTo_fst_prod).mul
      (continuous_subtypeVal.comp continuous_snd).continuousOn
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem reductionTrivialization_apply (p₀ p : S) :
    reductionTrivialization U hproj he hS hUe hcS hU hc p₀ p =
      (proj p, toSubgroup H ((c (proj p))⁻¹ * (e p).2)) :=
  rfl

include hU hc in
/-- *Local triviality of a reduction of structure group.* Let {lean}`e` be a trivialization with
model fibre a topological group {lean}`G`, equivariant for a right action of {lean}`G` preserving
{lean}`proj`, and let {lean}`S` be carried into itself by exactly the elements of a subgroup
{lean}`H`. If over an open subset {lean}`U` of the base set of {lean}`e` the points
$`e^{-1}(y, c(y))` lie in {lean}`S` for a continuous $`c : B \to G`, then {lean}`S` is trivial over
{lean}`U` with fibre {lean}`H`, by a trivialization equivariant for the right action of {lean}`H`.
-/
theorem exists_trivialization_of_continuousOn_symm_mem {x : B} (hx : x ∈ U) :
    ∃ t : Trivialization H (fun p : S ↦ proj p),
      t.baseSet = U ∧ ∀ (g : H) (p : S) (hgp : op (g : G) • (p : Z) ∈ S),
        proj p ∈ U → t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g) := by
  refine ⟨reductionTrivialization U hproj he hS hUe hcS hU hc ⟨_, hcS x hx⟩, rfl,
    fun g p hgp hp ↦ ?_⟩
  have h₁ := inv_mul_mem hproj he hS hUe hcS hp p.property
  have h₂ := inv_mul_mem hproj he hS hUe hcS ((hproj _ _).symm ▸ hp) hgp
  rw [reductionTrivialization_apply, reductionTrivialization_apply]
  refine Prod.ext (hproj _ _) (Subtype.ext ?_)
  rw [Subgroup.coe_mul, coe_toSubgroup h₂, coe_toSubgroup h₁, he _ _ (hUe hp), hproj, mul_assoc]

end Bundle.Trivialization

/-! ### Locally trivial reductions -/

open Bundle

namespace TauCeti

variable {B Z G : Type*} [Group G] {H : Subgroup G} {S : Set Z}

section Action

variable [MulAction Gᵐᵒᵖ Z]

/-- The right action of a subgroup {lean}`H` on a set {lean}`S` that {lean}`H` carries into itself:
the right action of {lean}`G`, restricted. -/
@[instance_reducible]
def reductionMulAction (hS : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) : MulAction Hᵐᵒᵖ S where
  smul g p := ⟨op (g.unop : G) • (p : Z), hS p p.property _ g.unop.property⟩
  one_smul p := Subtype.ext (one_smul Gᵐᵒᵖ (p : Z))
  mul_smul g h p := Subtype.ext (mul_smul (op (g.unop : G)) (op (h.unop : G)) (p : Z))

/-- The action of $`g \in H` on a point of {lean}`S` is that of {lean}`g` on {lean}`Z`. -/
@[simp]
theorem coe_reductionMulAction_smul (hS : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) (g : Hᵐᵒᵖ) (p : S) :
    letI := reductionMulAction hS
    ((g • p : S) : Z) = op (g.unop : G) • (p : Z) :=
  (rfl)

/-- The action of $`g \in H` on a point {lean}`p` of {lean}`S` is the point $`op g \cdot p` of
{lean}`S`, with any proof that it lies in {lean}`S`. -/
theorem reductionMulAction_smul_eq_mk (hS : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) (g : H) (p : S)
    (hgp : op (g : G) • (p : Z) ∈ S) :
    letI := reductionMulAction hS
    op g • p = ⟨_, hgp⟩ :=
  Subtype.ext (coe_reductionMulAction_smul hS (op g) p)

/-- The action of {lean}`H` on {lean}`S` preserves a map {lean}`proj` that the action of {lean}`G`
preserves. -/
theorem proj_reductionMulAction_smul {proj : Z → B}
    (hproj : ∀ (g : Gᵐᵒᵖ) (z : Z), proj (g • z) = proj z) (hS : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S)
    (g : Hᵐᵒᵖ) (p : S) :
    letI := reductionMulAction hS
    proj (g • p : S) = proj p :=
  hproj _ _

end Action

variable [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace G]

section Predicate

variable [SMul Gᵐᵒᵖ Z]

/-- A set {lean}`S` of points of {lean}`Z` is a _locally trivial reduction_ of {lean}`proj : Z → B`
to a subgroup {lean}`H` when every point of the base lies in the base set of a trivialization of
{lean}`S` with fibre {lean}`H` that turns the right action of {lean}`H` into right multiplication.
-/
def IsLocallyTrivialReduction (proj : Z → B) (H : Subgroup G) (S : Set Z) : Prop :=
  ∀ b : B, ∃ t : Trivialization H (fun p : S ↦ proj p), b ∈ t.baseSet ∧
    ∀ (g : H) (p : S) (hgp : op (g : G) • (p : Z) ∈ S),
      proj p ∈ t.baseSet → t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g)

/-- Unfolds {name}`TauCeti.IsLocallyTrivialReduction`. -/
theorem isLocallyTrivialReduction_iff {proj : Z → B} : IsLocallyTrivialReduction proj H S ↔
    ∀ b : B, ∃ t : Trivialization H (fun p : S ↦ proj p), b ∈ t.baseSet ∧
      ∀ (g : H) (p : S) (hgp : op (g : G) • (p : Z) ∈ S),
        proj p ∈ t.baseSet → t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g) :=
  Iff.rfl

namespace IsLocallyTrivialReduction

variable {proj : Z → B} (hS : IsLocallyTrivialReduction proj H S)

/-- The atlas of {lean}`S` given by the chosen equivariant trivializations of a locally trivial
reduction. -/
def atlas : MapFiber.Atlas H (fun p : S ↦ proj p) :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ (isLocallyTrivialReduction_iff.mp hS b).choose)
    (fun b ↦ (isLocallyTrivialReduction_iff.mp hS b).choose_spec.1)

/-- The trivialization of the atlas at {lean}`b` is the chosen equivariant trivialization at
{lean}`b`. -/
theorem atlas_trivAt (b : B) :
    hS.atlas.trivAt b = (isLocallyTrivialReduction_iff.mp hS b).choose := by
  simp [atlas]

/-- The charts of the reduction atlas are the range of {lean}`hS.atlas.trivAt`. -/
theorem atlas_charts : hS.atlas.charts = range hS.atlas.trivAt := by
  simp [atlas, MapFiber.Atlas.charts_ofTrivAt]

/-- The trivializations of the atlas turn the action of {lean}`H` into right multiplication. -/
theorem atlas_trivAt_mk_smul (b : B) (g : H) (p : S) (hgp : op (g : G) • (p : Z) ∈ S)
    (hp : proj p ∈ (hS.atlas.trivAt b).baseSet) :
    hS.atlas.trivAt b ⟨_, hgp⟩ = ((hS.atlas.trivAt b p).1, (hS.atlas.trivAt b p).2 * g) := by
  rw [hS.atlas_trivAt] at hp ⊢
  exact (isLocallyTrivialReduction_iff.mp hS b).choose_spec.2 g p hgp hp

/-- *A locally trivial reduction is a fibre bundle* with fibre {lean}`H`: the fibres of {lean}`S`
over the base, with the chosen trivializations as atlas. -/
@[instance_reducible]
def fiberBundle : FiberBundle H (MapFiber fun p : S ↦ proj p) :=
  hS.atlas.fiberBundle

/-- The trivialization at {lean}`b` of the fibre bundle of a locally trivial reduction is the chosen
equivariant trivialization of {lean}`S` at {lean}`b`, read on the fibres of {lean}`S`. -/
theorem trivializationAt_fiberBundle (b : B) :
    letI := hS.fiberBundle
    trivializationAt H (MapFiber fun p : S ↦ proj p) b = (hS.atlas.trivAt b).toMapFiber :=
  hS.atlas.trivializationAt_eq b

end IsLocallyTrivialReduction

end Predicate

namespace IsLocallyTrivialReduction

variable [MulAction Gᵐᵒᵖ Z] {proj : Z → B} (hS : IsLocallyTrivialReduction proj H S)

/-- *A locally trivial reduction is a principal {lean}`H`-bundle*, for a right action of {lean}`G`
preserving {lean}`proj` that {lean}`H` carries {lean}`S` into. -/
theorem principalBundle (hproj : ∀ (g : Gᵐᵒᵖ) (z : Z), proj (g • z) = proj z)
    (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) :
    letI := hS.fiberBundle
    letI := reductionMulAction hSH
    letI := MapFiber.mulAction (proj := fun p : S ↦ proj p) (M := Hᵐᵒᵖ)
      (proj_reductionMulAction_smul hproj hSH)
    PrincipalBundle H (MapFiber fun p : S ↦ proj p) :=
  letI := reductionMulAction hSH
  hS.atlas.principalBundle (proj_reductionMulAction_smul hproj hSH) fun t ht p hp g ↦ by
    rw [hS.atlas_charts] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [reductionMulAction_smul_eq_mk hSH g p (hSH p p.property g g.property),
      hS.atlas_trivAt_mk_smul b g p _ hp]

end IsLocallyTrivialReduction

end TauCeti
