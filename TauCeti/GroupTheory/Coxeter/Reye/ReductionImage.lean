/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.ParabolicLongest
public import TauCeti.GroupTheory.Coxeter.Reye.SymplecticImage
import scripts.DocRoles

set_option doc.verso true

/-!
# The image of the T246 reflection group modulo two

The T246 Coxeter group $`W` ({name}`TauCeti.reyeDiagram`) acts on $`H = R / 2R = F_2^{10}`
({name}`TauCeti.reyeReductionAction`) through the group $`O_{\mathrm{rad}}` of isometries of the
quadratic form {forward_lean}`q = TauCeti.reyeQuadratic` fixing the radical $`\langle u, z\rangle`
of its polar form $`b` pointwise ({name}`TauCeti.reyeRadicalFixingAction`). By
{module}`TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`, $`O_{\mathrm{rad}}` is a split extension
of the symplectic group of $`V = H / \operatorname{rad}(b)` by the shears
$`T_{\mathcal{l}}(x) = x + \mathcal{l}([x]) u`, $`\mathcal{l} \in V^*`, and a subgroup of
$`O_{\mathrm{rad}}` containing every shear and mapping onto $`\operatorname{Sp}(V)` is all of
$`O_{\mathrm{rad}}`.

This file proves that the image of $`W` contains every shear
({forward}`TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`). The simple reflection $`s_i`
acts on $`V` as a symplectic transvection, so a nonzero subspace of $`V^*` stable under
precomposition with the $`[s_i]` is all of $`V^*`
({name}`TauCeti.eq_top_of_comp_reyeSymplecticAction_simple_mem`, in
{module}`TauCeti.GroupTheory.Coxeter.Reye.RadicalFixing`).

Conjugating a shear $`T_{\mathcal{l}}` by an element $`w` of $`W` gives the shear of
$`\mathcal{l} \circ [w]^{-1}`, so the linear forms $`\mathcal{l}` with $`T_{\mathcal{l}}` in the
image form such a stable subspace. It is nonzero: the element $`G = K' s_9` acts as the shear of the
coordinate form $`x \mapsto x_8`
({name}`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_apply`), so it acts trivially on $`V`
but not on $`H` ({name}`TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_ne_one`).

Consequently:

* the image of $`W` in $`O(q)` is all of $`O_{\mathrm{rad}}` exactly when $`W` maps onto
  $`\operatorname{Sp}(V)`
  ({forward}`TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`). Since it does
  ({name}`TauCeti.reyeSymplecticAction_surjective`), *the image of $`W` is exactly
  $`O_{\mathrm{rad}}`* ({forward}`TauCeti.range_reyeReductionAction`), and
  $`W / W(2) \simeq O_{\mathrm{rad}}` ({forward}`TauCeti.reyeReductionQuotientEquiv`);
* the elements of $`W` acting trivially on $`V` map onto the shears
  ({forward}`TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`), so that, writing
  $`\overline{W}(2)` for them and $`W(2)` for the kernel of the action on $`H`, the quotient
  $`\overline{W}(2) / W(2)` is identified with $`V^*`
  ({forward}`TauCeti.reyeSymplecticKerQuotientEquiv`); in particular $`W(2) < \overline{W}(2)`
  ({forward}`TauCeti.ker_reyeReductionAction_lt_ker_reyeSymplecticAction`).

## Main definitions

* {forward}`TauCeti.reyeSymplecticKerQuotientEquiv`: the isomorphism
  $`\overline{W}(2) / W(2) \simeq V^*`.
* {forward}`TauCeti.reyeReductionQuotientEquiv`: the isomorphism
  $`W / W(2) \simeq O_{\mathrm{rad}}`.

## Main results

* {forward}`TauCeti.reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction`: $`G = K' s_9` acts
  trivially on $`V`.
* {forward}`TauCeti.range_reyeShear_le_range_reyeRadicalFixingAction`: every shear is the action of
  an element of $`W`.
* {forward}`TauCeti.ker_reyeReductionAction_lt_ker_reyeSymplecticAction`: $`W(2) < \overline{W}(2)`.
* {forward}`TauCeti.range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff`: the image of $`W`
  is $`O_{\mathrm{rad}}` if and only if $`W` maps onto $`\operatorname{Sp}(V)`.
* {forward}`TauCeti.map_ker_reyeSymplecticAction_reyeRadicalFixingAction`: $`\overline{W}(2)` maps
  onto the shears.
* {forward}`TauCeti.range_reyeReductionAction`: the image of $`W` is $`O_{\mathrm{rad}}`.

## References

* F. Cossec, I. Dolgachev, _On automorphisms of nodal Enriques surfaces_, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
-/

public section

open QuadraticMap
open TauCeti.QuadraticMap (orthogonalGroup)

namespace TauCeti

/-- $`G = K' s_9` acts trivially on the symplectic quotient: it moves every vector by a multiple of
$`u`. -/
theorem reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction :
    reyeLongestE7' * reyeDiagram.simple 9 ∈ reyeSymplecticAction.ker :=
  mem_ker_reyeSymplecticAction_iff.mpr fun x ↦ by
    rw [reyeReductionAction_reyeLongestE7'_mul_simple_apply, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ reyeRadicalU_mem_ker_polarBilin

/-! ### Every shear lies in the image -/

/-- The linear forms $`\mathcal{l}` on $`H / \operatorname{rad}(b)` whose shear $`T_{\mathcal{l}}`
is the action of an element of $`W`, as an $`F_2`-subspace of the dual. -/
private noncomputable def shearForms :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) ReyeSymplecticQuotient) :=
  AddSubgroup.toZModSubmodule 2 (reyeRadicalFixingAction.range.comap reyeShear).toAddSubgroup'

private theorem mem_shearForms_iff {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient} :
    ℓ ∈ shearForms ↔ reyeShear (Multiplicative.ofAdd ℓ) ∈ reyeRadicalFixingAction.range := by
  simp [shearForms]

/-- The forms of {name}`shearForms` are stable under the action of $`W` on the dual. -/
private theorem comp_mem_shearForms {ℓ : Module.Dual (ZMod 2) ReyeSymplecticQuotient}
    (hℓ : ℓ ∈ shearForms) (w : reyeDiagram.Group) :
    ℓ ∘ₗ ((reyeSymplecticAction w : (polarQuotientBilin reyeQuadratic).isometryGroup) :
      ReyeSymplecticQuotient ≃ₗ[ZMod 2] ReyeSymplecticQuotient).toLinearMap ∈ shearForms := by
  rw [mem_shearForms_iff] at hℓ ⊢
  have h := mul_reyeShear_mul_inv (reyeRadicalFixingAction w⁻¹) ℓ
  simp only [map_inv, inv_inv] at h
  rw [reyeSymplecticAction_def, MonoidHom.comp_apply, ← h]
  exact mul_mem (mul_mem (inv_mem ⟨w, rfl⟩) hℓ) ⟨w, rfl⟩

/-- {name}`shearForms` is nonzero: $`G = K' s_9` acts trivially on $`H / \operatorname{rad}(b)`, so
it acts as a shear, whose linear form is nonzero because $`G` acts nontrivially on $`H`. -/
private theorem shearForms_ne_bot : shearForms ≠ ⊥ := by
  have hG : reyeRadicalFixingAction (reyeLongestE7' * reyeDiagram.simple 9) ∈ reyeShear.range := by
    rw [range_reyeShear, ← Subgroup.mem_comap, MonoidHom.comap_ker, ← reyeSymplecticAction_def]
    exact reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction
  obtain ⟨ℓ, hℓ⟩ := hG
  refine (Submodule.ne_bot_iff _).mpr
    ⟨ℓ.toAdd, mem_shearForms_iff.mpr (by rw [ofAdd_toAdd]; exact ⟨_, hℓ.symm⟩), fun h ↦ ?_⟩
  rw [toAdd_eq_zero] at h
  rw [h, map_one] at hℓ
  apply reyeReductionAction_reyeLongestE7'_mul_simple_ne_one
  simp [← coe_reyeRadicalFixingAction, ← hℓ]

/-- *Every shear is the action of an element of the T246 Coxeter group*: the image of $`W` in the
isometries of {name}`reyeQuadratic` fixing the polar radical pointwise contains the whole kernel of
the symplectic reduction. -/
theorem range_reyeShear_le_range_reyeRadicalFixingAction :
    reyeShear.range ≤ reyeRadicalFixingAction.range := by
  have htop : shearForms = ⊤ := eq_top_of_comp_reyeSymplecticAction_simple_mem
    (fun i _ hℓ ↦ comp_mem_shearForms hℓ _) shearForms_ne_bot
  rintro _ ⟨ℓ, rfl⟩
  rw [← ofAdd_toAdd ℓ, ← mem_shearForms_iff, htop]
  exact Submodule.mem_top

/-! ### Consequences -/

/-- *The image of $`W` modulo two is everything exactly when $`W` maps onto the symplectic group*:
the image of the T246 Coxeter group in $`O(q)` is the group of isometries fixing the polar radical
pointwise if and only if its action on $`H / \operatorname{rad}(b)` is onto the symplectic group. -/
theorem range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff :
    reyeReductionAction.range = reyeRadicalFixingSubgroup ↔
      Function.Surjective reyeSymplecticAction := by
  have hle := range_reyeReductionAction_le_reyeRadicalFixingSubgroup
  have hsub : reyeReductionAction.range.subgroupOf reyeRadicalFixingSubgroup =
      reyeRadicalFixingAction.range :=
    (MonoidHom.subgroupOf_range_eq_of_le _ hle).trans <| congrArg MonoidHom.range <|
      MonoidHom.ext fun w ↦ Subtype.ext (coe_reyeRadicalFixingAction w).symm
  rw [le_antisymm_iff, and_iff_right hle, ← Subgroup.subgroupOf_eq_top, hsub,
    MonoidHom.range_eq_top]
  refine ⟨fun hs ↦ ?_, fun hs ↦ MonoidHom.range_eq_top.mp <|
    eq_top_of_range_reyeShear_le range_reyeShear_le_range_reyeRadicalFixingAction ?_⟩
  · rw [reyeSymplecticAction_def, MonoidHom.coe_comp]
    exact reyeSymplecticReduction_surjective.comp hs
  · rwa [← MonoidHom.range_comp, ← reyeSymplecticAction_def, MonoidHom.range_eq_top]

/-- *$`W(2) < \overline{W}(2)`*: the kernel of the action of the T246 Coxeter group on $`H` is
strictly contained in the kernel of its action on $`H / \operatorname{rad}(b)`, as $`G = K' s_9`
lies in the latter only. -/
theorem ker_reyeReductionAction_lt_ker_reyeSymplecticAction :
    reyeReductionAction.ker < reyeSymplecticAction.ker :=
  lt_iff_le_and_exists_mem_notMem.mpr ⟨ker_reyeReductionAction_le_ker_reyeSymplecticAction, _,
    reyeLongestE7'_mul_simple_mem_ker_reyeSymplecticAction,
    reyeReductionAction_reyeLongestE7'_mul_simple_ne_one ∘ MonoidHom.mem_ker.mp⟩

/-- *The kernel $`\overline{W}(2)` of the symplectic action maps onto the shears*: the elements of
$`W` acting trivially on $`H / \operatorname{rad}(b)` act on $`H` exactly by the shears
$`x \mapsto x + \mathcal{l}([x]) u`. -/
theorem map_ker_reyeSymplecticAction_reyeRadicalFixingAction :
    reyeSymplecticAction.ker.map reyeRadicalFixingAction = reyeShear.range := by
  rw [reyeSymplecticAction_def, ← MonoidHom.comap_ker, ← range_reyeShear,
    Subgroup.map_comap_eq_self range_reyeShear_le_range_reyeRadicalFixingAction]

/-- *$`\overline{W}(2) / W(2) \simeq V^*`*: the quotient of the kernel $`\overline{W}(2)` of the
symplectic action by the kernel $`W(2)` of the action on $`H` is isomorphic to the dual of the
symplectic quotient $`V = H / \operatorname{rad}(b)`, by sending $`w` to the linear form
$`\mathcal{l}` such that $`w` acts as the shear $`T_{\mathcal{l}}`. -/
noncomputable def reyeSymplecticKerQuotientEquiv :
    reyeSymplecticAction.ker ⧸ reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker ≃*
      Multiplicative (Module.Dual (ZMod 2) ReyeSymplecticQuotient) :=
  (QuotientGroup.liftEquiv _ (MonoidHom.subgroupMap_surjective _ _)
      (by rw [Subgroup.ker_subgroupMap, ker_reyeRadicalFixingAction])).trans <|
    (MulEquiv.subgroupCongr map_ker_reyeSymplecticAction_reyeRadicalFixingAction).trans
      (MonoidHom.ofInjective reyeShear_injective).symm

/-- An element {lean}`w` of $`\overline{W}(2)` acts on $`H` as the shear of the linear form
{lean}`reyeSymplecticKerQuotientEquiv (QuotientGroup.mk w)`. -/
@[simp]
theorem reyeShear_reyeSymplecticKerQuotientEquiv_mk (w : reyeSymplecticAction.ker) :
    reyeShear (reyeSymplecticKerQuotientEquiv (w : reyeSymplecticAction.ker ⧸
        reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker)) =
      reyeRadicalFixingAction w := by
  simp [reyeSymplecticKerQuotientEquiv, QuotientGroup.liftEquiv_coe,
    MonoidHom.apply_ofInjective_symm]

/-- The linear form {lean}`reyeSymplecticKerQuotientEquiv (QuotientGroup.mk w)` of an element
{lean}`w` of $`\overline{W}(2)`, evaluated at a class $`[x]`, is the $`u`-coordinate $`(w x - x)_0`
of the displacement of {lean}`x` under {lean}`w`. -/
@[simp]
theorem reyeSymplecticKerQuotientEquiv_mk_apply_mk (w : reyeSymplecticAction.ker)
    (x : ReyeReduction) :
    (reyeSymplecticKerQuotientEquiv (w : reyeSymplecticAction.ker ⧸
        reyeReductionAction.ker.subgroupOf reyeSymplecticAction.ker)).toAdd
        (Submodule.Quotient.mk x) =
      ((reyeReductionAction (w : reyeDiagram.Group) : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x -
        x) 0 := by
  rw [← coe_reyeRadicalFixingAction, ← reyeShear_reyeSymplecticKerQuotientEquiv_mk,
    reyeShear_apply, add_sub_cancel_left]
  simp [reyeRadicalU]

/-! ### The full image -/

/-- *The image of the T246 Coxeter group modulo two* (Cossec–Dolgachev): the image of $`W` in the
isometries of {name}`reyeQuadratic` is exactly the group of isometries fixing the radical of the
polar form pointwise, the split extension of $`\operatorname{Sp}_8(F_2)` by the $`2^8` shears. -/
theorem range_reyeReductionAction : reyeReductionAction.range = reyeRadicalFixingSubgroup :=
  range_reyeReductionAction_eq_reyeRadicalFixingSubgroup_iff.mpr reyeSymplecticAction_surjective

/-- Every isometry of {name}`reyeQuadratic` fixing the polar radical pointwise is the action of an
element of the T246 Coxeter group. -/
theorem reyeRadicalFixingAction_surjective : Function.Surjective reyeRadicalFixingAction := by
  rintro ⟨g, hg⟩
  rw [← range_reyeReductionAction] at hg
  obtain ⟨w, rfl⟩ := hg
  exact ⟨w, Subtype.ext (coe_reyeRadicalFixingAction w)⟩

/-- *$`W / W(2) \simeq O_{\mathrm{rad}}`*: the quotient of the T246 Coxeter group by the kernel
$`W(2)` of its action on $`H = F_2^{10}` is isomorphic to the group of isometries of
{name}`reyeQuadratic` fixing the polar radical pointwise. -/
noncomputable def reyeReductionQuotientEquiv :
    reyeDiagram.Group ⧸ reyeReductionAction.ker ≃* reyeRadicalFixingSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq ker_reyeRadicalFixingAction.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ reyeRadicalFixingAction_surjective)

/-- The class of {lean}`w` in $`W / W(2)` corresponds to the action of {lean}`w`. -/
@[simp]
theorem reyeReductionQuotientEquiv_mk (w : reyeDiagram.Group) :
    reyeReductionQuotientEquiv (w : reyeDiagram.Group ⧸ reyeReductionAction.ker) =
      reyeRadicalFixingAction w :=
  (rfl)

end TauCeti
