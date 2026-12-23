/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
import TauCeti.Algebra.Group.Pi.Pairing
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Place
import TauCeti.GroupTheory.Index.Comap
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonality bound for the Selmer groups of an isogeny and its dual

Let $`\varphi : E_1 \to E_2` be an isogeny of elliptic curves over a number field $`K`, with dual
$`\hat{\varphi}`, and let $`S` be a finite set of places of $`K`, finite or infinite. Write
$`\operatorname{Sel}_{\varphi} \subseteq H^1(K, E_1[\varphi])` and
$`\operatorname{Sel}_{\hat{\varphi}} \subseteq H^1(K, E_2[\hat{\varphi}])` for the two Selmer
groups, $`\operatorname{Sel}_{\varphi}^S` for the $`\varphi`-Selmer group relaxed at $`S` (no local
condition at the places of $`S`) and $`\operatorname{Sel}_{\hat{\varphi},S}` for the
$`\hat{\varphi}`-Selmer group strict at $`S` (zero local condition there). This file proves

$`[\operatorname{Sel}_{\varphi}^S : \operatorname{Sel}_{\varphi}] \cdot [\operatorname{Sel}_{\hat{\varphi}} : \operatorname{Sel}_{\hat{\varphi},S}] \le \prod_{v \in S} [H^1(K_v, E_1[\varphi]) : H^1_{\varphi}(K_v)]`

({forward}`TauCeti.Isogeny.relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`), where
$`H^1_{\varphi}(K_v)` is the local condition of $`\varphi` at $`v`. The groups
$`H^1(K_v, E_1[\varphi])` for $`v \in S` are finite: at a finite place since $`K_v` is a finite
extension of $`\mathbb{Q}_p` ({name}`TauCeti.Isogeny.finite_H1_kerCoeff_adicCompletion`), and at an
infinite place by the archimedean Euler characteristic
({name}`TauCeti.Isogeny.finite_H1_kerCoeff_completion`); the instance
{name}`TauCeti.Isogeny.finite_H1_kerCoeff_placeCompletion` combines the two.

The proof is the orthogonality half of global duality. The local Tate pairings
$`H^1(K_v, E_1[\varphi]) \times H^1(K_v, E_2[\hat{\varphi}]) \to \mathbb{Z}/\deg \varphi` at the
places of $`S` ({name}`TauCeti.Isogeny.placeTateKerWeilPairing`) add up to a perfect pairing of the
products ({name}`AddMonoidHom.piPairing_bijective`). Under it, the classes of
$`\prod_v H^1_{\varphi}(K_v)` and the localisations of $`\operatorname{Sel}_{\varphi}^S` are
orthogonal to the localisations of $`\operatorname{Sel}_{\hat{\varphi}}`: the former by local
orthogonality of the Selmer conditions, the latter by global reciprocity
({name}`TauCeti.Isogeny.sum_placeTateKerWeilPairing_eq_zero`). Counting orthogonal subgroups of a
perfect pairing ({name}`AddMonoidHom.natCard_mul_natCard_le_zmod`) gives the bound.

Poitou–Tate duality gives equality: the image of $`\operatorname{Sel}_{\varphi}^S` in
$`\prod_v H^1(K_v, E_1[\varphi]) / H^1_{\varphi}(K_v)` is the exact annihilator of the image of
$`\operatorname{Sel}_{\hat{\varphi}}`. That is the comparison of Selmer groups in Cassels' formula
for $`\#\operatorname{Sel}_{\varphi} / \#\operatorname{Sel}_{\hat{\varphi}}`, in which $`S` must
contain the infinite places; the inequality here is the half that reciprocity alone gives.

## Main results

* {forward}`TauCeti.Isogeny.relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`: the
  orthogonality bound.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, second edition, I, §4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.7.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : GlobalNumberFields.Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

/-! ### The orthogonality bound -/

variable (S : Finset (GlobalNumberFields.Place K))

/-- Localisation of $`H^1(K, E_1[\varphi])` at the places of {lean}`S`. -/
private def locRes :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff →+
      ∀ v : S, H1 (AbsoluteGaloisGroup v.val.Completion)
        (ofIsogeny (φ.baseChange v.val.Completion)).KerCoeff :=
  AddMonoidHom.pi fun v ↦ φ.kerRes (τ v)

/-- Localisation of $`H^1(K, E_2[\hat{\varphi}])` at the places of {lean}`S`, into the kernels of
the duals of the base changes of {lean}`φ`. -/
private def locDualRes :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff →+
      ∀ v : S, H1 (AbsoluteGaloisGroup v.val.Completion)
        (ofIsogeny (φ.baseChange v.val.Completion).dual).KerCoeff :=
  AddMonoidHom.pi fun v ↦ φ.dualKerRes (τ v)

/-- The product of the local conditions of {lean}`φ` at the places of {lean}`S`. -/
private def localConditions :
    AddSubgroup (∀ v : S, H1 (AbsoluteGaloisGroup v.val.Completion)
      (ofIsogeny (φ.baseChange v.val.Completion)).KerCoeff) :=
  AddSubgroup.pi Set.univ fun v ↦ (φ.baseChange v.val.Completion).localKummerCondition

/-- The orthogonal subgroups of the product pairing have orders multiplying to at most the order
of the product of the local cohomology groups. -/
private theorem natCard_sup_mul_natCard_map_le :
    Nat.card (localConditions φ S ⊔
        ((φ.selmerStructure τ).relaxedAt (S : Set _)).selmerGroup.map (locRes φ τ S) :) *
      Nat.card ((φ.dual.selmerGroup τ).map (locDualRes φ τ S)) ≤
    Nat.card (∀ v : S, H1 (AbsoluteGaloisGroup v.val.Completion)
      (ofIsogeny (φ.baseChange v.val.Completion)).KerCoeff) := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  refine AddMonoidHom.natCard_mul_natCard_le_zmod
    (AddMonoidHom.piPairing fun v : S ↦ φ.placeTateKerWeilPairing v)
    (AddMonoidHom.piPairing_bijective _ fun v ↦ φ.placeTateKerWeilPairing_bijective v)
    (fun y ↦ funext fun v ↦ φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero (y v))
    fun x hx y hy ↦ ?_
  obtain ⟨p, hp, l, ⟨c, hc, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨d, hd, rfl⟩ := hy
  rw [_root_.map_add, AddMonoidHom.add_apply, AddMonoidHom.piPairing_apply,
    AddMonoidHom.piPairing_apply, Finset.sum_eq_zero fun v _ ↦ ?_, zero_add]
  · simp only [locRes, locDualRes, AddMonoidHom.pi_apply]
    refine (Finset.sum_coe_sort S fun v ↦ φ.placeTateKerWeilPairing v (φ.kerRes (τ v) c)
      (φ.dualKerRes (τ v) d)).trans (φ.sum_placeTateKerWeilPairing_eq_zero τ S (fun v hv ↦ ?_)
        fun v _ ↦ φ.dualKerRes_mem_localKummerCondition_of_mem_selmerGroup τ hd v)
    simpa only [selmerStructure_localization, selmerStructure_localCondition] using
      ((φ.selmerStructure τ).mem_selmerGroup_relaxedAt_iff _).mp hc v hv
  · rw [locDualRes, AddMonoidHom.pi_apply]
    exact φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v (hp v (Set.mem_univ v))
      (φ.dualKerRes_mem_localKummerCondition_of_mem_selmerGroup τ hd v)

/-- The order of the subgroup generated by the local conditions and the localisations of the relaxed
Selmer group is
$`\#\prod_v H^1_{\varphi}(K_v) \cdot [\operatorname{Sel}_{\varphi}^S : \operatorname{Sel}_{\varphi}]`.
-/
private theorem natCard_sup :
    Nat.card (localConditions φ S ⊔
        ((φ.selmerStructure τ).relaxedAt (S : Set _)).selmerGroup.map (locRes φ τ S) :) =
      (φ.selmerGroup τ).relIndex ((φ.selmerStructure τ).relaxedAt (S : Set _)).selmerGroup *
        Nat.card (localConditions φ S) := by
  -- After `natCard_sup_map`, it remains to show that inside the relaxed Selmer group the
  -- preimage of the local conditions is `Sel_φ`.
  rw [AddSubgroup.natCard_sup_map, ← AddSubgroup.inf_relIndex_right,
    ← AddSubgroup.inf_relIndex_right (φ.selmerGroup τ)]
  congr 2
  ext c
  rw [selmerGroup_def, AddSubgroup.mem_inf, AddSubgroup.mem_inf]
  refine and_congr_left fun hc ↦ ?_
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff] at hc
  simp only [AddSubgroup.mem_comap, localConditions, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const, locRes, AddMonoidHom.pi_apply,
    SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition] at hc ⊢
  refine ⟨fun h v ↦ ?_, fun h v ↦ h v⟩
  by_cases hv : v ∈ (S : Set _)
  · exact h ⟨v, hv⟩
  · exact hc v hv

/-- The order of the localisation of $`\operatorname{Sel}_{\hat{\varphi}}` at the places of
{lean}`S` is $`[\operatorname{Sel}_{\hat{\varphi}} : \operatorname{Sel}_{\hat{\varphi},S}]`.
-/
private theorem natCard_map_locDualRes :
    Nat.card ((φ.dual.selmerGroup τ).map (locDualRes φ τ S)) =
      ((φ.dual.selmerStructure τ).strictAt (S : Set _)).selmerGroup.relIndex
        (φ.dual.selmerGroup τ) := by
  rw [← AddSubgroup.relIndex_ker, ← AddSubgroup.inf_relIndex_right,
    ← AddSubgroup.inf_relIndex_right ((φ.dual.selmerStructure τ).strictAt _).selmerGroup]
  congr 1
  ext d
  rw [selmerGroup_def, AddSubgroup.mem_inf, AddSubgroup.mem_inf,
    SelmerStructure.mem_selmerGroup_strictAt_iff, AddMonoidHom.mem_ker]
  have key : locDualRes φ τ S d = 0 ↔ ∀ v ∈ (S : Set _),
      (φ.dual.selmerStructure τ).localization v d = 0 := by
    simp only [funext_iff, locDualRes, AddMonoidHom.pi_apply, Pi.zero_apply,
      selmerStructure_localization, Subtype.forall, Finset.mem_coe]
    exact forall₂_congr fun v _ ↦ φ.dualKerRes_eq_zero_iff _
  rw [key]
  exact ⟨fun ⟨h, hd⟩ ↦ ⟨⟨hd, h⟩, hd⟩, fun ⟨⟨hd, h⟩, _⟩ ↦ ⟨h, hd⟩⟩

private theorem natCard_pi :
    Nat.card (∀ v : S, H1 (AbsoluteGaloisGroup v.val.Completion)
      (ofIsogeny (φ.baseChange v.val.Completion)).KerCoeff) =
      Nat.card (localConditions φ S) *
        ∏ v ∈ S, (φ.baseChange v.Completion).localKummerCondition.index := by
  rw [Nat.card_pi, localConditions, AddSubgroup.card_pi,
    ← Finset.prod_coe_sort S fun v ↦ (φ.baseChange v.Completion).localKummerCondition.index,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ (AddSubgroup.card_mul_index _).symm

/-- *The orthogonality bound for the Selmer groups of an isogeny and its dual.* Let
$`\varphi : E_1 \to E_2` be an isogeny over a number field {lean}`K` and {lean}`S` a finite set of
places of {lean}`K`, finite or infinite. Then

$`[\operatorname{Sel}_{\varphi}^S : \operatorname{Sel}_{\varphi}] \cdot [\operatorname{Sel}_{\hat{\varphi}} : \operatorname{Sel}_{\hat{\varphi},S}] \le \prod_{v \in S} [H^1(K_v, E_1[\varphi]) : H^1_{\varphi}(K_v)]`,

where $`\operatorname{Sel}_{\varphi}^S` is the {lean}`φ`-Selmer group relaxed at {lean}`S`,
$`\operatorname{Sel}_{\hat{\varphi},S}` is the $`\hat{\varphi}`-Selmer group strict at {lean}`S`,
and $`H^1_{\varphi}(K_v)`, the local condition of {lean}`φ` at $`v`, is the kernel of
$`H^1(K_v, E_1[\varphi]) \to H^1(K_v, E_1)`. Poitou–Tate duality would give equality. -/
theorem relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le :
    (φ.selmerGroup τ).relIndex ((φ.selmerStructure τ).relaxedAt (S : Set _)).selmerGroup *
        ((φ.dual.selmerStructure τ).strictAt (S : Set _)).selmerGroup.relIndex
          (φ.dual.selmerGroup τ) ≤
      ∏ v ∈ S, (φ.baseChange v.Completion).localKummerCondition.index := by
  have h := natCard_sup_mul_natCard_map_le φ τ S
  rw [natCard_sup, natCard_map_locDualRes, natCard_pi] at h
  refine Nat.le_of_mul_le_mul_left (c := Nat.card (localConditions φ S)) ?_
    (Nat.card_pos (α := localConditions φ S))
  convert h using 1
  ring

end TauCeti.Isogeny
