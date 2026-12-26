/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

set_option doc.verso true

/-!
# Ribet cocycles are compositions with a universal cocycle

Let $`\sigma` be a representation of a monoid $`G` on an $`O`-module $`P` and $`z : G \to P` a
cocycle, $`z(gh) = z(g) + \sigma(g)(z(h))`. The span $`\mathfrak{M}` of the values of $`z` is a
subrepresentation ({forward}`TauCeti.cocycleSpan`).

Let $`W` be a subrepresentation, $`I` an ideal with
$`W \cap \mathfrak{M} \subseteq I \cdot \mathfrak{M}`, and $`\rho` a representation on an
$`O`-module $`V` killed by $`I`. On $`D = \mathfrak{M} + W`
the cocycle $`z` is the _universal cocycle_ ({forward}`TauCeti.universalCocycle`). A map
$`c : G \to V` is a Ribet cocycle relative to $`z` ({name}`TauCeti.ribetCocycles`) exactly when
$`c = \beta \circ z` for a $`G`-equivariant linear map $`\beta : D \to V` that vanishes on $`W`:
such a $`\beta` is the map $`\sum_g \theta_g z(g) + w \mapsto \sum_g \theta_g c(g)`, well defined
because a combination of the $`z(g)` lying in $`W` lies in $`I \cdot \mathfrak{M}`, where $`c`
gives $`0` ({name}`TauCeti.linearCombination_eq_zero_of_mem_smul_span`).

Compare {name}`TauCeti.exists_submodule_injOn_fst_of_mem_ribetCocycles`, which gives, for one
Ribet cocycle and some $`k`, a stable submodule of $`P \times V` on which the first projection is
injective. Passing to the classes in $`H^1(G, V)`, and choosing $`W = I^k P` by the Artin–Rees
lemma, is the continuation of this description and is not done here.

The definition of {name}`TauCeti.ribetCocycles` and its provenance are documented in the module
{module}`TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet` (its Provenance
section).

## Main definitions

* {forward}`TauCeti.cocycleSpan`: the span of the values of a cocycle, as a subrepresentation.
* {forward}`TauCeti.universalCocycle`: a cocycle with values in the sum of its span and a
  subrepresentation.

## Main results

* {forward}`TauCeti.comp_universalCocycle_mem_ribetCocycles`: $`\beta \circ z` is a Ribet cocycle
  for every equivariant $`\beta : \mathfrak{M} + W \to V`, vanishing on $`T` when $`\beta \circ z`
  does.
* {forward}`TauCeti.mem_ribetCocycles_iff_exists_intertwiningMap`: if
  $`W \cap \mathfrak{M} \subseteq I \cdot \mathfrak{M}` and $`I` kills $`V`, the Ribet cocycles
  vanishing on $`T` are the maps $`\beta \circ z` for equivariant
  $`\beta : \mathfrak{M} + W \to V` vanishing on $`W` with $`\beta \circ z` vanishing on $`T`.

## References

* K. A. Ribet, _A modular construction of unramified p-extensions of Q(μ\_p)_, Invent. Math. 34
  (1976), 151–162.
-/

public section

namespace TauCeti

section Cocycles

variable {G O P : Type*} [Monoid G] [CommRing O] [AddCommGroup P] [Module O P]
  {σ : Representation O G P} {z : G → P}

/-- The span of the values of a cocycle $`z(g \cdot h) = z(g) + \sigma(g, z(h))`, a
subrepresentation of {lean}`σ`. -/
def cocycleSpan (hz : ∀ g h, z (g * h) = z g + σ g (z h)) : Subrepresentation σ where
  toSubmodule := Submodule.span O (Set.range z)
  apply_mem_toSubmodule g _ hm := apply_mem_span_range_of_cocycle (σ := fun g ↦ σ g) hz g hm

/-- The underlying submodule of {lean}`TauCeti.cocycleSpan hz` is the span of the values of
{lean}`z`. -/
@[simp]
theorem toSubmodule_cocycleSpan (hz : ∀ g h, z (g * h) = z g + σ g (z h)) :
    (cocycleSpan hz).toSubmodule = Submodule.span O (Set.range z) :=
  (rfl)

/-- The elements of {lean}`TauCeti.cocycleSpan hz` are those of the span of the values of {lean}`z`.
-/
@[simp]
theorem mem_cocycleSpan (hz : ∀ g h, z (g * h) = z g + σ g (z h)) {x : P} :
    x ∈ cocycleSpan hz ↔ x ∈ Submodule.span O (Set.range z) :=
  Iff.rfl

/-- Every value of a cocycle lies in the span of its values. -/
theorem apply_mem_cocycleSpan (hz : ∀ g h, z (g * h) = z g + σ g (z h)) (g : G) :
    z g ∈ cocycleSpan hz :=
  (mem_cocycleSpan hz).mpr (Submodule.subset_span (Set.mem_range_self g))

/-- Every value of a cocycle lies in the sum of the span of its values and any {lean}`W`. -/
theorem apply_mem_cocycleSpan_sup (hz : ∀ g h, z (g * h) = z g + σ g (z h))
    (W : Subrepresentation σ) (g : G) : z g ∈ (cocycleSpan hz ⊔ W).toSubmodule :=
  Submodule.mem_sup_left (apply_mem_cocycleSpan hz g)

/-- The cocycle {lean}`z`, with values in the sum of the span of its values and a subrepresentation
{lean}`W`. -/
def universalCocycle (hz : ∀ g h, z (g * h) = z g + σ g (z h)) (W : Subrepresentation σ)
    (g : G) : (cocycleSpan hz ⊔ W).toSubmodule :=
  ⟨z g, apply_mem_cocycleSpan_sup hz W g⟩

/-- The universal cocycle takes the values of {lean}`z`. -/
@[simp]
theorem coe_universalCocycle (hz : ∀ g h, z (g * h) = z g + σ g (z h))
    (W : Subrepresentation σ) (g : G) : (universalCocycle hz W g : P) = z g :=
  (rfl)

/-- The universal cocycle is a cocycle for the representation on $`\mathfrak{M} + W`. -/
theorem universalCocycle_mul (hz : ∀ g h, z (g * h) = z g + σ g (z h))
    (W : Subrepresentation σ) (g h : G) :
    universalCocycle hz W (g * h) = universalCocycle hz W g +
      (cocycleSpan hz ⊔ W).toRepresentation g (universalCocycle hz W h) :=
  Subtype.ext (hz g h)

end Cocycles

section Extension

variable {G O P V : Type*} [Monoid G] [CommRing O] [AddCommGroup P] [Module O P]
  [AddCommGroup V] [Module O V] {σ : Representation O G P} {ρ : Representation O G V}
  {z : G → P} (hz : ∀ g h, z (g * h) = z g + σ g (z h)) (W : Subrepresentation σ)

/-- The surjection $`(\theta, w) \mapsto \sum_g \theta_g \cdot z(g) + w` onto $`\mathfrak{M} + W`.
-/
private noncomputable def sumMap :
    (G →₀ O) × W.toSubmodule →ₗ[O] (cocycleSpan hz ⊔ W).toSubmodule :=
  LinearMap.codRestrict _ ((Finsupp.linearCombination O z).coprod W.toSubmodule.subtype)
    fun x ↦ Submodule.add_mem_sup
      ((Finsupp.range_linearCombination (R := O) (v := z)).le ⟨x.fst, rfl⟩) x.snd.property

private theorem coe_sumMap (x : (G →₀ O) × W.toSubmodule) :
    (sumMap hz W x : P) = Finsupp.linearCombination O z x.fst + x.snd :=
  (rfl)

private theorem sumMap_surjective : Function.Surjective (sumMap hz W) := by
  rintro ⟨y, hy⟩
  rw [Subrepresentation.toSubmodule_sup] at hy
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  rw [toSubmodule_cocycleSpan, ← Finsupp.range_linearCombination] at hm
  obtain ⟨θ, rfl⟩ := hm
  exact ⟨(θ, ⟨w, hw⟩), Subtype.ext (coe_sumMap hz W _)⟩

variable {hz W} in
/-- A pair $`(\theta, w)` with $`\sum_g \theta_g \cdot z(g) + w = 0` has
$`\sum_g \theta_g \cdot c(g) = 0`. -/
private theorem ker_sumMap_le {I : Ideal O}
    (hW : W.toSubmodule ⊓ Submodule.span O (Set.range z) ≤ I • Submodule.span O (Set.range z))
    (hV : Module.IsTorsionBySet O V I) {c : G → V}
    (hrel : ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 →
      Finsupp.linearCombination O c θ = 0) :
    LinearMap.ker (sumMap hz W) ≤
      LinearMap.ker ((Finsupp.linearCombination O c).comp (LinearMap.fst O _ W.toSubmodule)) := by
  rintro ⟨θ, w⟩ hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [LinearMap.comp_apply, LinearMap.fst_apply]
  have hx' := congrArg Subtype.val hx
  rw [coe_sumMap] at hx'
  have h : Finsupp.linearCombination O z θ = -w := eq_neg_of_add_eq_zero_left hx'
  refine linearCombination_eq_zero_of_mem_smul_span hV hrel (hW ⟨?_, ?_⟩)
  · rw [h]
    exact W.toSubmodule.neg_mem w.property
  · rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ θ

/-- *Push-forwards of the universal cocycle are Ribet cocycles.* For every {lean}`G`-equivariant
linear map $`\beta : \mathfrak{M} + W \to V` with $`\beta(z(g)) = 0` for $`g \in T`, the map
$`g \mapsto \beta(z(g))` is a Ribet cocycle relative to {lean}`z` vanishing on {lean}`T`. -/
theorem comp_universalCocycle_mem_ribetCocycles {T : Set G}
    (β : (cocycleSpan hz ⊔ W).toRepresentation.IntertwiningMap ρ)
    (hT : ∀ g ∈ T, β (universalCocycle hz W g) = 0) :
    β ∘ universalCocycle hz W ∈ ribetCocycles O V z (fun g ↦ ρ g) T := by
  refine mem_ribetCocycles_iff.mpr ⟨fun g h ↦ ?_, hT, fun θ hθ ↦ ?_⟩
  · simp [universalCocycle_mul, β.isIntertwining, Module.End.smul_def]
  · -- `∑_g θ_g • β(z(g)) = β(∑_g θ_g • z(g)) = β(0)`.
    have h : Finsupp.linearCombination O (universalCocycle hz W) θ = 0 := Subtype.ext <| by
      simp [hθ]
    have hβθ := Finsupp.apply_linearCombination O β.toLinearMap (universalCocycle hz W) θ
    rw [h, map_zero] at hβθ
    exact hβθ.symm

/-- *Ribet cocycles are the maps $`\beta \circ z` for equivariant $`\beta` on $`\mathfrak{M} + W`
vanishing on {lean}`W`.* Let {lean}`z` be a cocycle for {lean}`σ`, $`\mathfrak{M}` the span of its
values, {lean}`W` a subrepresentation and {lean}`I` an ideal with
$`W \cap \mathfrak{M} \subseteq I \cdot \mathfrak{M}`, and let {lean}`I` kill {lean}`V`. Then
$`c : G \to V` is a Ribet cocycle relative to {lean}`z` for {lean}`ρ` vanishing on {lean}`T` exactly
when there is a {lean}`G`-equivariant linear map $`\beta : \mathfrak{M} + W \to V` that vanishes on
{lean}`W` with $`c(g) = \beta(z(g))` for every $`g` and $`\beta(z(g)) = 0` for $`g \in T`. -/
theorem mem_ribetCocycles_iff_exists_intertwiningMap {I : Ideal O}
    (hW : W.toSubmodule ⊓ Submodule.span O (Set.range z) ≤ I • Submodule.span O (Set.range z))
    (hV : Module.IsTorsionBySet O V I) {T : Set G} {c : G → V} :
    c ∈ ribetCocycles O V z (fun g ↦ ρ g) T ↔
      ∃ β : (cocycleSpan hz ⊔ W).toRepresentation.IntertwiningMap ρ,
        (∀ w (hw : w ∈ W.toSubmodule), β ⟨w, Submodule.mem_sup_right hw⟩ = 0) ∧
          (∀ g, c g = β (universalCocycle hz W g)) ∧
            ∀ g ∈ T, β (universalCocycle hz W g) = 0 := by
  refine ⟨fun hc ↦ ?_, fun ⟨β, _, hβ, hT⟩ ↦
    funext hβ ▸ comp_universalCocycle_mem_ribetCocycles hz W β hT⟩
  obtain ⟨hcoc, hcT, hrel⟩ := (mem_ribetCocycles_iff).mp hc
  -- `β` is `∑_g θ_g • z(g) + w ↦ ∑_g θ_g • c(g)`.
  let β := (sumMap hz W).liftOfSurjective (sumMap_surjective hz W) ⟨_, ker_sumMap_le hW hV hrel⟩
  have hβ (x) : β (sumMap hz W x) = Finsupp.linearCombination O c x.fst :=
    LinearMap.equivOfSurjective_apply _ _
  have hβz (g : G) : β (universalCocycle hz W g) = c g := by
    have h : universalCocycle hz W g = sumMap hz W (Finsupp.single g 1, 0) :=
      Subtype.ext (by rw [coe_sumMap]; simp)
    simp [h, hβ]
  have hβW (w : P) (hw : w ∈ W.toSubmodule) : β ⟨w, Submodule.mem_sup_right hw⟩ = 0 := by
    have h : (⟨w, Submodule.mem_sup_right hw⟩ : (cocycleSpan hz ⊔ W).toSubmodule) =
        sumMap hz W (0, ⟨w, hw⟩) := Subtype.ext (by rw [coe_sumMap]; simp)
    simp [h, hβ]
  refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ ρ β fun g y ↦ ?_, hβW,
    fun g ↦ (hβz g).symm, fun g hg ↦ (hβz g).trans (hcT g hg)⟩
  -- Write `y = ∑_h θ_h • z(h) + w`; the part in `W` goes to `0` on both sides.
  obtain ⟨⟨θ, w⟩, rfl⟩ := sumMap_surjective hz W y
  have hsplit : sumMap hz W (θ, w) = Finsupp.linearCombination O (universalCocycle hz W) θ +
      ⟨w, Submodule.mem_sup_right w.property⟩ :=
    Subtype.ext (by rw [coe_sumMap]; simp)
  have hσw : (cocycleSpan hz ⊔ W).toRepresentation g ⟨w, Submodule.mem_sup_right w.property⟩ =
      ⟨σ g w, Submodule.mem_sup_right (W.apply_mem_toSubmodule g w.property)⟩ :=
    Subrepresentation.toRepresentation_apply_mk.mpr rfl
  simp only [hsplit, map_add, hσw, hβW _ (W.apply_mem_toSubmodule g w.property),
    hβW _ w.property, add_zero]
  clear hsplit
  -- On `∑_h θ_h • z(h)` the cocycle rule `σ(g) z(h) = z(g h) - z(g)` gives equivariance.
  induction θ using Finsupp.induction_linear with
  | zero => simp
  | add θ₁ θ₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single h r =>
    have hgh := eq_sub_of_add_eq' (universalCocycle_mul hz W g h).symm
    simp [hgh, hβz, hcoc g h, Module.End.smul_def]

end Extension

end TauCeti
