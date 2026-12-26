/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.AddCircle.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions on an additive circle read on the underlying group

A function $`g` on $`\operatorname{AddCircle}(p)` gives the function $`t \mapsto g t` on
$`\mathbb{k}` by composing with the quotient map $`\mathbb{k} \to \operatorname{AddCircle}(p)`. This
file records that this function is $`p`-periodic, and continuous when $`g` is, and that continuous
maps on $`\operatorname{AddCircle}(p)` agreeing at every element of $`\mathbb{k}` are equal; a
continuous family of such maps is jointly continuous on the parameter space times $`\mathbb{k}`.
Conversely, a bijection of $`\mathbb{k} \times Y` commuting with the translation by $`p` in the
first coordinate descends to a bijection of $`\operatorname{AddCircle}(p) \times Y`, a map of
$`\operatorname{AddCircle}(p) \times Y` with a continuous lift to $`\mathbb{k} \times Y` is
continuous, and a jointly continuous family on $`\mathbb{k} \times Y`, $`p`-periodic in the first
variable, descends to a continuous map on $`\operatorname{AddCircle}(p) \times Y`, or, curried, to a
continuous path of continuous maps on $`\operatorname{AddCircle}(p)`.

## Main results

* {forward}`TauCeti.AddCircle.periodic_comp_coe`: $`t \mapsto g t` is $`p`-periodic.
* {forward}`TauCeti.AddCircle.continuous_comp_coe`: $`t \mapsto g t` is continuous for a continuous
  $`g`.
* {forward}`TauCeti.AddCircle.continuousMap_ext_coe`: continuous maps on
  $`\operatorname{AddCircle}(p)` are determined by their values at elements of $`\mathbb{k}`.
* {forward}`TauCeti.AddCircle.continuous_uncurry_apply_coe`: a continuous family of continuous maps
  on $`\operatorname{AddCircle}(p)`, read on $`\mathbb{k}`, is jointly continuous.
* {forward}`AddCircle.prodEquivOfLift`: the bijection of $`\operatorname{AddCircle}(p) \times Y`
  induced by a bijection of $`\mathbb{k} \times Y` that commutes with the translation by $`p`.
* {forward}`AddCircle.continuous_of_lift`: a map between additive circles with a continuous lift
  between the underlying groups is continuous.
* {forward}`AddCircle.continuous_prod_of_lift`: a map
  $`\operatorname{AddCircle}(p) \times Y \to \operatorname{AddCircle}(p) \times Y'` with a
  continuous lift $`\mathbb{k} \times Y \to \mathbb{k} \times Y'` is continuous.
* {forward}`AddCircle.liftProd`: a jointly continuous family on $`\mathbb{k} \times Y`,
  $`p`-periodic in the first variable, as a continuous map on
  $`\operatorname{AddCircle}(p) \times Y`.
* {forward}`AddCircle.liftCurry`: a jointly continuous map on $`Y \times \mathbb{k}`, $`p`-periodic
  in the second variable, as a continuous path $`Y \to C(\operatorname{AddCircle}(p), Z)` of loops.
-/

public section

namespace TauCeti.AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] {p : 𝕜} {Y : Type*}

/-- A map on {lean}`AddCircle p`, regarded as a map on {lean}`𝕜`, is {lean}`p`-periodic. -/
theorem periodic_comp_coe (g : AddCircle p → Y) : Function.Periodic (fun t : 𝕜 => g t) p :=
  fun t => by simp only [AddCircle.coe_add_period]

variable [TopologicalSpace 𝕜] [TopologicalSpace Y]

/-- A continuous map on {lean}`AddCircle p`, regarded as a map on {lean}`𝕜`, is continuous. -/
theorem continuous_comp_coe (g : C(AddCircle p, Y)) : Continuous fun t : 𝕜 => g t :=
  g.continuous.comp (AddCircle.continuous_mk' p)

/-- Two continuous maps on {lean}`AddCircle p` are equal if they agree at every element of
{lean}`𝕜`. -/
theorem continuousMap_ext_coe {g g' : C(AddCircle p, Y)} (h : ∀ t : 𝕜, g t = g' t) : g = g' :=
  ContinuousMap.ext <| QuotientAddGroup.mk_surjective.forall.2 h

/-- A continuous family {lean}`M` of continuous maps on a locally compact {lean}`AddCircle p`, read
on {lean}`𝕜`, is jointly continuous in the parameter and the point of {lean}`𝕜`. -/
theorem continuous_uncurry_apply_coe [LocallyCompactSpace (AddCircle p)] {X : Type*}
    [TopologicalSpace X] {M : X → C(AddCircle p, Y)} (hM : Continuous M) :
    Continuous (Function.uncurry fun (x : X) (t : 𝕜) ↦ M x t) :=
  continuous_eval.comp ((hM.comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' p).comp continuous_snd))

end TauCeti.AddCircle

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] {p : 𝕜} {Y : Type*}

/-- The inverse of a bijection {lean}`e` of $`\mathbb{k} \times Y` that commutes with the
translation by {lean}`p` in the first coordinate commutes with it as well. -/
private theorem symm_add_period_of_lift (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    e.symm (x + p, y) = ((e.symm (x, y)).1 + p, (e.symm (x, y)).2) :=
  e.symm_apply_eq.2 (by rw [he, Prod.mk.eta, e.apply_symm_apply])

/-- If a map {lean}`g` of $`\mathbb{k} \times Y` commutes with the translation by {lean}`p` in the
first coordinate, then for each {lean}`y` the class of {lean}`g (x, y)` in {lean}`AddCircle p × Y`
is {lean}`p`-periodic in {lean}`x`. -/
private theorem periodic_prod_of_lift {g : 𝕜 × Y → 𝕜 × Y}
    (hg : ∀ (x : 𝕜) y, g (x + p, y) = ((g (x, y)).1 + p, (g (x, y)).2)) (y : Y) :
    Function.Periodic (fun x : 𝕜 ↦ (((g (x, y)).1 : AddCircle p), (g (x, y)).2)) p := fun x ↦ by
  simp [hg]

/-- A bijection {lean}`e` of $`\mathbb{k} \times Y` that commutes with the translation by {lean}`p`
in the first coordinate descends to a bijection of {lean}`AddCircle p × Y`
({forward}`AddCircle.prodEquivOfLift_coe`). -/
def prodEquivOfLift (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) :
    AddCircle p × Y ≃ AddCircle p × Y where
  toFun x := (periodic_prod_of_lift he x.2).lift x.1
  invFun x := (periodic_prod_of_lift (symm_add_period_of_lift e he) x.2).lift x.1
  left_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    simp
  right_inv := by
    rintro ⟨θ, y⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    simp

/-- The bijection {lean}`prodEquivOfLift e` sends the class of $`(x, y)` to the class of
{lean}`e (x, y)`. -/
@[simp]
theorem prodEquivOfLift_coe (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    prodEquivOfLift e he ((x : AddCircle p), y) = (((e (x, y)).1 : AddCircle p), (e (x, y)).2) := by
  simp [prodEquivOfLift]

/-- The inverse of {lean}`prodEquivOfLift e` sends the class of $`(x, y)` to the class of
{lean}`e.symm (x, y)`. -/
@[simp]
theorem prodEquivOfLift_symm_coe (e : 𝕜 × Y ≃ 𝕜 × Y)
    (he : ∀ (x : 𝕜) y, e (x + p, y) = ((e (x, y)).1 + p, (e (x, y)).2)) (x : 𝕜) (y : Y) :
    (prodEquivOfLift e he).symm ((x : AddCircle p), y) =
      (((e.symm (x, y)).1 : AddCircle p), (e.symm (x, y)).2) := by
  simp [prodEquivOfLift]

/-- A map between additive circles is continuous if it lifts to a continuous map between
the underlying groups. -/
theorem continuous_of_lift [TopologicalSpace 𝕜] {𝕜' : Type*} [AddCommGroup 𝕜']
    [TopologicalSpace 𝕜'] {q : 𝕜'} {φ : AddCircle p → AddCircle q}
    {F : 𝕜 → 𝕜'} (hF : Continuous F) (hφ : ∀ x : 𝕜, φ x = F x) : Continuous φ := by
  have hcomp : φ ∘ (↑) = ((↑) : 𝕜' → AddCircle q) ∘ F := funext hφ
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, hcomp]
  exact continuous_quotient_mk'.comp hF

/-- A map {lean}`AddCircle p × Y → AddCircle p × Y'` is continuous when it lifts along the
projections from $`\mathbb{k} \times Y` and $`\mathbb{k} \times Y'` to a continuous map
$`\mathbb{k} \times Y \to \mathbb{k} \times Y'`. -/
theorem continuous_prod_of_lift [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] {Y' : Type*}
    [TopologicalSpace Y] [TopologicalSpace Y'] {ψ : AddCircle p × Y → AddCircle p × Y'}
    {G : 𝕜 × Y → 𝕜 × Y'} (hG : Continuous G)
    (hψ : ∀ (x : 𝕜) y, ψ (x, y) = (((G (x, y)).1 : AddCircle p), (G (x, y)).2)) :
    Continuous ψ := by
  have hq : IsOpenQuotientMap (Prod.map ((↑) : 𝕜 → AddCircle p) (id : Y → Y)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  rw [← hq.continuous_comp_iff]
  convert (QuotientAddGroup.continuous_mk.prodMap continuous_id).comp hG using 1
  funext ⟨x, y⟩
  exact hψ x y

/-- *A periodic family on the circle.* A jointly continuous family $`f(x, y)`, {lean}`p`-periodic in
$`x`, descends to a continuous map on {lean}`AddCircle p × Y` ({forward}`AddCircle.liftProd_coe`).
-/
def liftProd [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y] {Z : Type*}
    [TopologicalSpace Z] (f : 𝕜 → Y → Z) (hf : Continuous (Function.uncurry f))
    (hper : ∀ y, Function.Periodic (f · y) p) : C(AddCircle p × Y, Z) where
  toFun q := (hper q.2).lift q.1
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : 𝕜 → AddCircle p) (id : Y → Y)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    exact hq.continuous_comp_iff.1 hf

/-- The descended family {lean}`liftProd f` sends the class of $`(x, y)` to {lean}`f x y`. -/
@[simp]
theorem liftProd_coe [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] (f : 𝕜 → Y → Z) (hf : Continuous (Function.uncurry f))
    (hper : ∀ y, Function.Periodic (f · y) p) (x : 𝕜) (y : Y) :
    liftProd f hf hper ((x : AddCircle p), y) = f x y :=
  (hper y).lift_coe x

/-- *A periodic family as a path of loops.* A jointly continuous map {lean}`g` on
$`Y \times \mathbb{k}`, {lean}`p`-periodic in the second variable, gives the continuous path
$`y \mapsto (x \mapsto g (y, x))` of continuous maps on {lean}`AddCircle p`
({forward}`AddCircle.liftCurry_apply_coe`). It is {name}`AddCircle.liftProd` with the factors
swapped, curried. -/
def liftCurry [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y] {Z : Type*}
    [TopologicalSpace Z] (g : Y × 𝕜 → Z) (hg : Continuous g)
    (hper : ∀ y x, g (y, x + p) = g (y, x)) : C(Y, C(AddCircle p, Z)) :=
  ((liftProd (fun x y ↦ g (y, x)) (hg.comp continuous_swap) hper).comp
    ContinuousMap.prodSwap).curry

/-- The loop {lean}`liftCurry g hg hper y` sends the class of {lean}`x` to {lean}`g (y, x)`. -/
@[simp]
theorem liftCurry_apply_coe [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] (g : Y × 𝕜 → Z) (hg : Continuous g)
    (hper : ∀ y x, g (y, x + p) = g (y, x)) (y : Y) (x : 𝕜) :
    liftCurry g hg hper y (x : AddCircle p) = g (y, x) :=
  liftProd_coe (fun x y ↦ g (y, x)) (hg.comp continuous_swap) hper x y

end AddCircle
