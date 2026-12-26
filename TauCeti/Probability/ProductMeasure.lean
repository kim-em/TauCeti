/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Topology.Instances.CantorSpace
-- Non-public: independence of disjoint coordinate blocks is used only inside the proofs.
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinite product measures: coordinate splitting and cylinders

For a family of probability measures $`\mu i` on measurable spaces $`X(i)`, the infinite product
measure {forward_lean (ns := MeasureTheory)}`Measure.infinitePi μ` on $`\prod_i X(i)` satisfies:

* *Splitting off a distinguished coordinate*
  ({forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_comp_of_injective`): the
  coordinate at $`a` and the coordinates $`j \mapsto x(f(j))` along an injective $`f` missing $`a`
  push {forward_lean (ns := MeasureTheory)}`Measure.infinitePi μ` to
  $`\mu(a) \otimes \operatorname{infinitePi}(j \mapsto \mu(f(j)))`. In particular
  ({forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_none_some`), for an index type
  {forward_lean}`Option ι`, reading $`x` as
  $`(x(\operatorname{none}), i \mapsto x(\operatorname{some}(i)))` pushes
  {forward_lean (ns := MeasureTheory)}`Measure.infinitePi μ` to
  $`\mu(\operatorname{none}) \otimes \operatorname{infinitePi}(i \mapsto \mu(\operatorname{some}(i)))`,
  the infinite-product analogue of Mathlib's {name}`MeasureTheory.Measure.pi_map_piOptionEquivProd`;
  for the index type $`\mathbb{N}`, reading $`x` as $`(x(0), n \mapsto x(n + 1))` pushes
  {forward_lean (ns := MeasureTheory)}`Measure.infinitePi μ` to
  $`\mu(0) \otimes \operatorname{infinitePi}(n \mapsto \mu(n + 1))`
  ({forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ`).
* *Splitting along a predicate*
  ({forward}`TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`):
  {name}`MeasurableEquiv.piEquivPiSubtypeProd` applied to $`X` and $`p` carries
  {forward_lean (ns := MeasureTheory)}`Measure.infinitePi μ` to the binary product of the two
  complementary sub-products, extending {name}`MeasureTheory.measurePreserving_piEquivPiSubtypeProd`
  from finite to arbitrary index types.
* *Unconditional finite-cylinder evaluation* ({forward}`TauCeti.infinitePi_pi'`):
  $`\operatorname{infinitePi}(\mu)\left(\prod_{i \in s} t(i)\right) = \prod_{i \in s} \mu(i)(t(i))`
  holds for every $`s`, a {name}`Finset` of indices in $`\iota` and arbitrary (not necessarily
  measurable) coordinate sets $`t(i)`, matching {name}`MeasureTheory.Measure.pi_pi` and
  {name}`MeasureTheory.Measure.prod_prod`.

The finite-cylinder formula gives positivity on nonempty open sets and the Haar property of
{name (full := MeasureTheory.Measure.infinitePi)}`Measure.infinitePi` without measurability
hypotheses on open sets
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.InfinitePi")}`MeasureTheory.Measure.infinitePi.isOpenPosMeasure`,
{name (scope := "TauCeti.MeasureTheory.Measure.Haar.InfinitePi")}`MeasureTheory.Measure.infinitePi.isHaarMeasure`).

## Main results

* {forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_comp_of_injective`: splitting off
  a coordinate $`a` from the coordinates read along an injective map that misses $`a`.
* {forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_none_some`: splitting off {name}`none` in
  {forward_lean}`Option ι`.
* {forward}`TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ`: splitting off $`0` in
  $`\mathbb{N}`.
* {forward}`TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure`: the product is
  $`0` unless every factor is a probability measure.
* {forward}`TauCeti.measurePreserving_piEquivPiSubtypeProd_infinitePi`: splitting along a predicate
  $`p`.
* {forward}`TauCeti.infinitePi_pi'`: unconditional finite-cylinder formula for
  {name (full := MeasureTheory.Measure.infinitePi)}`Measure.infinitePi`.
* {forward}`TauCeti.infinitePi_wordCylinder`: under the product of copies of $`P` on
  $`\mathbb{N} \to \alpha`, the sequences beginning with a word $`w` have mass
  $`\prod_{a \in w} P(\{a\})`, the product of $`P(\{a\})` over the letters $`a` of $`w` counted with
  multiplicity.
* {forward}`TauCeti.measurePreserving_infinitePi_comp_of_injective`: reindexing along an injective
  map sends {forward_lean (ns := MeasureTheory)}`Measure.infinitePi P` to the product of the
  reindexed family.
* {forward}`TauCeti.measurePreserving_piecewise_infinitePi`: keeping the coordinates of one sample
  on a set $`s` and taking those of an independent sample off $`s` preserves
  {forward_lean (ns := MeasureTheory)}`Measure.infinitePi P`.
* {forward}`TauCeti.measurePreserving_finset_piecewise_infinitePi`: the same for a finite set of
  indices, with {name}`Finset.piecewise`.
* {forward}`TauCeti.infinitePi_iInter_preimage_reindex_eq_prod_cylinder`: the product formula for
  the measure of an intersection of cylinders reindexed along injective maps onto pairwise disjoint
  blocks of coordinates.
* {forward}`TauCeti.infinitePi_inter_preimage_shift_eq_mul`: for $`\mathbb{N}`-indexed coordinates,
  an event of the first $`s` coordinates and the shift by $`s` places of a null measurable event are
  independent.
* {forward}`TauCeti.infinitePi_real_setOf_mem_and_mem`: two distinct coordinates are independent.
* {forward}`TauCeti.infinitePi_uniformOn_univ_pi_singleton`: independent uniform coordinates on a
  finite type $`\alpha` take prescribed values on a finite set $`s` with probability
  $`\left(\operatorname{card}(\alpha)^{-1}\right)^{\# s}`.
* {forward}`TauCeti.infinitePi_uniformOn_univ_setOf_forall_eq_le`: independent uniform coordinates
  are constant on a finite set $`s` with probability at most
  $`\operatorname{card}(\alpha) \cdot \left(\operatorname{card}(\alpha)^{-1}\right)^{\# s}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

namespace Measure

/-- The product {lean}`Measure.infinitePi μ` is $`0` unless every $`\mu i` is a probability measure.
-/
theorem infinitePi_of_not_isProbabilityMeasure {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (h : ¬ ∀ i, IsProbabilityMeasure (μ i)) : Measure.infinitePi μ = 0 := by
  rw [Measure.infinitePi, dite_eq_right h]

/-- *Splitting off one coordinate of an infinite product measure.* Under the product of probability
measures, the coordinate at {lean}`a` and the family of coordinates $`j \mapsto x(f(j))` read along
an injective {lean}`f` that misses {lean}`a` are independent, with laws {lean}`μ a` and the product
of the $`\mu(f(j))`. -/
theorem infinitePi_map_eval_prod_comp_of_injective {ι κ : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {a : ι} {f : κ → ι} (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    (Measure.infinitePi μ).map (fun x => (x a, fun j => x (f j)))
      = (μ a).prod (Measure.infinitePi fun j => μ (f j)) := by
  -- The two pieces read the disjoint coordinate blocks `{a}` and `range f`.
  have hf' : Measurable[TauCeti.Probability.blockSigma (fun i (x : ∀ i, X i) => x i)
      (Set.range f)] fun x : ∀ i, X i => fun j => x (f j) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma _ _) _ _ fun j =>
      TauCeti.Probability.measurable_blockSigma_of_mem ⟨j, rfl⟩
  have hind : IndepFun (fun x : ∀ i, X i => x a) (fun x j => x (f j))
      (Measure.infinitePi μ) :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id).precomp
        Subtype.val_injective)
      (fun i _ => measurable_pi_apply i) (Set.disjoint_singleton_left.mpr ha)
      (TauCeti.Probability.measurable_blockSigma_of_mem rfl) hf'
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (Measurable.of_eval fun j => measurable_pi_apply (f j)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj hf]

/-- *Splitting off the coordinate {name}`none` of an infinite product measure.* Under the product of
probability measures indexed by {lean}`Option ι`, the coordinate at {name}`none` and the family of
coordinates at {forward_lean}`some i` are independent, with laws {lean}`μ none` and the product of
the $`\mu(\operatorname{some}(i))`. -/
@[simp]
theorem infinitePi_map_none_some {ι : Type*} {X : Option ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun x => (x none, fun i => x (some i)))
      = (μ none).prod (Measure.infinitePi fun i => μ (some i)) :=
  infinitePi_map_eval_prod_comp_of_injective μ (Option.some_injective ι) (by simp)

/-- *Splitting off the first coordinate of an infinite product measure over $`\mathbb{N}`.* Under
the product of probability measures indexed by $`\mathbb{N}`, the coordinate $`0` and the shifted
sequence $`n \mapsto x(n + 1)` are independent, with laws {lean}`μ 0` and the product of the
$`\mu (n + 1)`. -/
@[simp]
theorem infinitePi_map_zero_succ {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] :
    (Measure.infinitePi μ).map (fun x => (x 0, fun n => x (n + 1)))
      = (μ 0).prod (Measure.infinitePi fun n => μ (n + 1)) :=
  infinitePi_map_eval_prod_comp_of_injective μ (add_left_injective 1) (by simp)

end Measure

end MeasureTheory

section SplitAndCylinder

open _root_.MeasureTheory.Measure Set
open scoped Topology

universe u v

variable {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]

/-- Splitting coordinates along a predicate {lean}`p` via
{name}`MeasurableEquiv.piEquivPiSubtypeProd` carries an infinite product of probability measures to
the product of the two complementary infinite product measures. -/
theorem measurePreserving_piEquivPiSubtypeProd_infinitePi
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd X p) (infinitePi μ)
      ((infinitePi fun i : {i // p i} ↦ μ i.val).prod
        (infinitePi fun i : {i // ¬ p i} ↦ μ i.val)) :=
  ⟨(MeasurableEquiv.piEquivPiSubtypeProd X p).measurable, by
    have hfun : (MeasurableEquiv.piEquivPiSubtypeProd X p :
        (∀ i, X i) → (∀ i : {i // p i}, X i.val) × (∀ i : {i // ¬ p i}, X i.val)) =
        fun x ↦ ({i | p i}.domRestrict x, {i | ¬ p i}.domRestrict x) := by
      funext x
      exact Prod.ext
        (funext fun i ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd_apply])
        (funext fun i ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd_apply])
    rw [hfun]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict μ (S := {i | p i})
      (T := {i | ¬ p i}) disjoint_compl_right⟩

/-- The infinite product measure of a finite cylinder {lean}`(s : Set ι).pi t` is
{lean}`∏ i ∈ s, μ i (t i)` without any measurability assumption on the coordinate sets $`t(i)`,
matching {name}`Measure.pi_pi` and {name}`Measure.prod_prod`. -/
@[simp]
theorem infinitePi_pi' (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (t : ∀ i, Set (X i)) :
    infinitePi μ ((s : Set ι).pi t) = ∏ i ∈ s, μ i (t i) := by
  classical
  let e₀ := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ s)
  have hmp := (measurePreserving_piEquivPiSubtypeProd_infinitePi μ (· ∈ s)).symm e₀
  have hpre : e₀.symm ⁻¹' (s : Set ι).pi t = (Set.univ.pi fun i : s ↦ t i.val) ×ˢ Set.univ := by
    rw [← MeasurableEquiv.coe_toEquiv_symm, ← Set.univ_pi_ite]
    dsimp only [e₀, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [Equiv.preimage_piEquivPiSubtypeProd_symm_pi]
    congr 1
    · congr 1
      funext i
      exact ite_eq_left i.property
    · trans Set.univ.pi fun _ : {i // i ∉ s} ↦ (Set.univ : Set (X _))
      · congr 1
        funext j
        exact ite_eq_right j.property
      · exact Set.pi_univ _
  rw [← hmp.map_eq, MeasurableEquiv.map_apply, hpre, prod_prod, measure_univ, mul_one,
    infinitePi_eq_pi, pi_pi, Finset.univ_eq_attach,
    Finset.prod_attach s fun i ↦ μ i (t i)]

end SplitAndCylinder

/-- Under the product of copies of a probability measure {lean}`P` on $`\mathbb{N} \to \alpha`, the
word cylinder of {lean}`w`, the set of sequences beginning with {lean}`w`, has mass the product of
the masses $`P(\{a\})` of the letters of {lean}`w`, counted with multiplicity. -/
theorem infinitePi_wordCylinder {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (w : List α) :
    Measure.infinitePi (fun _ : ℕ ↦ P) (PiNat.wordCylinder w) = (w.map fun a ↦ P {a}).prod := by
  have hw : PiNat.wordCylinder w = ((Finset.range w.length : Finset ℕ) : Set ℕ).pi
      fun k ↦ if h : k < w.length then {w[k]} else Set.univ := by
    ext y
    simp +contextual [PiNat.mem_wordCylinder_iff]
  rw [hw, infinitePi_pi', Finset.prod_range]
  simp only [Fin.is_lt, dite_true]
  exact Fin.prod_univ_fun_getElem w fun a ↦ P {a}

/-- *Reindexing along an injective map preserves product measures.* For probability measures $`P(i)`
and an injective $`f : \alpha \to \iota`, the map $`\omega \mapsto (a \mapsto \omega(f(a)))` sends
$`\prod_i P(i)` to $`\prod_a P(f(a))`. -/
theorem measurePreserving_infinitePi_comp_of_injective {α ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    {f : α → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (ω : ∀ i, X i) a => ω (f a)) (Measure.infinitePi P)
      (Measure.infinitePi fun a => P (f a)) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- *Resampling the coordinates off a set preserves product measures.* For probability measures
$`P(i)` and a set {lean}`s` of indices, if $`x` and $`y` are independent with law $`\prod_i P(i)`,
then the point {name}`Set.piecewise` of $`s`, $`x` and $`y`, which agrees with $`x` on {lean}`s` and
with $`y` off {lean}`s`, again has law $`\prod_i P(i)`. -/
theorem measurePreserving_piecewise_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) ↦ s.piecewise z.1 z.2)
      ((Measure.infinitePi P).prod (Measure.infinitePi P)) (Measure.infinitePi P) := by
  let f : ∀ i, X i × X i → X i := fun i ↦ if i ∈ s then Prod.fst else Prod.snd
  have hf : ∀ i, Measurable (f i) := fun i ↦ by
    by_cases hi : i ∈ s <;> simp only [f, hi, ite_true, ite_false] <;> fun_prop
  have hcomp : (fun z : (∀ i, X i) × (∀ i, X i) ↦ s.piecewise z.1 z.2) =
      (fun w : ∀ i, X i × X i ↦ fun i ↦ f i (w i)) ∘ fun z i ↦ (z.1 i, z.2 i) := by
    funext z i
    by_cases hi : i ∈ s <;> simp [f, Set.piecewise, hi]
  have hpair : Measurable fun z : (∀ i, X i) × (∀ i, X i) ↦ fun i ↦ (z.1 i, z.2 i) := by
    fun_prop
  have hmix : Measurable fun w : ∀ i, X i × X i ↦ fun i ↦ f i (w i) :=
    Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
  refine ⟨hcomp ▸ hmix.comp hpair, ?_⟩
  rw [hcomp, ← Measure.map_map hmix hpair, Measure.infinitePi_prod_infinitePi,
    Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [f, hi]

/-- *Resampling the coordinates off a finite set preserves product measures.* The form of
{name}`TauCeti.measurePreserving_piecewise_infinitePi` for {name}`Finset.piecewise`. -/
theorem measurePreserving_finset_piecewise_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (F : Finset ι) [∀ i, Decidable (i ∈ F)] :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) ↦ F.piecewise z.1 z.2)
      ((Measure.infinitePi P).prod (Measure.infinitePi P)) (Measure.infinitePi P) := by
  simpa only [Finset.piecewise_coe] using measurePreserving_piecewise_infinitePi P (F : Set ι)

/-- *Product formula for reindexed cylinders over disjoint blocks.* Let $`e i : \iota \to \iota` be
injective and let the blocks $`e(i)(I(i))` of finite sets of indices $`I(i)` be pairwise disjoint.
Then under the product $`\nu^{\otimes\iota}` of a probability measure {lean}`ν`, the measure of the
intersection over $`i` of the events that $`j \mapsto x(e(i)(j))` on $`I(i)` lies in a measurable
$`s(i)` is the product of the measures of the cylinders over $`s(i)`. -/
theorem infinitePi_iInter_preimage_reindex_eq_prod_cylinder {ι κ S : Type*} [Fintype κ]
    [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] {e : κ → ι → ι}
    (he : ∀ i, Function.Injective (e i)) {I : κ → Finset ι}
    (hdisj : Pairwise (Function.onFun Disjoint fun i ↦ e i '' (I i : Set ι)))
    {s : ∀ i, Set (I i → S)} (hs : ∀ i, MeasurableSet (s i)) :
    Measure.infinitePi (fun _ ↦ ν) (⋂ i, (fun (x : ι → S) (j : I i) ↦ x (e i j)) ⁻¹' s i) =
      ∏ i, Measure.infinitePi (fun _ ↦ ν) (cylinder (I i) (s i)) := by
  have hind := (Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ ν)).iIndep_blockSigma
    (B := fun i ↦ e i '' (I i : Set ι)) (fun _ _ _ ↦ measurable_pi_apply _) hdisj
  -- The event for `i` reads only the coordinates in the block `e i '' I i`.
  have hmeas (i : κ) :
      MeasurableSet[Probability.blockSigma (fun j (x : ι → S) ↦ x j) (e i '' (I i : Set ι))]
        ((fun (x : ι → S) (j : I i) ↦ x (e i j)) ⁻¹' s i) :=
    @Measurable.of_eval _ _ _ (Probability.blockSigma (fun j (x : ι → S) ↦ x j)
      (e i '' (I i : Set ι))) _ _ (fun j : I i ↦
        Probability.measurable_blockSigma_of_mem (Z := fun j (x : ι → S) ↦ x j)
          (Set.mem_image_of_mem _ (Finset.mem_coe.2 j.property))) _ (hs i)
  rw [hind.meas_iInter hmeas]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν) (he i)).measure_preimage
      (MeasurableSet.cylinder _ (hs i)).nullMeasurableSet

/-- *Prefix events and shifted events are independent.* Under the product of copies of a measure
{lean}`ρ` indexed by $`\mathbb{N}`, an event {lean}`A` that depends only on the first {lean}`s`
coordinates and the preimage of a null measurable event {lean}`B` under the shift by {lean}`s`
places are independent. -/
theorem infinitePi_inter_preimage_shift_eq_mul {ξ : Type*} [MeasurableSpace ξ] {ρ : Measure ξ}
    {s : ℕ} {A B : Set (ℕ → ξ)} (hA : ∀ u v, (∀ k < s, u k = v k) → (u ∈ A ↔ v ∈ A))
    (hB : NullMeasurableSet B (Measure.infinitePi fun _ : ℕ => ρ)) :
    Measure.infinitePi (fun _ : ℕ => ρ) (A ∩ (fun u k => u (s + k)) ⁻¹' B) =
      Measure.infinitePi (fun _ : ℕ => ρ) A * Measure.infinitePi (fun _ : ℕ => ρ) B := by
  by_cases hρ : IsProbabilityMeasure ρ
  swap
  · simp [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure (μ := fun _ : ℕ => ρ)
      fun h => hρ (h 0)]
  have : Nonempty ξ := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨w₀⟩ : Nonempty ({k // ¬ k < s} → ξ) := inferInstance
  have he := (measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ : ℕ => ρ) (· < s)).symm
  have hsh : MeasurePreserving (fun (w : {k // ¬ k < s} → ξ) k => w ⟨s + k, by omega⟩)
      (Measure.infinitePi fun _ => ρ) (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective (fun _ => ρ)
      (f := fun k : ℕ => (⟨s + k, by omega⟩ : {k // ¬ k < s})) fun _ _ h =>
        add_left_cancel (congrArg Subtype.val h)
  -- The event `A` sees only the first block, and the shift sees only the second block.
  have hfst : ∀ a w, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w) ∈
      A ↔ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A :=
    fun a w => hA _ _ fun k hk => by
      simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk]
  have hsnd : ∀ a w, (fun k => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ)
      (· < s)).symm (a, w) (s + k)) = fun k => w ⟨s + k, by omega⟩ := fun a w => by
    funext k
    simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hrect : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm ⁻¹'
      (A ∩ (fun u k => u (s + k)) ⁻¹' B) =
      {a | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A} ×ˢ
        ((fun w k => w ⟨s + k, by omega⟩) ⁻¹' B) := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hfst a w,
      hsnd a w]
  have hrectA : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm ⁻¹' A =
      {a | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ξ) (· < s)).symm (a, w₀) ∈ A} ×ˢ
        Set.univ := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, hfst a w]
  rw [← he.measure_preimage_equiv (A ∩ _), ← he.measure_preimage_equiv A, hrect, hrectA,
    Measure.prod_prod, Measure.prod_prod, hsh.measure_preimage hB, measure_univ, mul_one]

/-- *Two distinct coordinates of an infinite product measure are independent*: the event
{lean}`{ε : ∀ i, X i | ε i ∈ a ∧ ε j ∈ b}` has mass {lean}`μ i a * μ j b`. -/
theorem infinitePi_real_setOf_mem_and_mem {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) {a : Set (X i)} {b : Set (X j)} (ha : MeasurableSet a)
    (hb : MeasurableSet b) :
    (Measure.infinitePi μ).real {ε | ε i ∈ a ∧ ε j ∈ b} = (μ i).real a * (μ j).real b := by
  have hmp : MeasurePreserving (fun ε : ∀ i, X i => (ε i, ε j)) (Measure.infinitePi μ)
      ((μ i).prod (μ j)) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod hij⟩
  have hset : {ε : ∀ i, X i | ε i ∈ a ∧ ε j ∈ b} = (fun ε => (ε i, ε j)) ⁻¹' (a ×ˢ b) := by
    ext
    simp
  rw [hset, hmp.measureReal_preimage (ha.prod hb).nullMeasurableSet, measureReal_prod_prod]

section UniformCoordinates

variable {ι α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- *Uniform coordinates on a finite cylinder.* Under independent uniform coordinates on a finite
type {lean}`α`, the coordinates in a finite set {lean}`s` take prescribed values $`b(i)` with
probability $`\left(\operatorname{card}(\alpha)^{-1}\right)^{\# s}`. -/
theorem infinitePi_uniformOn_univ_pi_singleton (s : Finset ι) (b : ι → α) :
    Measure.infinitePi (fun _ : ι => uniformOn (Set.univ : Set α))
        ((s : Set ι).pi fun i => {b i}) = (Fintype.card α : ℝ≥0∞)⁻¹ ^ s.card := by
  rw [infinitePi_pi', ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div]

/-- *Uniform coordinates are rarely constant.* Under independent uniform coordinates on a finite
type {lean}`α`, the event that the coordinates are constant on a finite set {lean}`s` has
probability at most
$`\operatorname{card}(\alpha) \cdot \left(\operatorname{card}(\alpha)^{-1}\right)^{\# s}`. -/
theorem infinitePi_uniformOn_univ_setOf_forall_eq_le (s : Finset ι) :
    Measure.infinitePi (fun _ : ι => uniformOn (Set.univ : Set α))
        {ω | ∃ a, ∀ i ∈ s, ω i = a} ≤ Fintype.card α * (Fintype.card α : ℝ≥0∞)⁻¹ ^ s.card := by
  have hset : {ω : ι → α | ∃ a, ∀ i ∈ s, ω i = a} = ⋃ a : α, (s : Set ι).pi fun _ => {a} := by
    ext ω
    simp [Set.mem_pi]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  simp_rw [infinitePi_uniformOn_univ_pi_singleton s fun _ => _]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end UniformCoordinates

end TauCeti
