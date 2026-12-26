/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.Topology.Bases
import TauCeti.Topology.Compactness.Perfect
import TauCeti.Topology.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Perfect and Cantor antichains of an equivalence relation

Let $`E` be an equivalence relation on a topological space $`X` and $`A \subseteq X`. Dichotomy
theorems for equivalence relations, such as Silver's theorem, conclude that $`E` either has few
classes on $`A` or has a large family of pairwise inequivalent points there:

* {forward}`Setoid.HasCantorAntichainOn` for $`E` and $`A`: a continuous map of Cantor space
  {lean}`ℕ → Bool` into $`A` sending distinct points to $`E`-inequivalent points. It is
  automatically injective, by reflexivity of $`E`.
* {forward}`Setoid.HasPerfectAntichainOn` for $`E` and $`A`: a nonempty perfect subset of $`A` of
  pairwise $`E`-inequivalent points.
* {forward}`Setoid.IsThinOn` for $`E` and $`A`: there is no perfect antichain.

Builders produce the Cantor form; ambient statements use the perfect form. In a Hausdorff space a
Cantor antichain gives a perfect antichain, its range; in a completely metrizable space a perfect
antichain gives a Cantor antichain, through {name}`Perfect.exists_nat_bool_injection`. In particular
the two agree on Polish spaces.

A Cantor antichain on $`A` gives at least continuum many classes, both of $`E` and of its
restriction to $`A`, the {name}`Setoid.comap` of $`E` along the inclusion $`A \to X`. The
restriction is reached through {forward}`Setoid.hasCantorAntichainOn_subtype_iff`, which passes
Cantor antichains between $`A` and the whole subtype $`\{x : X \mid x \in A\}`. A second-countable
$`T_0` space, in particular a Polish space, has at most continuum many points, so there the number
of classes is exactly $`\mathfrak{c}`.

In a compact Hausdorff space a perfect antichain also gives at least continuum many classes,
without any metrizability assumption
({forward}`Setoid.HasPerfectAntichainOn.continuum_le_mk_quotient_comap`).

On a Polish space, Cantor antichains are the same as uncountable Borel sets of pairwise inequivalent
points: the range of a Cantor antichain is compact, and the perfect set theorem for Borel sets
extracts a Cantor antichain from such a set. Since a measurable embedding moves Borel sets to Borel
sets, Cantor antichains and thinness transport along a measurable embedding $`g : X \to Y` of Polish
spaces that pulls an equivalence relation $`F` on $`Y` back to $`E`, with no Borel hypothesis on
$`A`, $`E` or $`F`. This is how antichains built in one Polish space, for example a space of codes,
are carried to another. Perfect antichains transport along any homeomorphism pulling $`F` back to
$`E`, with no hypothesis on the spaces.

## Main definitions

* {forward}`Setoid.HasCantorAntichainOn`, {forward}`Setoid.HasPerfectAntichainOn`,
  {forward}`Setoid.IsThinOn`.

## Main results

* {forward}`Setoid.HasCantorAntichainOn.mono`, {forward}`Setoid.HasCantorAntichainOn.mono_relation`
  and their perfect and thin counterparts: monotonicity in the ambient set and in the relation.
* {forward}`Setoid.HasCantorAntichainOn.mono_topology`: a Cantor antichain for a finer topology is
  one for a coarser topology.
* {forward}`Setoid.hasCantorAntichainOn_subtype_iff`: Cantor antichains on $`A` and on the
  subtype $`\{x : X \mid x \in A\}`.
* {forward}`Setoid.HasCantorAntichainOn.continuum_le_mk_quotient` and
  {forward}`Setoid.HasCantorAntichainOn.continuum_le_mk_quotient_comap`: at least continuum many
  classes, of $`E` and of its restriction to $`A`.
* {forward}`Setoid.HasCantorAntichainOn.mk_quotient_eq_continuum` and
  {forward}`Setoid.HasCantorAntichainOn.mk_quotient_comap_eq_continuum`: exactly continuum many
  classes in a second-countable $`T_0` space, such as a Polish space.
* {forward}`Setoid.HasCantorAntichainOn.hasPerfectAntichainOn` (Hausdorff spaces),
  {forward}`Setoid.HasPerfectAntichainOn.hasCantorAntichainOn` (completely metrizable spaces) and
  {forward}`Setoid.hasCantorAntichainOn_iff_hasPerfectAntichainOn`.
* {forward}`Setoid.HasCantorAntichainOn.exists_measurableSet` and
  {forward}`Setoid.hasCantorAntichainOn_iff_exists_measurableSet`: Cantor antichains and uncountable
  Borel antichains.
* {forward}`Setoid.hasCantorAntichainOn_image_iff`, {forward}`Setoid.isThinOn_image_iff`: transport
  along measurable embeddings of Polish spaces.
* {forward}`Setoid.hasPerfectAntichainOn_image_homeomorph_iff`: transport of perfect antichains
  along homeomorphisms of arbitrary topological spaces.

## References

* Ported from [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at
  commit
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  [InfinitaryLogic/Descriptive/PerfectAntichain.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Descriptive/PerfectAntichain.lean).
* Divergences from that source: the predicates are in the {name}`Setoid` namespace; relation
  monotonicity uses Mathlib's order on setoids; the subtype bridge is an equivalence, with the
  continuum bound for the quotient of the subtype; the perfect-to-Cantor direction assumes a
  completely metrizable topology rather than a complete metric.
* {forward}`Setoid.hasCantorAntichainOn_image_iff` and {forward}`Setoid.isThinOn_image_iff` are
  stated as in
  [InfinitaryLogic/Descriptive/AntichainTransport.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Descriptive/AntichainTransport.lean)
  of [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at the same
  commit, which moves the witness as an uncountable Borel set and re-extracts a Cantor copy. Here
  that argument is factored through {forward}`Setoid.hasCantorAntichainOn_iff_exists_measurableSet`.
* A. S. Kechris, _Classical Descriptive Set Theory_, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 13.6 (the perfect set theorem for Borel sets, used to extract Cantor
  antichains from Borel antichains).
-/

public section

open Cardinal Set Topology

universe u

namespace Setoid

variable {X : Type u} [TopologicalSpace X]

/-- {lean}`A` carries a *Cantor antichain* for {lean}`E`: a continuous map of Cantor space into
{lean}`A` whose distinct points have {lean}`E`-inequivalent images. -/
def HasCantorAntichainOn (E : Setoid X) (A : Set X) : Prop :=
  ∃ f : (ℕ → Bool) → X, Continuous f ∧ (∀ a, f a ∈ A) ∧ ∀ a b, a ≠ b → ¬ E (f a) (f b)

/-- {lean}`A` carries a *perfect antichain* for {lean}`E`: a nonempty perfect subset of {lean}`A`
whose points are pairwise {lean}`E`-inequivalent. -/
def HasPerfectAntichainOn (E : Setoid X) (A : Set X) : Prop :=
  ∃ P : Set X, Perfect P ∧ P.Nonempty ∧ P ⊆ A ∧ ∀ x ∈ P, ∀ y ∈ P, E x y → x = y

/-- {lean}`A` is *thin* for {lean}`E`: it carries no perfect antichain. -/
def IsThinOn (E : Setoid X) (A : Set X) : Prop :=
  ¬ E.HasPerfectAntichainOn A

variable {E F : Setoid X} {A B : Set X}

/-- Unfolding lemma for {name}`Setoid.HasCantorAntichainOn`. -/
theorem hasCantorAntichainOn_iff : E.HasCantorAntichainOn A ↔
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ (∀ a, f a ∈ A) ∧ ∀ a b, a ≠ b → ¬ E (f a) (f b) :=
  Iff.rfl

/-- Unfolding lemma for {name}`Setoid.HasPerfectAntichainOn`. -/
theorem hasPerfectAntichainOn_iff : E.HasPerfectAntichainOn A ↔
    ∃ P : Set X, Perfect P ∧ P.Nonempty ∧ P ⊆ A ∧ ∀ x ∈ P, ∀ y ∈ P, E x y → x = y :=
  Iff.rfl

/-- Unfolding lemma for {name}`Setoid.IsThinOn`. -/
theorem isThinOn_iff : E.IsThinOn A ↔ ¬ E.HasPerfectAntichainOn A :=
  Iff.rfl

/-! # Monotonicity -/

/-- A Cantor antichain on {lean}`A` is one on every superset of {lean}`A`. -/
theorem HasCantorAntichainOn.mono (h : E.HasCantorAntichainOn A) (hAB : A ⊆ B) :
    E.HasCantorAntichainOn B :=
  let ⟨f, hf, hA, hE⟩ := h
  ⟨f, hf, fun a => hAB (hA a), hE⟩

/-- A perfect antichain on {lean}`A` is one on every superset of {lean}`A`. -/
theorem HasPerfectAntichainOn.mono (h : E.HasPerfectAntichainOn A) (hAB : A ⊆ B) :
    E.HasPerfectAntichainOn B :=
  let ⟨P, hP, hne, hPA, hE⟩ := h
  ⟨P, hP, hne, hPA.trans hAB, hE⟩

/-- A subset of a thin set is thin. -/
theorem IsThinOn.anti (h : E.IsThinOn B) (hAB : A ⊆ B) : E.IsThinOn A :=
  fun hA => h (hA.mono hAB)

/-- A Cantor antichain for a coarser relation {lean}`F` is one for the finer relation {lean}`E`. -/
theorem HasCantorAntichainOn.mono_relation (hEF : E ≤ F) (h : F.HasCantorAntichainOn A) :
    E.HasCantorAntichainOn A :=
  let ⟨f, hf, hA, hF⟩ := h
  ⟨f, hf, hA, fun a b hab hE => hF a b hab (hEF hE)⟩

/-- A perfect antichain for a coarser relation {lean}`F` is one for the finer relation {lean}`E`. -/
theorem HasPerfectAntichainOn.mono_relation (hEF : E ≤ F) (h : F.HasPerfectAntichainOn A) :
    E.HasPerfectAntichainOn A :=
  let ⟨P, hP, hne, hPA, hF⟩ := h
  ⟨P, hP, hne, hPA, fun x hx y hy hE => hF x hx y hy (hEF hE)⟩

/-- A set thin for a finer relation {lean}`E` is thin for every coarser relation {lean}`F`. -/
theorem IsThinOn.mono_relation (hEF : E ≤ F) (h : E.IsThinOn A) : F.IsThinOn A :=
  fun hF => h (hF.mono_relation hEF)

omit [TopologicalSpace X] in
/-- A Cantor antichain for a finer topology {lean}`t` is one for every coarser topology {lean}`t'`:
a witness continuous into {lean}`t` remains continuous into {lean}`t'`. This carries witnesses built
in a finer, for example Polish, topology back to the original one. -/
theorem HasCantorAntichainOn.mono_topology {t t' : TopologicalSpace X} (htt' : t ≤ t')
    (h : @HasCantorAntichainOn X t E A) : @HasCantorAntichainOn X t' E A :=
  let ⟨f, hf, hA, hE⟩ := h
  ⟨f, continuous_le_rng htt' hf, hA, hE⟩

/-! # Injectivity, subtypes and the number of classes -/

/-- A Cantor antichain is injective: equal images are equivalent, by reflexivity. The witness keeps
its antichain property. -/
theorem HasCantorAntichainOn.exists_injective (h : E.HasCantorAntichainOn A) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ range f ⊆ A ∧ Function.Injective f ∧
      ∀ a b, a ≠ b → ¬ E (f a) (f b) :=
  let ⟨f, hf, hA, hE⟩ := h
  ⟨f, hf, range_subset_iff.2 hA,
    fun a b hab => by_contra fun hne => hE a b hne (hab ▸ E.refl _), hE⟩

/-- *The subtype bridge.* {lean}`A` carries a Cantor antichain for {lean}`E` exactly when the whole
subtype {lean}`↥A` carries one for the restriction of {lean}`E` to {lean}`A`. -/
theorem hasCantorAntichainOn_subtype_iff :
    (E.comap ((↑) : A → X)).HasCantorAntichainOn univ ↔ E.HasCantorAntichainOn A := by
  constructor
  · rintro ⟨f, hf, -, hE⟩
    exact ⟨fun a => f a, continuous_subtypeVal.comp hf, fun a => (f a).property, hE⟩
  · rintro ⟨f, hf, hA, hE⟩
    exact ⟨fun a => ⟨f a, hA a⟩, hf.subtype_mk _, fun _ => trivial, hE⟩

/-- *At least continuum many classes.* If {lean}`A` carries a Cantor antichain for {lean}`E`, then
{lean}`E` has at least continuum many classes. -/
theorem HasCantorAntichainOn.continuum_le_mk_quotient (h : E.HasCantorAntichainOn A) :
    𝔠 ≤ #(Quotient E) := by
  obtain ⟨f, -, -, hE⟩ := h
  have hinj : Function.Injective fun a : ℕ → Bool => (Quotient.mk E (f a)) :=
    fun a b hab => by_contra fun hne => hE a b hne (Quotient.exact hab)
  simpa using lift_mk_le_lift_mk_of_injective hinj

/-- *At least continuum many classes on {lean}`A`.* If {lean}`A` carries a Cantor antichain for
{lean}`E`, then the restriction of {lean}`E` to {lean}`A` has at least continuum many classes. -/
theorem HasCantorAntichainOn.continuum_le_mk_quotient_comap (h : E.HasCantorAntichainOn A) :
    𝔠 ≤ #(Quotient (E.comap ((↑) : A → X))) :=
  (hasCantorAntichainOn_subtype_iff.2 h).continuum_le_mk_quotient

/-- A perfect antichain in a compact Hausdorff space gives at least continuum many classes of
the restricted equivalence relation, without a metrizability assumption. -/
theorem HasPerfectAntichainOn.continuum_le_mk_quotient_comap [CompactSpace X] [T2Space X]
    (h : E.HasPerfectAntichainOn A) : 𝔠 ≤ #(Quotient (E.comap ((↑) : A → X))) := by
  obtain ⟨P, hP, hne, hPA, hE⟩ := h
  let f : P → Quotient (E.comap ((↑) : A → X)) :=
    fun x => Quotient.mk _ ⟨x.val, hPA x.property⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (hE x x.property y y.property
      (Quotient.exact (s := E.comap ((↑) : A → X)) hxy))
  exact (hP.continuum_le_mk_of_isCompact hne hP.isClosed.isCompact).trans (mk_le_of_injective hf)

/-- *Exactly continuum many classes.* In a second-countable $`T_0` space, in particular a Polish
space, a Cantor antichain on {lean}`A` for {lean}`E` gives {lean}`E` exactly continuum many classes.
-/
theorem HasCantorAntichainOn.mk_quotient_eq_continuum [SecondCountableTopology X] [T0Space X]
    (h : E.HasCantorAntichainOn A) : #(Quotient E) = 𝔠 :=
  (mk_quotient_le.trans (TauCeti.mk_le_continuum_of_secondCountableTopology X)).antisymm
    h.continuum_le_mk_quotient

/-- *Exactly continuum many classes on {lean}`A`.* In a second-countable $`T_0` space, in particular
a Polish space, a Cantor antichain on {lean}`A` for {lean}`E` gives the restriction of {lean}`E` to
{lean}`A` exactly continuum many classes. -/
theorem HasCantorAntichainOn.mk_quotient_comap_eq_continuum [SecondCountableTopology X]
    [T0Space X] (h : E.HasCantorAntichainOn A) :
    #(Quotient (E.comap ((↑) : A → X))) = 𝔠 :=
  (hasCantorAntichainOn_subtype_iff.2 h).mk_quotient_eq_continuum

/-! # Cantor antichains and perfect antichains -/

/-- *A Cantor antichain is a perfect antichain* in a Hausdorff space: its range is closed, as
the continuous injective image of a compact space, and has no isolated points. -/
theorem HasCantorAntichainOn.hasPerfectAntichainOn [T2Space X] (h : E.HasCantorAntichainOn A) :
    E.HasPerfectAntichainOn A := by
  obtain ⟨f, hf, hA, hinj, hE⟩ := h.exists_injective
  refine ⟨range f, (hf.isClosedEmbedding hinj).perfect_range.2 inferInstance,
    ⟨_, mem_range_self fun _ => false⟩, hA, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  by_contra hne
  exact hE a b (fun h => hne (congrArg f h)) hab

/-- *A perfect antichain gives a Cantor antichain* in a completely metrizable space, through
the Cantor injection of a nonempty perfect set. -/
theorem HasPerfectAntichainOn.hasCantorAntichainOn [TopologicalSpace.IsCompletelyMetrizableSpace X]
    (h : E.HasPerfectAntichainOn A) : E.HasCantorAntichainOn A := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨P, hP, hne, hPA, hE⟩ := h
  obtain ⟨f, hfP, hf, hinj⟩ := hP.exists_nat_bool_injection hne
  exact ⟨f, hf, fun a => hPA (hfP (mem_range_self a)),
    fun a b hab hab' => hab (hinj (hE _ (hfP (mem_range_self a)) _ (hfP (mem_range_self b)) hab'))⟩

/-- In a completely metrizable space, in particular a Polish space, Cantor antichains and perfect
antichains exist together. -/
theorem hasCantorAntichainOn_iff_hasPerfectAntichainOn
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    E.HasCantorAntichainOn A ↔ E.HasPerfectAntichainOn A :=
  ⟨fun h => h.hasPerfectAntichainOn, fun h => h.hasCantorAntichainOn⟩

/-- In a completely metrizable space, a set is thin exactly when it carries no Cantor
antichain. -/
theorem isThinOn_iff_not_hasCantorAntichainOn [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    E.IsThinOn A ↔ ¬ E.HasCantorAntichainOn A :=
  hasCantorAntichainOn_iff_hasPerfectAntichainOn.not.symm

/-! # Borel antichains and transport along measurable embeddings -/

/-- *The range of a Cantor antichain is a Borel antichain.* In a Hausdorff space whose open sets are
measurable, a Cantor antichain on {lean}`A` has as its range an uncountable measurable subset of
{lean}`A` whose points are pairwise {lean}`E`-inequivalent. -/
theorem HasCantorAntichainOn.exists_measurableSet [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (h : E.HasCantorAntichainOn A) :
    ∃ s ⊆ A, MeasurableSet s ∧ ¬ s.Countable ∧ ∀ x ∈ s, ∀ y ∈ s, E x y → x = y := by
  obtain ⟨f, hf, hA, hinj, hE⟩ := h.exists_injective
  refine ⟨range f, hA, (isCompact_range hf).measurableSet, fun hc => ?_, ?_⟩
  · have hunc : ¬ Countable (ℕ → Bool) := by
      rw [← mk_le_aleph0_iff]
      simpa using aleph0_lt_continuum
    exact hunc (countable_univ_iff.1 (by simpa using hc.preimage hinj))
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    by_contra hne
    exact hE a b (fun h => hne (congrArg f h)) hab

/-- *Cantor antichains are uncountable Borel antichains.* On a Polish space, {lean}`A` carries a
Cantor antichain for {lean}`E` exactly when it contains an uncountable Borel set of pairwise
{lean}`E`-inequivalent points. No Borel hypothesis is made on {lean}`A` or {lean}`E`. -/
theorem hasCantorAntichainOn_iff_exists_measurableSet [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] : E.HasCantorAntichainOn A ↔
      ∃ s ⊆ A, MeasurableSet s ∧ ¬ s.Countable ∧ ∀ x ∈ s, ∀ y ∈ s, E x y → x = y := by
  refine ⟨fun h => h.exists_measurableSet, ?_⟩
  rintro ⟨s, hsA, hs, hunc, hE⟩
  obtain ⟨f, hfs, hf, hinj⟩ := hs.exists_nat_bool_injection_of_not_countable hunc
  exact ⟨f, hf, fun a => hsA (hfs (mem_range_self a)),
    fun a b hab hab' => hab (hinj (hE _ (hfs (mem_range_self a)) _ (hfs (mem_range_self b)) hab'))⟩

/-- *Transport of Cantor antichains.* Let $`g : X \to Y` be a measurable embedding of Polish spaces
that pulls {lean}`F` back to {lean}`E`. Then $`g '' A` carries a Cantor antichain for {lean}`F`
exactly when {lean}`A` carries one for {lean}`E`. No Borel hypothesis is made on {lean}`A`,
{lean}`E` or {lean}`F`. -/
theorem hasCantorAntichainOn_image_iff {Y : Type*} [TopologicalSpace Y] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Setoid Y} {g : X → Y} (hg : MeasurableEmbedding g) (hrel : ∀ x y, F (g x) (g y) ↔ E x y)
    (A : Set X) : F.HasCantorAntichainOn (g '' A) ↔ E.HasCantorAntichainOn A := by
  simp only [hasCantorAntichainOn_iff_exists_measurableSet]
  constructor
  · rintro ⟨s, hsA, hs, hunc, hF⟩
    refine ⟨g ⁻¹' s, ?_, hg.measurable hs, fun hc => hunc ?_,
      fun x hx y hy hxy => hg.injective (hF _ hx _ hy ((hrel x y).2 hxy))⟩
    · intro x hx
      obtain ⟨a, ha, hax⟩ := hsA hx
      exact hg.injective hax ▸ ha
    · simpa [image_preimage_eq_of_subset (hsA.trans (image_subset_range g A))] using hc.image g
  · rintro ⟨s, hsA, hs, hunc, hE⟩
    refine ⟨g '' s, image_mono hsA, hg.measurableSet_image.2 hs,
      fun hc => hunc (hc.preimage hg.injective |>.mono (subset_preimage_image g s)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hE x hx y hy ((hrel x y).1 hxy)]

/-- *Transport of thinness.* Let $`g : X \to Y` be a measurable embedding of Polish spaces that
pulls {lean}`F` back to {lean}`E`. Then $`g '' A` is thin for {lean}`F` exactly when {lean}`A` is
thin for {lean}`E`. -/
theorem isThinOn_image_iff {Y : Type*} [TopologicalSpace Y] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] {F : Setoid Y} {g : X → Y}
    (hg : MeasurableEmbedding g) (hrel : ∀ x y, F (g x) (g y) ↔ E x y) (A : Set X) :
    F.IsThinOn (g '' A) ↔ E.IsThinOn A := by
  rw [isThinOn_iff_not_hasCantorAntichainOn, isThinOn_iff_not_hasCantorAntichainOn,
    hasCantorAntichainOn_image_iff hg hrel A]

/-- *Transport of perfect antichains along a homeomorphism.* If a homeomorphism {lean}`g : X ≃ₜ Y`
pulls {lean}`F` back to {lean}`E`, then $`g '' A` carries a perfect antichain for {lean}`F` exactly
when {lean}`A` carries one for {lean}`E`. No Polish or Borel hypothesis is made. -/
theorem hasPerfectAntichainOn_image_homeomorph_iff {Y : Type*} [TopologicalSpace Y]
    {F : Setoid Y} (g : X ≃ₜ Y) (hrel : ∀ x y, F (g x) (g y) ↔ E x y) (A : Set X) :
    F.HasPerfectAntichainOn (g '' A) ↔ E.HasPerfectAntichainOn A := by
  constructor
  · rintro ⟨P, hP, hne, hPA, hF⟩
    refine ⟨g.symm '' P, g.symm.perfect_image.2 hP, hne.image _, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hPA hy
      simpa using hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hF x hx y hy (by simpa [← hrel] using hxy)]
  · rintro ⟨P, hP, hne, hPA, hE⟩
    refine ⟨g '' P, g.perfect_image.2 hP, hne.image _, image_mono hPA, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hE x hx y hy ((hrel x y).1 hxy)]

end Setoid
