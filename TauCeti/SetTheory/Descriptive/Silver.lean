/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.Antichain
public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import TauCeti.SetTheory.Descriptive.GSGraph
import TauCeti.SetTheory.Descriptive.GZeroDichotomy
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Baire.KuratowskiUlam
import TauCeti.Topology.Baire.Mycielski
import TauCeti.Topology.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Silver's theorem

Silver's theorem says that a Borel equivalence relation $`E` on a Polish space has countably many
classes or a continuous injection of Cantor space whose distinct points are $`E`-inequivalent. B. D.
Miller's category proof splits it into two halves. The G₀ dichotomy, applied to the inequivalence
relation of $`E`, turns uncountably many classes into a continuous map
$`\varphi : (\mathbb{N} \to \operatorname{Bool}) \to X` sending the edges of
$`\operatorname{gSGraph}(S)` to $`E`-inequivalent pairs, for every set of words $`S` with at most
one word of each length ({name}`Setoid.exists_continuous_forall_gSGraph_adj_not`). This file proves
the second half: for a dense set $`S`, such a map already yields a Cantor antichain. The set
{name}`TauCeti.canonicalWords` is both, so the two halves combine into the theorem, which this file
then states in the forms in which it is used.

The argument runs entirely on Cantor space. The pulled-back relation $`\varphi^{*}E` is Borel in the
square. Each of its classes $`\{b \mid E(\varphi(a), \varphi(b))\}` is a Borel set containing no
edge of $`\operatorname{gSGraph}(S)`, hence meagre by Miller's independence lemma
({name}`TauCeti.isMeagre_setOf_comp_of_forall_gSGraph_adj`). By the Kuratowski–Ulam theorem a Borel
subset of the square all of whose sections are meagre is meagre. Mycielski's theorem then gives a
continuous map $`f` of Cantor space into itself whose distinct points are
$`\varphi^{*}E`-inequivalent, and $`\varphi \circ f` is a Cantor antichain for $`E` inside the range
of $`\varphi`.

No topological hypothesis on $`X` is needed beyond its Borel σ-algebra, which makes the continuous
map $`\varphi` measurable; the meagreness statement needs only a measurable $`\varphi` and no
topology on $`X`.

Once the theorem holds on Polish spaces, the other forms follow by changing the topology. A
standard Borel space carries a Polish topology generating its σ-algebra, and a continuous
injection of Cantor space is a measurable embedding for it. A Borel subset $`A` of a Polish space
is standard Borel, so a Borel equivalence relation $`F` on $`A` has countably many classes or a
measurable embedding of Cantor space into $`A` with $`F`-inequivalent values; transporting the
identity of Cantor space along that embedding gives a Cantor antichain on $`A` for the topology of
the ambient space and for any finer relation $`R`.

## Main results

* {forward}`Setoid.isMeagre_comap_of_forall_gSGraph_adj`: the relation pulled back along a
  measurable map sending the edges of $`\operatorname{gSGraph}(S)` to inequivalent pairs is meagre,
  for dense $`S`.
* {forward}`Setoid.hasCantorAntichainOn_range_of_forall_gSGraph_adj`: such a continuous map carries
  a Cantor antichain of $`E` inside its range.
* {forward}`Setoid.silver_dichotomy`: *Silver's theorem*, a Borel equivalence relation on a Polish
  space has countably many classes or a Cantor antichain on the whole space.
* {forward}`Setoid.silver_dichotomy_standardBorel`: on a standard Borel space, countably many
  classes or a measurable embedding of Cantor space with pairwise inequivalent values.
* {forward}`Setoid.mk_quotient_le_aleph0_or_eq_continuum`: the cardinality form, on a standard Borel
  space a Borel equivalence relation has at most {forward_lean}`ℵ₀` or exactly $`\mathfrak{c}`
  classes.
* {forward}`Setoid.countable_or_hasCantorAntichainOn_of_measurableSet`: the relative form, for a
  Borel equivalence relation $`F` on a Borel subset $`A` of a Polish space and any relation $`R` on
  the ambient space refining $`F`, countably many $`F`-classes or a Cantor antichain on $`A` for
  $`R`.
* {forward}`Setoid.IsThinOn.countable_quotient_of_measurableSet` and
  {forward}`Setoid.IsThinOn.countable_quotient_comap_of_isSmooth`: on a thin Borel subset of a
  Polish space, any coarsening Borel relation — in particular the restriction of $`R` when it is
  smooth — has countably many classes.
* {forward}`Setoid.borelReducible_bot_iff_not_countable_quotient`: the reducibility form, equality
  on Cantor space Borel reduces to a Borel equivalence relation on a standard Borel space exactly
  when the latter has uncountably many classes.

## References

* B. D. Miller, _The graph-theoretic approach to descriptive set theory_, Bulletin of Symbolic
  Logic 18 (2012), 554–575, the proof of Silver's theorem from the G₀ dichotomy.
* B. D. Miller, _Forceless, ineffective, powerless proofs of descriptive dichotomy theorems_,
  lecture notes, Lecture I (Silver's theorem by the category route).
* J. H. Silver, *Counting the number of equivalence classes of Borel and coanalytic equivalence
  relations*, Annals of Mathematical Logic 18 (1980), 1–28.
* The same composition of Miller's lemma, Kuratowski–Ulam and Mycielski's theorem is carried out by
  the source's category reduction lemma for G₀ graph homomorphisms and the source's category-route
  Gandy–Harrington lemma in
  [InfinitaryLogic/Conditional/SilverCategoryRoute.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Conditional/SilverCategoryRoute.lean)
  of [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) (Apache-2.0),
  checkpoint
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b).
  There it is stated for one fixed set of words and a complete separable metric target space; here
  it is stated for every dense set of words and any topological space with its Borel σ-algebra.
* The forms of the theorem follow the source's Gandy–Harrington lemma for relations, the source's
  Polish core of Silver's theorem and the source's Silver–Burgess dichotomy theorem in
  [InfinitaryLogic/Conditional/GandyHarrington.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Conditional/GandyHarrington.lean),
  and the source's countable-or-Cantor-antichain form of Silver's theorem in
  [InfinitaryLogic/Conditional/SilverAntichain.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Conditional/SilverAntichain.lean),
  of [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) (Apache-2.0),
  checkpoint
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b).
  There the Polish form assumes a complete separable metric space, the cardinality form is the
  Prop-valued definition for the Silver–Burgess dichotomy, and the relative form refines the
  topology to make the Borel set clopen. Here the Polish form assumes {name}`PolishSpace`, the
  cardinality form is stated directly, and the relative form transports a measurable embedding of
  Cantor space by
  {name (full := Setoid.hasCantorAntichainOn_image_iff)}`hasCantorAntichainOn_image_iff`.
-/

public section

open Cardinal Set TauCeti

namespace Setoid

variable {X : Type*} {S : Set (List Bool)} {φ : (ℕ → Bool) → X}

/-- Let {lean}`E` be a Borel equivalence relation and {lean}`φ` a measurable map from Cantor space
sending the edges of {lean}`gSGraph S` to {lean}`E`-inequivalent pairs. If {lean}`S` is dense, the
pulled-back relation {lean}`E.comap φ` is meagre in the square of Cantor space. -/
theorem isMeagre_comap_of_forall_gSGraph_adj [MeasurableSpace X] (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) (hS : DenseWords S) (hφ : Measurable φ)
    (hφE : ∀ ⦃y z⦄, (gSGraph S).Adj y z → ¬ E (φ y) (φ z)) :
    IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E.comap φ p.1 p.2} :=
  -- The pulled-back relation is Borel, and each of its sections is a meagre class.
  (hE.preimage (hφ.prodMap hφ)).baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left
    (isMeagre_setOf_comp_of_forall_gSGraph_adj hS (fun _ => measurable_prodMk_left hE) hφ hφE)

/-- *The category route to Silver's theorem.* Let {lean}`E` be a Borel equivalence relation and
{lean}`φ` a continuous map from Cantor space sending the edges of {lean}`gSGraph S` to
{lean}`E`-inequivalent pairs. If {lean}`S` is dense, the range of {lean}`φ` carries a Cantor
antichain for {lean}`E`. -/
theorem hasCantorAntichainOn_range_of_forall_gSGraph_adj [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2})
    (hS : DenseWords S) (hφ : Continuous φ)
    (hφE : ∀ ⦃y z⦄, (gSGraph S).Adj y z → ¬ E (φ y) (φ z)) :
    E.HasCantorAntichainOn (range φ) := by
  obtain ⟨f, hf, -, hfE⟩ := hasCantorAntichainOn_iff.1 <|
    (E.comap φ).hasCantorAntichainOn_univ_of_isMeagre
      (E.isMeagre_comap_of_forall_gSGraph_adj hE hS hφ.measurable hφE)
  exact hasCantorAntichainOn_iff.2 ⟨φ ∘ f, hφ.comp hf, fun _ => mem_range_self _, hfE⟩

/-! ### The forms of Silver's theorem -/

/-- *Silver's theorem.* A Borel equivalence relation on a Polish space has countably many
classes, or a Cantor antichain on the whole space: a continuous map of Cantor space sending
distinct points to inequivalent points. -/
theorem silver_dichotomy [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    Countable (Quotient E) ∨ E.HasCantorAntichainOn univ := by
  refine or_iff_not_imp_left.2 fun hc => ?_
  obtain ⟨φ, hφ, hφE⟩ :=
    E.exists_continuous_forall_gSGraph_adj_not hE hc sparseWords_canonicalWords
  exact (E.hasCantorAntichainOn_range_of_forall_gSGraph_adj hE denseWords_canonicalWords hφ
    hφE).mono (subset_univ _)

/-- *Silver's theorem on a standard Borel space.* A Borel equivalence relation on a standard
Borel space has countably many classes, or a measurable embedding of Cantor space sending distinct
points to inequivalent points. -/
theorem silver_dichotomy_standardBorel [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X)
    (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    Countable (Quotient E) ∨
      ∃ f : (ℕ → Bool) → X, MeasurableEmbedding f ∧ ∀ a b, a ≠ b → ¬ E (f a) (f b) := by
  let := upgradeStandardBorel X
  refine (silver_dichotomy E hE).imp_right fun h => ?_
  obtain ⟨f, hf, -, hinj, hfE⟩ := h.exists_injective
  exact ⟨f, hf.measurableEmbedding hinj, hfE⟩

/-- *The cardinality form of Silver's theorem.* A Borel equivalence relation on a standard Borel
space has at most {lean}`ℵ₀` or exactly $`\mathfrak{c}` classes. -/
theorem mk_quotient_le_aleph0_or_eq_continuum [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    #(Quotient E) ≤ ℵ₀ ∨ #(Quotient E) = 𝔠 := by
  let := upgradeStandardBorel X
  exact (silver_dichotomy E hE).imp (fun h => mk_le_aleph0_iff.2 h) (·.mk_quotient_eq_continuum)

/-- *Silver's theorem relative to a Borel subset.* Let {lean}`A` be a Borel subset of a Polish space
{lean}`X`, {lean}`F` a Borel equivalence relation on {lean}`A`, and {lean}`R` any equivalence
relation on {lean}`X` whose restriction to {lean}`A` refines {lean}`F`. Then {lean}`F` has countably
many classes, or {lean}`A` carries a Cantor antichain for {lean}`R`, continuous for the topology of
{lean}`X`. -/
theorem countable_or_hasCantorAntichainOn_of_measurableSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) (R : Setoid X)
    (F : Setoid A) (hRF : ∀ x y : A, R x y → F x y)
    (hF : MeasurableSet {p : A × A | F p.1 p.2}) :
    Countable (Quotient F) ∨ R.HasCantorAntichainOn A := by
  have := hA.standardBorel
  refine (silver_dichotomy_standardBorel F hF).imp_right fun ⟨f, hf, hfF⟩ => ?_
  -- Pulled back along the embedding `(↑) ∘ f` of Cantor space into `X`, the relation `R` is
  -- equality, whose Cantor antichain on the whole space is the identity.
  have hg := (MeasurableEmbedding.subtypeVal hA).comp hf
  have hid : (R.comap ((↑) ∘ f)).HasCantorAntichainOn univ :=
    hasCantorAntichainOn_iff.2 ⟨id, continuous_id, fun _ => trivial,
      fun a b hab h => hfF a b hab (hRF _ _ ((comap_rel _ _ _ _).1 h))⟩
  exact ((hasCantorAntichainOn_image_iff (F := R) hg (fun _ _ => (comap_rel _ _ _ _).symm)
    univ).2 hid).mono <| by
    rintro _ ⟨a, -, rfl⟩
    exact (f a).property

/-- *Relative Silver for thin Borel sets.* Let {lean}`A` be a Borel subset of a Polish space
{lean}`X` that is thin for {lean}`R`, and let {lean}`F` be a Borel equivalence relation on {lean}`A`
coarsening the restriction of {lean}`R`. Then {lean}`F` has countably many classes. -/
theorem IsThinOn.countable_quotient_of_measurableSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Setoid X} {A : Set X} (hR : R.IsThinOn A)
    (hA : MeasurableSet A) (F : Setoid A) (hRF : ∀ x y : A, R x y → F x y)
    (hF : MeasurableSet {p : A × A | F p.1 p.2}) :
    Countable (Quotient F) :=
  (countable_or_hasCantorAntichainOn_of_measurableSet hA R F hRF hF).resolve_right
    (isThinOn_iff_not_hasCantorAntichainOn.1 hR)

/-- *Thin Borel sets with smooth restriction meet countably many classes.* If {lean}`A` is a Borel
subset of a Polish space {lean}`X` that is thin for {lean}`R` and the restriction of {lean}`R` to
{lean}`A` is smooth, then {lean}`R` restricts to countably many classes on {lean}`A`. -/
theorem IsThinOn.countable_quotient_comap_of_isSmooth [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Setoid X} {A : Set X} (hR : R.IsThinOn A)
    (hA : MeasurableSet A) (hsmooth : (R.comap (Subtype.val : A → X)).IsSmooth) :
    Countable (Quotient (R.comap (Subtype.val : A → X))) :=
  hR.countable_quotient_of_measurableSet hA (R.comap Subtype.val) (fun _ _ h => h)
    hsmooth.measurableSet_setOf

/-- *Silver's theorem in reducibility form.* Equality on Cantor space is Borel reducible to a
Borel equivalence relation on a standard Borel space exactly when the latter has uncountably many
classes. -/
theorem borelReducible_bot_iff_not_countable_quotient [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : MeasurableSet {p : X × X | E p.1 p.2}) :
    (⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔ ¬ Countable (Quotient E) := by
  refine ⟨fun h hc => ?_, fun hc => ?_⟩
  · -- A reduction of equality is injective on classes, so Cantor space would be countable.
    obtain ⟨g, -, hg⟩ := h.exists_measurable_injective_quotient
    have := mk_le_aleph0_iff.2 (hg.comp quotientBotEquiv.symm.injective).countable
    exact (by simpa using aleph0_lt_continuum : ℵ₀ < #(ℕ → Bool)).not_ge this
  · let := upgradeStandardBorel X
    exact ((silver_dichotomy E hE).resolve_left hc).borelReducible_bot

end Setoid
