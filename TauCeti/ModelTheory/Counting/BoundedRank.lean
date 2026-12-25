/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.Levels
public import TauCeti.ModelTheory.Counting.Stratification
public import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The bounded-rank dichotomy

On a set of relational configurations on $`\mathbb{N}`, a countable bound on an isolating rank makes
isomorphism equal to one back-and-forth level. In a countable vocabulary that level is Borel,
so isomorphism has Borel graph on the set, and Silver's theorem applies to it directly.

The set need not be measurable or isomorphism invariant for the graph to be Borel: the graph is
measurable for the induced measurable structure on its square. To apply a dichotomy requiring a
standard Borel domain, the set itself must be Borel, as model classes are.

The Scott height supplies the canonical isolating rank; the Borel forms for a bound on the Scott
height or the internal ordinals, on any countable carrier, are in
{module}`TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism`. Countably many isomorphism
classes give Borel isomorphism as well, since they bound the Scott height.

The *bounded-rank dichotomy* follows. If an isolating rank is bounded below $`\omega_1` on the
models on $`\mathbb{N}` of an infinitary sentence $`\varphi` with countable branching, in a
vocabulary with countably many relation symbols of each arity, then $`\varphi` has at most
{forward_lean}`ℵ₀` countable models up to isomorphism, or a nonempty perfect set of pairwise
non-isomorphic countable models. On $`\mathbb{N}` this is Silver's theorem for the Borel relation of
isomorphism on the model class; on each finite carrier {forward_lean}`Fin n` it is the
finite-carrier dichotomy, which needs no bound. So the perfect set may lie on $`\mathbb{N}` or on
some finite carrier {forward_lean}`Fin n`; in the latter case the bound plays no role. Conversely,
countably many countable models bound every isomorphism-invariant countable rank on the models on
$`\mathbb{N}`.

## Main results

* {forward}`TauCeti.IsIsolatingRank.measurableSet_setOf_comap_isoSetoid`: a bounded isolating rank
  gives a Borel isomorphism relation.
* {forward}`TauCeti.RelationalConfiguration.measurableSet_setOf_comap_isoSetoid_of_countable_isoClasses`:
  countably many isomorphism classes give a Borel isomorphism relation.
* {forward}`TauCeti.IsIsolatingRank.countable_isoClasses_or_hasPerfectAntichainOn` and
  {forward}`TauCeti.IsIsolatingRank.mk_isoClasses_le_aleph0_or_eq_continuum`: a Borel set of
  configurations on $`\mathbb{N}` of bounded rank meets countably many isomorphism classes or
  contains a nonempty perfect set of pairwise non-isomorphic configurations (hence $`\le \aleph_0`
  or $`= \mathfrak{c}` classes).
* {forward}`TauCeti.countableModelCount_le_aleph0_or_hasPerfectlyMany_of_bounded`: *the bounded-rank
  dichotomy*, witnessed form.
* {forward}`TauCeti.countableModelCount_le_aleph0_or_eq_continuum_of_bounded`: its cardinal form.
* {forward}`TauCeti.countableModelCount_le_aleph0_or_hasPerfectlyMany_of_scottHeight_le` and
  {forward}`TauCeti.countableModelCount_le_aleph0_or_hasPerfectlyMany_of_internalScottRank_le`: the
  forms with a bound on the Scott height or on the internal Scott rank of the countably infinite
  models, with cardinal forms
  {forward}`TauCeti.countableModelCount_le_aleph0_or_eq_continuum_of_scottHeight_le` and
  {forward}`TauCeti.countableModelCount_le_aleph0_or_eq_continuum_of_internalScottRank_le`.
* {forward}`TauCeti.exists_rank_bound_of_countableModelCount_le_aleph0` and
  {forward}`TauCeti.countableModelCount_le_aleph0_iff_exists_rank_bound`: the converse, and the
  resulting characterization of countably many countable models for a sentence without a perfect set
  of pairwise non-isomorphic countable models.

## References

* David Marker, _Lectures on Infinitary Model Theory_, Cambridge University Press, 2016,
  the chapter on the space of countable models.
* Antonio Montalbán, _Computable Structure Theory: Beyond the Arithmetic_, Part 2,
  Chapter XII, §XII.1.
* J. H. Silver, *Counting the number of equivalence classes of Borel and coanalytic equivalence
  relations*, Annals of Mathematical Logic 18 (1980), 1–28.
* The cardinal bounded-rank dichotomy follows the source's counting dichotomy for coded models in
  [InfinitaryLogic/Descriptive/CountingDichotomy.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Descriptive/CountingDichotomy.lean)
  and the source's counting theorem for countable models of bounded Scott height in
  [InfinitaryLogic/ModelTheory/CountingCountable.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/ModelTheory/CountingCountable.lean)
  of Cameron Freer's
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) (checkpoint
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  Apache-2.0), which bound the Scott height of the models. There Silver's theorem is assumed through
  the source's Silver–Burgess dichotomy hypothesis; here it is discharged unconditionally, an
  arbitrary isolating rank may be bounded, the finite tiers are included, and the witnessed form
  with a perfect set of pairwise non-isomorphic countable models is new.

The isolating-rank and Scott-height arguments use the APIs in
{module}`TauCeti.ModelTheory.Counting.Stratification` and
{module}`TauCeti.ModelTheory.Scott.Height`; the one-level forms of Silver's theorem are those of
{module}`TauCeti.ModelTheory.Counting.Levels`.
-/
public section

universe u v uι

open FirstOrder Cardinal Ordinal Set

namespace TauCeti

open RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {K : Set (RelationalConfiguration L ℕ)} {β : Ordinal.{0}}

/-- A countable bound on an isolating rank makes isomorphism Borel on {lean}`K`, for the induced
measurable structure. No measurability or invariance of {lean}`K` is required. -/
theorem IsIsolatingRank.measurableSet_setOf_comap_isoSetoid
    {ρ : RelationalConfiguration L ℕ → Ordinal.{0}} (hρ : IsIsolatingRank ρ)
    (hβ : β < ω₁) (hK : ∀ c ∈ K, ρ c ≤ β) :
    MeasurableSet {p : K × K | (isoSetoid L ℕ).comap Subtype.val p.1 p.2} := by
  rw [hρ.comap_isoSetoid_eq_bfEquivSetoid hK]
  exact (measurableSet_setOf_bfEquivSetoid hβ).preimage
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd))

/-! ### Borel sets of bounded rank -/

/-- *The bounded-rank dichotomy for Borel sets on $`\mathbb{N}`.* In a vocabulary with countably
many relation symbols of each arity, a Borel set {lean}`K` of configurations on $`\mathbb{N}` on
which an isolating rank is bounded below $`\omega_1` meets countably many isomorphism classes, or
contains a nonempty perfect set of pairwise non-isomorphic configurations. -/
theorem IsIsolatingRank.countable_isoClasses_or_hasPerfectAntichainOn
    {ρ : RelationalConfiguration L ℕ → Ordinal.{0}} (hρ : IsIsolatingRank ρ)
    (hK : MeasurableSet K) (hβ : β < ω₁) (hKρ : ∀ c ∈ K, ρ c ≤ β) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) ∨
      (isoSetoid L ℕ).HasPerfectAntichainOn K := by
  rw [hρ.comap_isoSetoid_eq_bfEquivSetoid hKρ]
  exact countable_quotient_comap_bfEquivSetoid_or_hasPerfectAntichainOn hK hβ

/-- *The cardinal bounded-rank dichotomy for Borel sets on $`\mathbb{N}`.* In a vocabulary with
countably many relation symbols of each arity, a Borel set {lean}`K` of configurations on
$`\mathbb{N}` on which an isolating rank is bounded below $`\omega_1` meets either at most
{lean}`ℵ₀` or $`\mathfrak{c}` isomorphism classes. This is the cardinality form of Silver's theorem
for the Borel relation of isomorphism on {lean}`K`. -/
theorem IsIsolatingRank.mk_isoClasses_le_aleph0_or_eq_continuum
    {ρ : RelationalConfiguration L ℕ → Ordinal.{0}} (hρ : IsIsolatingRank ρ)
    (hK : MeasurableSet K) (hβ : β < ω₁) (hKρ : ∀ c ∈ K, ρ c ≤ β) :
    #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) ≤ ℵ₀ ∨
      #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) = 𝔠 := by
  rw [hρ.comap_isoSetoid_eq_bfEquivSetoid hKρ]
  exact mk_quotient_comap_bfEquivSetoid_le_aleph0_or_eq_continuum hK hβ

/-! ### The bounded-rank dichotomy for sentences -/

section Sentences

variable {ι : Type uι} [Countable ι] {φ : L.SentenceInf ι}
  {ρ : RelationalConfiguration L ℕ → Ordinal.{0}}

/-- *The bounded-rank dichotomy.* In a vocabulary with countably many relation symbols of each
arity, if an isolating rank is bounded below $`\omega_1` on the models on $`\mathbb{N}` of an
infinitary sentence {lean}`φ` with countable branching, then {lean}`φ` has at most {lean}`ℵ₀`
countable models up to isomorphism, finite models included, or a nonempty perfect set of pairwise
non-isomorphic countable models at the tier $`\mathbb{N}` or at some finite tier
{forward_lean}`Fin n`. -/
theorem countableModelCount_le_aleph0_or_hasPerfectlyMany_of_bounded (hρ : IsIsolatingRank ρ)
    (hβ : β < ω₁) (hφ : ∀ c ∈ modelsOf (V := ℕ) φ, ρ c ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ HasPerfectlyManyCountableModels φ := by
  rcases hρ.countable_isoClasses_or_hasPerfectAntichainOn (measurableSet_modelsOf φ) hβ hφ with
    hℕ | hℕ
  · rcases forall_countable_quotient_isoSetoidOn_fin_or_exists_hasPerfectAntichainOn φ with
      hfin | ⟨_, hn⟩
    · exact .inl (countableModelCount_le_aleph0_iff.2 ⟨hℕ, hfin⟩)
    · exact .inr (.of_fin hn)
  · exact .inr (.of_nat hℕ)

/-- *The cardinal bounded-rank dichotomy.* In a vocabulary with countably many relation symbols of
each arity, if an isolating rank is bounded below $`\omega_1` on the models on $`\mathbb{N}` of an
infinitary sentence {lean}`φ` with countable branching, then {lean}`φ` has either at most {lean}`ℵ₀`
or exactly $`\mathfrak{c}` countable models up to isomorphism. -/
theorem countableModelCount_le_aleph0_or_eq_continuum_of_bounded (hρ : IsIsolatingRank ρ)
    (hβ : β < ω₁) (hφ : ∀ c ∈ modelsOf (V := ℕ) φ, ρ c ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ countableModelCount φ = 𝔠 :=
  (countableModelCount_le_aleph0_or_hasPerfectlyMany_of_bounded hρ hβ hφ).imp_right
    HasPerfectlyManyCountableModels.countableModelCount_eq

/-- *The bounded-rank dichotomy for Scott height.* In a vocabulary with countably many relation
symbols of each arity, if every countably infinite model $`M` in {lean}`Type` of an infinitary
sentence {lean}`φ` with countable branching has Scott height at most $`\beta < \omega_1`, then
{lean}`φ` has at most {lean}`ℵ₀` countable models up to isomorphism or a nonempty perfect set of
pairwise non-isomorphic countable models. -/
theorem countableModelCount_le_aleph0_or_hasPerfectlyMany_of_scottHeight_le (hβ : β < ω₁)
    (hφ : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], φ.Realize M →
      scottHeight (L := L) M ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ HasPerfectlyManyCountableModels φ :=
  countableModelCount_le_aleph0_or_hasPerfectlyMany_of_bounded (isIsolatingRank_scottHeight L) hβ
    fun c hc => @hφ ℕ c.toStructure _ _ (mem_modelsOf.1 hc)

/-- *The bounded-rank dichotomy for internal Scott rank.* In a vocabulary with countably many
relation symbols of each arity, if every countably infinite model $`M` in {lean}`Type` of an
infinitary sentence {lean}`φ` with countable branching has internal Scott rank at most
$`\beta < \omega_1`, then {lean}`φ` has at most {lean}`ℵ₀` countable models up to isomorphism or a
nonempty perfect set of pairwise non-isomorphic countable models. The Scott heights of these models
are then at most $`\beta + \omega`. -/
theorem countableModelCount_le_aleph0_or_hasPerfectlyMany_of_internalScottRank_le (hβ : β < ω₁)
    (hφ : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], φ.Realize M →
      internalScottRank (L := L) M ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ HasPerfectlyManyCountableModels φ :=
  countableModelCount_le_aleph0_or_hasPerfectlyMany_of_scottHeight_le
    (Ordinal.isPrincipal_add_omega 1 hβ Ordinal.omega0_lt_omega_one)
    fun M _ _ _ hM => (scottHeight_le_internalScottRank_add_omega0 M).trans
      (add_le_add (hφ M hM) le_rfl)

/-- *The cardinal bounded-rank dichotomy for Scott height.* In a vocabulary with countably many
relation symbols of each arity, if every countably infinite model $`M` in {lean}`Type` of an
infinitary sentence {lean}`φ` with countable branching has Scott height at most $`\beta < \omega_1`,
then {lean}`φ` has either at most {lean}`ℵ₀` or exactly $`\mathfrak{c}` countable models up to
isomorphism. -/
theorem countableModelCount_le_aleph0_or_eq_continuum_of_scottHeight_le (hβ : β < ω₁)
    (hφ : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], φ.Realize M →
      scottHeight (L := L) M ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ countableModelCount φ = 𝔠 :=
  (countableModelCount_le_aleph0_or_hasPerfectlyMany_of_scottHeight_le hβ hφ).imp_right
    HasPerfectlyManyCountableModels.countableModelCount_eq

/-- *The cardinal bounded-rank dichotomy for internal Scott rank.* In a vocabulary with countably
many relation symbols of each arity, if every countably infinite model $`M` in {lean}`Type` of an
infinitary sentence {lean}`φ` with countable branching has internal Scott rank at most
$`\beta < \omega_1`, then {lean}`φ` has either at most {lean}`ℵ₀` or exactly $`\mathfrak{c}`
countable models up to isomorphism. -/
theorem countableModelCount_le_aleph0_or_eq_continuum_of_internalScottRank_le (hβ : β < ω₁)
    (hφ : ∀ (M : Type) [L.Structure M] [Countable M] [Infinite M], φ.Realize M →
      internalScottRank (L := L) M ≤ β) :
    countableModelCount φ ≤ ℵ₀ ∨ countableModelCount φ = 𝔠 :=
  (countableModelCount_le_aleph0_or_hasPerfectlyMany_of_internalScottRank_le hβ hφ).imp_right
    HasPerfectlyManyCountableModels.countableModelCount_eq

omit [Countable ι] [∀ n, Countable (L.Relations n)] in
/-- *Countably many countable models bound every rank.* If {lean}`φ` has at most {lean}`ℵ₀`
countable models up to isomorphism, every isomorphism-invariant rank with countable values is
bounded strictly below one countable ordinal on the models of {lean}`φ` on $`\mathbb{N}`. -/
theorem exists_rank_bound_of_countableModelCount_le_aleph0
    (hinv : ∀ ⦃c d⦄, isoSetoid L ℕ c d → ρ c = ρ d) (hρ : ∀ c, ρ c < ω₁)
    (h : countableModelCount φ ≤ ℵ₀) :
    ∃ β < ω₁, ∀ c ∈ modelsOf (V := ℕ) φ, ρ c < β :=
  have := (countableModelCount_le_aleph0_iff.1 h).1
  exists_rank_bound_of_countable_isoClasses hinv hρ _

/-- For a sentence without a perfect set of pairwise non-isomorphic countable models, in a
vocabulary with countably many relation symbols of each arity, there are at most {lean}`ℵ₀`
countable models up to isomorphism exactly when a given isolating rank is bounded below $`\omega_1`
on the models on $`\mathbb{N}`. -/
theorem countableModelCount_le_aleph0_iff_exists_rank_bound (hρ : IsIsolatingRank ρ)
    (h : ¬ HasPerfectlyManyCountableModels φ) :
    countableModelCount φ ≤ ℵ₀ ↔ ∃ β < ω₁, ∀ c ∈ modelsOf (V := ℕ) φ, ρ c < β := by
  refine ⟨exists_rank_bound_of_countableModelCount_le_aleph0 hρ.iso_invariant hρ.lt_omega_one,
    fun ⟨β, hβ, hφ⟩ => ?_⟩
  exact (countableModelCount_le_aleph0_or_hasPerfectlyMany_of_bounded hρ hβ
    fun c hc => (hφ c hc).le).resolve_right h

end Sentences

namespace RelationalConfiguration

/-- On a set meeting countably many isomorphism classes, isomorphism has Borel graph for
its induced measurable structure, even if the set itself is not Borel. -/
theorem measurableSet_setOf_comap_isoSetoid_of_countable_isoClasses
    [Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _)))] :
    MeasurableSet {p : K × K | (isoSetoid L ℕ).comap Subtype.val p.1 p.2} := by
  obtain ⟨β, hβ, hb⟩ := exists_rank_bound_of_countable_isoClasses
    (isIsolatingRank_scottHeight L).iso_invariant
    (isIsolatingRank_scottHeight L).lt_omega_one K
  exact measurableSet_setOf_comap_isoSetoid_of_scottHeight_le hβ fun c hc => (hb c hc).le

end RelationalConfiguration

end TauCeti
