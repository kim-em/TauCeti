/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.Vaught
public import TauCeti.ModelTheory.RelationalConfiguration.Theory
public import TauCeti.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Encoding
import scripts.DocRoles

set_option doc.verso true

/-!
# Vaught's conjecture and counting dichotomies for first-order theories

Vaught's original 1961 conjecture concerned complete first-order theories rather than sentences of
$`L_{\omega_1\omega}`: every complete first-order theory in a countable relational language has
either countably many countably infinite models up to isomorphism, or continuum many (in Steel's
witnessed form, a nonempty perfect set of pairwise non-isomorphic models on $`\mathbb{N}`).

In a relational language $`L` with countably many relation symbols of each arity, there are only
countably many finitary sentences in total ({name}`Set.to_countable` via
{module}`Mathlib.ModelTheory.Encoding`), so every first-order theory $`T` (a
{name}`FirstOrder.Language.Theory` of $`L`)—complete or not—has Borel model class
$`\operatorname{modelsOfTheory}(T)` on $`\mathbb{N}` and coincides with the model class of a single
$`L_{\omega_1\omega}` sentence, namely the coded conjunction of
{forward_lean (ns := FirstOrder.Language.LEquiv)}`BoundedFormula.toOmega '' T`. Conjoining that
sentence with
{name (scope := "TauCeti.ModelTheory.Infinitary.Infinite")}`FirstOrder.Language.infiniteSentence`
for $`L` eliminates all finite tiers and identifies {name}`TauCeti.HasVaughtDichotomy` and
{name}`TauCeti.HasVaughtCount` for the conjunction with the witnessed and cardinal dichotomies on
$`\operatorname{modelsOfTheory}(T)` on $`\mathbb{N}`
({forward}`TauCeti.hasVaughtDichotomy_conjunction_inf_infiniteSentence_iff`,
{forward}`TauCeti.hasVaughtCount_conjunction_inf_infiniteSentence_iff`).

Three consequences follow:

1. *Unconditional Morley dichotomy for first-order theories on $`\mathbb{N}`*: without assuming
   completeness or CH, any first-order theory in a countable relational vocabulary has at most
   {forward_lean}`ℵ₁` models on $`\mathbb{N}` up to isomorphism or a nonempty perfect set of
   pairwise non-isomorphic models on $`\mathbb{N}`
   ({forward}`TauCeti.mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_hasPerfectAntichainOn`), and
   hence at most {forward_lean}`ℵ₁` or $`\mathfrak{c}` models on $`\mathbb{N}`
   ({forward}`TauCeti.mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_eq_continuum`).
2. *Reduction from $`L_{\omega_1\omega}` to first-order theories*:
   {forward_lean (ns := TauCeti.VaughtConjecture)}`VaughtConjecture` implies the witnessed dichotomy
   on $`\mathbb{N}` for every first-order theory in every countable relational language in any
   universe ({forward}`TauCeti.VaughtConjecture.countable_or_hasPerfectAntichainOn_modelsOfTheory`),
   and in particular implies {forward}`TauCeti.FirstOrderVaughtConjecture`
   ({forward}`TauCeti.VaughtConjecture.firstOrder`), without using completeness of $`T`. The two
   conjectures remain distinct definitions; the converse implication is false if Vaught's conjecture
   fails for $`L_{\omega_1\omega}` while holding for first-order logic, and is not asserted.
3. *Universe invariance*: transporting theories, completeness, isomorphism quotients, and perfect
   antichains along {forward_lean (ns := FirstOrder.Language.LEquiv)}`smallPresentationEquiv` and
   {forward_lean (ns := FirstOrder.Language.LEquiv)}`uliftEquiv` shows that
   {forward (full := TauCeti.FirstOrderVaughtConjecture)}`FirstOrderVaughtConjecture` (stated over
   {forward_lean (ns := FirstOrder.Language.LEquiv)}`Language.{0, 0}`) is equivalent to quantifying
   over countable relational languages in any universes $`u, v`
   ({forward}`TauCeti.firstOrderVaughtConjecture_iff_forall_universe`).

## Main definitions

* {forward}`TauCeti.FirstOrderVaughtConjecture`: Vaught's conjecture in perfect-set form for
  complete first-order theories in countable relational languages in universe zero.

## Main results

* {forward}`FirstOrder.Language.LEquiv.countable_quotient_isoSetoid_modelsOfTheory_onTheory_iff`,
  {forward}`FirstOrder.Language.LEquiv.lift_mk_quotient_isoSetoid_modelsOfTheory_onTheory`, and
  {forward}`FirstOrder.Language.LEquiv.hasPerfectAntichainOn_modelsOfTheory_onTheory_iff`:
  invariance of isomorphism-class counts and perfect antichains of
  {name}`TauCeti.RelationalConfiguration.modelsOfTheory` along language equivalences.
* {forward}`TauCeti.mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_hasPerfectAntichainOn` and
  {forward}`TauCeti.mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_eq_continuum`: Morley's theorem
  on $`\mathbb{N}` for arbitrary first-order theories.
* {forward}`TauCeti.hasVaughtDichotomy_conjunction_inf_infiniteSentence_iff` and
  {forward}`TauCeti.hasVaughtCount_conjunction_inf_infiniteSentence_iff`: equivalence between
  Vaught's dichotomies for the $`L_{\omega_1\omega}` conjunction with
  {forward_lean (ns := FirstOrder.Language.LEquiv)}`infiniteSentence` and the counting dichotomies
  on $`\operatorname{modelsOfTheory}(T)` on $`\mathbb{N}`.
* {forward}`TauCeti.VaughtConjecture.countable_or_hasPerfectAntichainOn_modelsOfTheory` and
  {forward}`TauCeti.VaughtConjecture.firstOrder`:
  {forward_lean (ns := TauCeti.VaughtConjecture)}`VaughtConjecture` implies the first-order
  conjecture.
* {forward}`TauCeti.firstOrderVaughtConjecture_iff_forall_universe`: universe invariance of
  {forward (full := TauCeti.FirstOrderVaughtConjecture)}`FirstOrderVaughtConjecture`.

## References

* R. L. Vaught, _Denumerable models of complete theories_, in Infinitistic Methods (1961),
  303–321.
* M. Morley, _The number of countable models_, J. Symbolic Logic 35 (1970), 14–18.
* J. R. Steel, _On Vaught's conjecture_, Cabal Seminar 76–77, Lecture Notes in Mathematics 689
  (1978), 193–208.
* D. Marker, _Lectures on Infinitary Model Theory_, Cambridge University Press, 2016.
-/

public section

universe u v u' v' w

open FirstOrder FirstOrder.Language Cardinal

/-! ### Transport along language equivalences -/

namespace FirstOrder.Language.LEquiv

open TauCeti TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} {L' : Language.{u', v'}} [L.IsRelational] [L'.IsRelational]
  (e : L ≃ᴸ L')

/-- A language equivalence preserves and reflects countability of the isomorphism quotient of
{name}`modelsOfTheory` on any carrier {lean}`V`. -/
@[simp]
theorem countable_quotient_isoSetoid_modelsOfTheory_onTheory_iff (V : Type w) (T : L.Theory) :
    Countable (Quotient ((isoSetoid L' V).comap
      (Subtype.val : modelsOfTheory (e.toLHom.onTheory T) → _))) ↔
    Countable (Quotient ((isoSetoid L V).comap (Subtype.val : modelsOfTheory T → _))) :=
  (e.quotientIsoSetoidModelsOfTheoryEquiv V T).symm.countable_iff

/-- A first-order theory and its translation along a language equivalence have the same number of
models on {lean}`V` up to isomorphism, after lifting both cardinalities to a common universe. -/
theorem lift_mk_quotient_isoSetoid_modelsOfTheory_onTheory (V : Type w) (T : L.Theory) :
    Cardinal.lift.{max v' w}
      #(Quotient ((isoSetoid L V).comap (Subtype.val : modelsOfTheory T → _))) =
    Cardinal.lift.{max v w}
      #(Quotient ((isoSetoid L' V).comap
        (Subtype.val : modelsOfTheory (e.toLHom.onTheory T) → _))) :=
  Cardinal.lift_mk_eq'.2 ⟨e.quotientIsoSetoidModelsOfTheoryEquiv V T⟩

/-- *Perfect antichains of theory models along a language equivalence.* The translated theory
{lean}`e.toLHom.onTheory T` has a perfect antichain of pairwise non-isomorphic models on {lean}`V`
if and only if {lean}`T` does. -/
@[simp]
theorem hasPerfectAntichainOn_modelsOfTheory_onTheory_iff (V : Type w) (T : L.Theory) :
    (isoSetoid L' V).HasPerfectAntichainOn (modelsOfTheory (e.toLHom.onTheory T)) ↔
      (isoSetoid L V).HasPerfectAntichainOn (modelsOfTheory T) := by
  rw [← e.image_onConfiguration_modelsOfTheory (V := V) T]
  exact Setoid.hasPerfectAntichainOn_image_homeomorph_iff _
    (fun _ _ => e.isoSetoid_onConfiguration_iff) (modelsOfTheory T)

end FirstOrder.Language.LEquiv

namespace TauCeti

open RelationalConfiguration

/-! ### Morley's dichotomy for first-order theories on $`\mathbb{N}` -/

section MorleyFirstOrder

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- *Morley's dichotomy for first-order theories on $`\mathbb{N}` (witnessed form).* In a relational
language with countably many relation symbols of each arity, any first-order theory {lean}`T`
(complete or not) either has at most {lean}`ℵ₁` countably infinite models on $`\mathbb{N}` up to
isomorphism, or has a nonempty perfect set of pairwise non-isomorphic models on $`\mathbb{N}`. -/
theorem mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_hasPerfectAntichainOn (T : L.Theory) :
    #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ≤ ℵ₁ ∨
      (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T) :=
  mk_isoClasses_le_aleph_one_or_hasPerfectAntichainOn (measurableSet_modelsOfTheory T)

/-- *Morley's dichotomy for first-order theories on $`\mathbb{N}` (cardinal form).* In a relational
language with countably many relation symbols of each arity, any first-order theory {lean}`T` has
either at most {lean}`ℵ₁` or continuum many countably infinite models on $`\mathbb{N}` up to
isomorphism. -/
theorem mk_isoClasses_modelsOfTheory_nat_le_aleph_one_or_eq_continuum (T : L.Theory) :
    #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ≤ ℵ₁ ∨
      #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) = 𝔠 :=
  mk_isoClasses_le_aleph_one_or_eq_continuum (measurableSet_modelsOfTheory T)

end MorleyFirstOrder

/-! ### Reduction of countable theories to one $`L_{\omega_1\omega}` sentence -/

section ConjunctionReduction

variable {L : Language.{u, v}} [L.IsRelational]

/-- Conjoining the $`L_{\omega_1\omega}` conjunction of a countable first-order theory {lean}`T`
with {lean}`L.infiniteSentence` turns {name}`HasVaughtDichotomy` into the witnessed dichotomy on
{lean}`modelsOfTheory T` at the tier $`\mathbb{N}`. No countability hypothesis on the ambient
language is needed. -/
theorem hasVaughtDichotomy_conjunction_inf_infiniteSentence_iff
    {T : L.Theory} (hT : (BoundedFormula.toOmega '' T).Countable) :
    HasVaughtDichotomy
      (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT ⊓ L.infiniteSentence) ↔
        Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
          (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T) := by
  rw [hasVaughtDichotomy_inf_infiniteSentence_iff]
  unfold isoSetoidOn
  rw [← modelsOfTheory_eq_modelsOf_conjunction hT]

/-- Conjoining the $`L_{\omega_1\omega}` conjunction of a countable first-order theory {lean}`T`
with {lean}`L.infiniteSentence` turns {name}`HasVaughtCount` into the cardinal dichotomy on
{lean}`modelsOfTheory T` at the tier $`\mathbb{N}`. No countability hypothesis on the ambient
language is needed. -/
theorem hasVaughtCount_conjunction_inf_infiniteSentence_iff
    {T : L.Theory} (hT : (BoundedFormula.toOmega '' T).Countable) :
    HasVaughtCount
      (Theoryω.conjunction (BoundedFormula.toOmega '' T) hT ⊓ L.infiniteSentence) ↔
        #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ≤ ℵ₀ ∨
          #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) = 𝔠 := by
  rw [hasVaughtCount_iff, countableModelCount_inf_infiniteSentence]
  unfold isoSetoidOn
  rw [← modelsOfTheory_eq_modelsOf_conjunction hT]

end ConjunctionReduction

/-! ### Vaught's conjecture for first-order theories -/

/-- Under {name}`VaughtConjecture`, every first-order theory {lean}`T` (complete or not) in a
relational language in any universe with countably many relation symbols of each arity has countably
many models on $`\mathbb{N}` up to isomorphism or a nonempty perfect set of pairwise non-isomorphic
models on $`\mathbb{N}`. -/
theorem VaughtConjecture.countable_or_hasPerfectAntichainOn_modelsOfTheory
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (h : VaughtConjecture) (T : L.Theory) :
    Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
      (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T) :=
  (hasVaughtDichotomy_conjunction_inf_infiniteSentence_iff ((Set.to_countable T).image _)).1
    (vaughtConjecture_iff_forall_universe.1 h L _)

/-- Under {name}`CardinalVaughtConjecture`, every first-order theory {lean}`T` (complete or not) in
a relational language in any universe with countably many relation symbols of each arity has either
at most {lean}`ℵ₀` or continuum many models on $`\mathbb{N}` up to isomorphism. -/
theorem CardinalVaughtConjecture.mk_isoClasses_modelsOfTheory_nat_le_aleph0_or_eq_continuum
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (h : CardinalVaughtConjecture) (T : L.Theory) :
    #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ≤ ℵ₀ ∨
      #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) = 𝔠 :=
  (hasVaughtCount_conjunction_inf_infiniteSentence_iff ((Set.to_countable T).image _)).1
    (cardinalVaughtConjecture_iff_forall_universe.1 h L _)

/-- *Vaught's conjecture for complete first-order theories (perfect-set form).* Every complete
first-order theory in a countable relational language in universe zero has either countably many
countably infinite models on $`\mathbb{N}` up to isomorphism, or a nonempty perfect set of pairwise
non-isomorphic models on $`\mathbb{N}`. Stated separately from {name}`VaughtConjecture`; this is an
open conjecture, not an assertion made by the library. -/
def FirstOrderVaughtConjecture : Prop :=
  ∀ (L : Language.{0, 0}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
    (T : L.Theory), T.IsComplete →
      Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
        (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T)

/-- Unfolding lemma for {name}`TauCeti.FirstOrderVaughtConjecture`. -/
theorem firstOrderVaughtConjecture_iff :
    FirstOrderVaughtConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (T : L.Theory), T.IsComplete →
          Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
            (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T) :=
  Iff.rfl

/-- Characterization of {name}`TauCeti.FirstOrderVaughtConjecture` with the perfect-set witness
written out explicitly on {forward_lean}`RelationalConfiguration L ℕ`. -/
theorem firstOrderVaughtConjecture_iff_exists_perfect :
    FirstOrderVaughtConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (T : L.Theory), T.IsComplete →
          Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
            ∃ P : Set (RelationalConfiguration L ℕ), Perfect P ∧ P.Nonempty ∧
              P ⊆ modelsOfTheory T ∧ ∀ c ∈ P, ∀ d ∈ P, isoSetoid L ℕ c d → c = d := by
  simp only [firstOrderVaughtConjecture_iff, Setoid.hasPerfectAntichainOn_iff]

/-- *The $`L_{\omega_1\omega}` Vaught conjecture implies the first-order Vaught conjecture.*
Completeness of the first-order theory is not needed for this implication; the underlying per-theory
reduction is {name}`TauCeti.VaughtConjecture.countable_or_hasPerfectAntichainOn_modelsOfTheory`. -/
theorem VaughtConjecture.firstOrder (h : VaughtConjecture) : FirstOrderVaughtConjecture :=
  fun _ _ _ T _ => h.countable_or_hasPerfectAntichainOn_modelsOfTheory T

/-- *Universe invariance of the first-order Vaught conjecture.* Quantifying over complete
first-order theories in countable relational languages in universe zero is equivalent to
quantifying over countable relational languages in any fixed pair of universes $`u, v`. -/
theorem firstOrderVaughtConjecture_iff_forall_universe :
    FirstOrderVaughtConjecture ↔
      ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ n, L.Relations n)]
        (T : L.Theory), T.IsComplete →
          Countable (Quotient ((isoSetoid L ℕ).comap (Subtype.val : modelsOfTheory T → _))) ∨
            (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOfTheory T) := by
  constructor
  · intro h L _ _ T hT
    let e := L.smallPresentationEquiv
    simpa only [e.countable_quotient_isoSetoid_modelsOfTheory_onTheory_iff ℕ T,
      e.hasPerfectAntichainOn_modelsOfTheory_onTheory_iff ℕ T] using
        h L.smallPresentation (e.toLHom.onTheory T) (e.isComplete_onTheory_iff.2 hT)
  · intro h L₀ _ _ T₀ hT₀
    let e := L₀.uliftEquiv.{u, v}
    simpa only [e.countable_quotient_isoSetoid_modelsOfTheory_onTheory_iff ℕ T₀,
      e.hasPerfectAntichainOn_modelsOfTheory_onTheory_iff ℕ T₀] using
        h (L₀.ulift.{u, v}) (e.toLHom.onTheory T₀) (e.isComplete_onTheory_iff.2 hT₀)

end TauCeti
