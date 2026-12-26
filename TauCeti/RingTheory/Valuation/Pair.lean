/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuation pairs of commutative rings

A subring $`R` of a commutative ring $`A` is a _valuation pair_ ({forward}`Subring.IsValuationPair`
of $`R`) if for all $`a, b \in A` there exists an idempotent $`e : R` such that both $`a` and $`b`
are $`R`-multiples of $`a - e \cdot (a - b) = (1 - e) \cdot a + e \cdot b`.

Every {name}`PreValuationRing` $`A` (in particular every {name}`ValuationRing` $`A`) is a valuation
pair inside itself ({forward}`Subring.isValuationPair_top`), and every {name}`ValuationSubring` $`F`
of a field $`F` is a valuation pair inside $`F`
({forward}`ValuationSubring.isValuationPair_toSubring`).

## Main definitions and results

* {forward}`Subring.IsValuationPair`: valuation-pair condition on a subring $`R` of a commutative
  ring $`A`.
* {forward}`Subring.isValuationPair_iff`: characterization of {forward}`Subring.IsValuationPair`.
* {forward}`Subring.isValuationPair_of_mem_or_mem`: sufficient condition when $`R`-spans of
  singletons are totally ordered (no nontrivial idempotents needed).
* {forward}`Subring.IsValuationPair.top_subring`: if $`R \subseteq A` is a valuation pair, then
  the top subring $`\top` of $`R` is a valuation pair.
* {forward}`Subring.IsValuationPair.exists_unit_mul_mem_iff`: over a valuation pair, the conductor
  $`\{c \in R \mid a \cdot c \in R\}` of any $`a : A` is $`\eta^{-1} R` for a unit $`\eta` of $`A`.
* {forward}`Subring.IsValuationPair.isPrincipal_of_fg`: over a valuation pair, every finitely
  generated $`R`-submodule of $`A` is principal.
* {forward}`Subring.IsValuationPair.exists_unit_forall_mul_mem_iff`: a vector with a unit entry has
  a content, a unit $`t` such that $`c` times the vector has entries in $`R` exactly when
  $`t \cdot c \in R`.
* {forward}`Subring.isValuationPair_top`: every {name}`PreValuationRing` $`A` is a valuation pair
  inside itself.
* {forward}`Subring.IsValuationPair.pi`: the product
  $`\bigcap_w \operatorname{ev}_w^{-1}(R(w))` (preimages under {name}`Pi.evalRingHom`) of
  valuation pairs $`R w \subseteq B w` is a valuation pair in $`\prod_w B(w)`.
* {forward}`Subring.IsValuationPair.comap`: a valuation pair $`R \subseteq B` pulls back along an
  injective ring homomorphism from $`A` to $`B` whose range contains $`R`; for instance, the
  integral finite adeles of a Dedekind domain form a valuation pair, as the pullback of the full
  product of local integers.
* {forward}`ValuationSubring.isValuationPair_toSubring`: every valuation subring of a field is a
  valuation pair inside that field.

## References

* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  $`L`-functions ([Lib/General/LinearAlgebra/IntegralLattices.lean][IntegralLattices], the source's
  valuation-pair definition), {url}`https://github.com/lsernau/grh-lean` (Apache 2.0). The conductor
  lemma {forward}`Subring.IsValuationPair.exists_unit_mul_mem_iff` follows the source's conductor
  lemma for integral places in
  [Lib/SiegelWeil/OneVector/SemilocalDensityBounds.lean][SemilocalDensityBounds] of the same
  repository, commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]. The content of a
  vector, {forward}`Subring.IsValuationPair.exists_unit_forall_mul_mem_iff`, is the source's content
  lemma for integral places in
  [Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean][FinitePlaceDensity] of the same commit, where
  it is derived from the Hermite form of the vector; here it is derived from
  {forward}`Subring.IsValuationPair.isPrincipal_of_fg`.
* N. Bourbaki, _Commutative Algebra_, Chapter VI (valuation rings and finitely generated ideals).

[IntegralLattices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/IntegralLattices.lean
[SemilocalDensityBounds]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/SemilocalDensityBounds.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FinitePlaceDensity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean
-/

public section

open Submodule

namespace Subring

variable {A : Type*} [CommRing A]

/-- A subring {lean}`R` of a commutative ring {lean}`A` is a valuation pair if for all $`a, b \in A`
there exists an idempotent $`e : R` such that $`a` and $`b` are {lean}`R`-multiples of
$`a - e \cdot (a - b)`. -/
def IsValuationPair (R : Subring A) : Prop :=
  ∀ a b : A, ∃ e : R, IsIdempotentElem e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

/-- Characterization of {name}`Subring.IsValuationPair`. -/
theorem isValuationPair_iff {R : Subring A} :
    R.IsValuationPair ↔
      ∀ a b : A, ∃ e : R, IsIdempotentElem e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b)) :=
  Iff.rfl

/-- If for all $`a, b \in A` either $`a \in R \cdot b` or $`b \in R \cdot a`, then {lean}`R` is a
valuation pair. -/
theorem isValuationPair_of_mem_or_mem {R : Subring A} (h : ∀ a b : A, a ∈ R ∙ b ∨ b ∈ R ∙ a) :
    R.IsValuationPair := by
  refine isValuationPair_iff.2 fun a b ↦ ?_
  rcases h a b with hab | hba
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    simpa [sup_le_iff, span_singleton_le_iff_mem] using hab
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    simpa [sup_le_iff, span_singleton_le_iff_mem] using hba

/-- Every {lean}`PreValuationRing A` (in particular every {name}`ValuationRing` $`A`) is a valuation
pair inside itself. -/
theorem isValuationPair_top [PreValuationRing A] : (⊤ : Subring A).IsValuationPair :=
  isValuationPair_of_mem_or_mem fun a b ↦ by
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
    · exact Or.inr (mem_span_singleton.2 ⟨⟨c, trivial⟩, by simp [Subring.smul_def, mul_comm, hc]⟩)
    · exact Or.inl (mem_span_singleton.2 ⟨⟨c, trivial⟩, by simp [Subring.smul_def, mul_comm, hc]⟩)

/-- *Conductors over a valuation pair are principal.* If $`R \subseteq A` is a valuation pair, then
for every $`a : A` there is a unit $`\eta` of {lean}`A` such that $`\eta \cdot c \in R` exactly when
$`c \in R` and $`a \cdot c \in R`. So the conductor {lean}`{c ∈ R | a * c ∈ R}` of {lean}`a` is the
set $`\eta^{-1} R` of the multiples of $`\eta^{-1}`, which lies in {lean}`R`. For an element $`e`
given by the valuation-pair condition at $`1` and {lean}`a`, the unit is $`1 - e \cdot (1 - a)`. -/
theorem IsValuationPair.exists_unit_mul_mem_iff {R : Subring A} (hR : R.IsValuationPair) (a : A) :
    ∃ η : Aˣ, ∀ c : A, (η : A) * c ∈ R ↔ c ∈ R ∧ a * c ∈ R := by
  obtain ⟨e, -, hle⟩ := hR 1 a
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (le_sup_left.trans hle (mem_span_singleton_self 1))
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (le_sup_right.trans hle (mem_span_singleton_self a))
  rw [Subring.smul_def, smul_eq_mul] at hr hs
  obtain ⟨η, hη⟩ := IsUnit.of_mul_eq_one_right _ hr
  rw [← hη] at hr hs
  refine ⟨η, fun c ↦ ⟨fun hc ↦ ⟨?_, ?_⟩, fun ⟨hc, hac⟩ ↦ ?_⟩⟩
  · simpa [← mul_assoc, hr] using R.mul_mem r.property hc
  · simpa [← mul_assoc, hs] using R.mul_mem s.property hc
  · have h_eq : (η : A) * c = (1 - e) * c + e * (a * c) := by rw [hη]; ring
    rw [h_eq]
    exact R.add_mem (R.mul_mem (R.sub_mem R.one_mem e.property) hc) (R.mul_mem e.property hac)

/-- *Finitely generated submodules over a valuation pair are principal.* If $`R \subseteq A` is a
valuation pair, every finitely generated {lean}`R`-submodule of {lean}`A` is generated by one
element. The valuation-pair condition makes $`R \cdot a \sqcup R \cdot b` the span of
$`a - e \cdot (a - b)`, for an idempotent $`e : R` depending on $`a` and $`b`. -/
theorem IsValuationPair.isPrincipal_of_fg {R : Subring A} (hR : R.IsValuationPair)
    {M : Submodule R A} (hM : M.FG) : M.IsPrincipal := by
  induction M, hM using Submodule.fg_induction with
  | singleton x => exact ⟨x, rfl⟩
  | sup M N _ _ hM hN =>
    obtain ⟨a, rfl⟩ := hM.principal
    obtain ⟨b, rfl⟩ := hN.principal
    obtain ⟨e, -, hle⟩ := hR a b
    refine ⟨a - e * (a - b), le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ?_)⟩
    have h : a - e * (a - b) = (1 - e) • a + e • b := by
      simp only [Subring.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [h]
    exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self a)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self b)))

/-- *The content of a vector over a valuation pair.* Let $`R \subseteq A` be a valuation pair and
let {lean}`p` be a vector over a finite index type with a unit entry {lean}`p i`. There is a unit
$`t` of {lean}`A` such that $`c \cdot p(j) \in R` for every $`j` exactly when $`t \cdot c \in R`:
the {lean}`R`-span of the entries of {lean}`p` is $`R \cdot t`. -/
theorem IsValuationPair.exists_unit_forall_mul_mem_iff {R : Subring A} (hR : R.IsValuationPair)
    {ι : Type*} [Finite ι] {p : ι → A} {i : ι} (hp : IsUnit (p i)) :
    ∃ t : Aˣ, ∀ c : A, (∀ j, c * p j ∈ R) ↔ (t : A) * c ∈ R := by
  obtain ⟨d, hd⟩ := (hR.isPrincipal_of_fg (fg_span (Set.finite_range p))).principal
  have hpd (j : ι) : p j ∈ R ∙ d := hd ▸ subset_span ⟨j, rfl⟩
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (hpd i)
  rw [Subring.smul_def, smul_eq_mul] at hr
  have hdu : IsUnit d := isUnit_of_mul_isUnit_right (hr ▸ hp)
  refine ⟨hdu.unit, fun c ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩⟩
  · -- multiplication by `c` maps the span of the entries of `p` into `R`, and `d` lies in it
    have hmul (x : A) (hx : x ∈ span R (Set.range p)) : c * x ∈ R := by
      induction hx using span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
      | zero => simp
      | add x y _ _ hx hy => simpa only [mul_add] using R.add_mem hx hy
      | smul a x _ hx =>
        simpa only [Subring.smul_def, smul_eq_mul, mul_left_comm] using R.mul_mem a.property hx
    rw [IsUnit.unit_spec, mul_comm]
    exact hmul d (hd ▸ mem_span_singleton_self d)
  · obtain ⟨s, hs⟩ := mem_span_singleton.1 (hpd j)
    rw [← hs, Subring.smul_def, smul_eq_mul, mul_left_comm, mul_comm c]
    exact R.mul_mem s.property (by simpa only [IsUnit.unit_spec] using h)

section Pi

variable {σ : Type*} {B : σ → Type*} [∀ w, CommRing (B w)]

/-- If every $`R w \subseteq B w` is a valuation pair, then so is the product subring
{lean}`⨅ w, (R w).comap (Pi.evalRingHom B w)` of {lean}`∀ w, B w`, the families $`x` with
$`x w \in R w` for all $`w`. For instance, the integers $`\prod_w O(w)` of a product of fields
$`\prod_w F(w)` with valuation subrings $`O(w)` form a valuation pair (with
{forward}`ValuationSubring.isValuationPair_toSubring`). -/
theorem IsValuationPair.pi {R : ∀ w, Subring (B w)} (hR : ∀ w, (R w).IsValuationPair) :
    (⨅ w, (R w).comap (Pi.evalRingHom B w)).IsValuationPair := by
  set S := ⨅ w, (R w).comap (Pi.evalRingHom B w)
  have hS (x : ∀ w, B w) : x ∈ S ↔ ∀ w, x w ∈ R w := by simp [S, mem_iInf]
  refine isValuationPair_iff.2 fun a b ↦ ?_
  choose e he hle using fun w ↦ isValuationPair_iff.1 (hR w) (a w) (b w)
  have mul_mem {x : ∀ w, B w} (hx : ∀ w, x w ∈ R w ∙ (a w - e w * (a w - b w))) :
      x ∈ S ∙ (a - (fun w ↦ (e w : B w)) * (a - b)) := by
    choose r hr using fun w ↦ mem_span_singleton.1 (hx w)
    refine mem_span_singleton.2
      ⟨⟨fun w ↦ r w, (hS _).2 fun w ↦ (r w).property⟩, funext fun w ↦ ?_⟩
    simpa [Subring.smul_def] using hr w
  refine ⟨⟨fun w ↦ e w, (hS _).2 fun w ↦ (e w).property⟩,
    Subtype.ext (funext fun w ↦ congrArg Subtype.val (he w).eq), sup_le ?_ ?_⟩ <;>
    refine (span_singleton_le_iff_mem _ _).2 (mul_mem fun w ↦ ?_)
  · exact le_sup_left.trans (hle w) (mem_span_singleton_self _)
  · exact le_sup_right.trans (hle w) (mem_span_singleton_self _)

end Pi

section Comap

variable {B : Type*} [CommRing B]

/-- A valuation pair $`R \subseteq B` pulls back along an injective ring homomorphism
{lean}`f : A →+* B` whose range contains {lean}`R`: then {lean}`R.comap f` is a valuation pair in
{lean}`A`. The idempotent and the multipliers that witness the condition in {lean}`B` lie in
{lean}`R`, hence come from {lean}`A`. -/
theorem IsValuationPair.comap {R : Subring B} (hR : R.IsValuationPair) {f : A →+* B}
    (hf : Function.Injective f) (hRf : R ≤ f.range) : (R.comap f).IsValuationPair := by
  have lift (x : R) : ∃ y : R.comap f, f y = x := by
    obtain ⟨y, hy⟩ := hRf x.property
    exact ⟨⟨y, by simp [hy]⟩, hy⟩
  refine isValuationPair_iff.2 fun a b ↦ ?_
  obtain ⟨e, he, hle⟩ := isValuationPair_iff.1 hR (f a) (f b)
  obtain ⟨e', he'⟩ := lift e
  -- a multiple in `B` of `f (a - e' * (a - b))` by an element of `R` is a multiple in `A`
  have mem_of_mem {x : A} (hx : f x ∈ R ∙ (f a - e * (f a - f b))) :
      x ∈ R.comap f ∙ (a - e' * (a - b)) := by
    obtain ⟨r, hr⟩ := mem_span_singleton.1 hx
    obtain ⟨r', hr'⟩ := lift r
    refine mem_span_singleton.2 ⟨r', hf ?_⟩
    simpa [Subring.smul_def, hr', he'] using hr
  refine ⟨e', ?_, sup_le ((span_singleton_le_iff_mem _ _).2 ?_)
    ((span_singleton_le_iff_mem _ _).2 ?_)⟩
  · refine Subtype.ext (hf ?_)
    simpa [he'] using congrArg Subtype.val he.eq
  · exact mem_of_mem (le_sup_left.trans hle (mem_span_singleton_self _))
  · exact mem_of_mem (le_sup_right.trans hle (mem_span_singleton_self _))

/-- If $`R \subseteq A` is a valuation pair, then {lean}`R` is a valuation pair inside itself:
{lean}`⊤ : Subring R` is the pullback of {lean}`R` along the inclusion {lean}`R.subtype`. -/
theorem IsValuationPair.top_subring {R : Subring A} (hR : R.IsValuationPair) :
    (⊤ : Subring R).IsValuationPair := by
  have h : R.comap R.subtype = ⊤ := eq_top_iff.2 fun x _ ↦ x.property
  simpa [h] using hR.comap Subtype.coe_injective (range_subtype R).ge

end Comap

end Subring

namespace ValuationSubring

variable {F : Type*} [Field F]

/-- Every valuation subring {lean}`O` of a field {lean}`F` is a valuation pair inside {lean}`F`. -/
theorem isValuationPair_toSubring (O : ValuationSubring F) : O.toSubring.IsValuationPair :=
  Subring.isValuationPair_of_mem_or_mem fun a b ↦ (le_total (O.valuation a) (O.valuation b)).imp
    (fun h ↦ let ⟨y, hy⟩ := (O.valuation_le_iff a b).1 h
      mem_span_singleton.2 ⟨y, by simpa [Subring.smul_def, mul_comm] using hy⟩)
    (fun h ↦ let ⟨y, hy⟩ := (O.valuation_le_iff b a).1 h
      mem_span_singleton.2 ⟨y, by simpa [Subring.smul_def, mul_comm] using hy⟩)

end ValuationSubring
