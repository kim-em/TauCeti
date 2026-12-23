/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicRing.Basic
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The underlying space of the formal spectrum

Let $`A` be a topological ring. The underlying space of the formal spectrum $`\operatorname{Spf} A`
is the set of open prime ideals of $`A`, with the subspace topology of $`\operatorname{Spec} A` (EGA
I, Ch. I, 10.1.1–10.1.2). The structure sheaf of $`\operatorname{Spf} A` is a sheaf on this space:
the limit of the structure sheaves of the spectra $`\operatorname{Spec} (A / I^{n + 1})`,
transported along the homeomorphisms below.

If an ideal $`I` defines the topology of $`A`, a prime ideal is open exactly when it contains $`I`,
so the underlying space is the Zariski closed set $`V(I)`, and the quotient map $`A \to A / J`
identifies it with $`\operatorname{Spec} (A / J)` for every ideal of definition $`J`, in particular
for every power $`I^{n + 1}`. Since the set of open primes is defined from the topology alone, it
does not depend on the choice of an ideal of definition.

For $`f \in A`, the basic open set $`D(f)` of $`\operatorname{Spf} A` consists of the open primes
not containing $`f`. These form a basis of the topology; $`D(g) \subseteq D(f)` holds exactly when
$`g` lies in the radical of $`f A + I`, which is the condition under which the completed
localisations of an adic ring have a restriction map $`A_f \to A_g`
({name (scope := "TauCeti.RingTheory.AdicRing.CompletedAway")}`TauCeti.AdicRing.CompletedAway.restrict`),
and $`D(f)` is empty exactly when $`f` is nilpotent modulo $`I`.

## Main definitions

* {forward}`TauCeti.FormalScheme.Spf.carrier` of $`A`: the open prime ideals of $`A`, as a subset of
  $`\operatorname{Spec} A`.
* {forward}`TauCeti.FormalScheme.Spf.homeomorphSpecQuotient`: for an ideal of definition $`J`, the
  homeomorphism of the underlying space of $`\operatorname{Spf} A` with
  $`\operatorname{Spec} (A / J)`.
* {forward}`TauCeti.FormalScheme.Spf.basicOpen` of $`f`: the basic open set $`D(f)` of the
  underlying space.
* {forward}`TauCeti.FormalScheme.Spf.comap`: the continuous map of underlying spaces induced by a
  continuous ring homomorphism.
* {forward}`TauCeti.FormalScheme.Spf.pointOfIsMaximal`: the point of $`\operatorname{Spf} A` given
  by a maximal ideal of an adic ring $`A`.

## Main results

* {forward}`TauCeti.FormalScheme.Spf.mem_carrier_iff_le`: for an ideal of definition $`I`, a prime
  is open if and only if it contains $`I`.
* {forward}`TauCeti.FormalScheme.Spf.carrier_eq_zeroLocus`,
  {forward}`TauCeti.FormalScheme.Spf.isClosed_carrier`,
  {forward}`TauCeti.FormalScheme.Spf.compactSpace_carrier`: the underlying space is the Zariski
  closed set $`V(I)`, hence quasi-compact.
* {forward}`TauCeti.FormalScheme.Spf.isClosed_singleton_iff_isMaximal`,
  {forward}`TauCeti.FormalScheme.Spf.mem_carrier_of_isMaximal`: the closed points are the maximal
  ideals, and for a complete adic ring every maximal ideal is a point.
* {forward}`TauCeti.FormalScheme.Spf.carrier_eq_empty_iff_subsingleton`: the formal spectrum of a
  separated ring with an ideal of definition is empty exactly when the ring is zero.
* {forward}`TauCeti.FormalScheme.Spf.isBasis_basicOpen`,
  {forward}`TauCeti.FormalScheme.Spf.exists_basicOpen_le`,
  {forward}`TauCeti.FormalScheme.Spf.le_iSup_basicOpen_le`,
  {forward}`TauCeti.FormalScheme.Spf.isCompact_basicOpen`: the basic open sets form a basis of
  quasi-compact opens covering every open set.
* {forward}`TauCeti.FormalScheme.Spf.basicOpen_le_basicOpen_iff`: $`D(g) \subseteq D(f)` if and only
  if $`g` lies in the radical of $`f A + I`.
* {forward}`TauCeti.FormalScheme.Spf.basicOpen_eq_bot_iff`: $`D(f)` is empty if and only if $`f`
  lies in the radical of $`I`.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. I, §10.1
  (10.1.1, 10.1.2) and §10.2 (10.2.1).
* [Stacks Project, Tag 0AHY](https://stacks.math.columbia.edu/tag/0AHY).
-/

public section

open TopologicalSpace Topology PrimeSpectrum

namespace TauCeti.FormalScheme.Spf

variable (A : Type*) [CommRing A] [TopologicalSpace A]

/-- The underlying set of the formal spectrum $`\operatorname{Spf} A`: the prime ideals of {lean}`A`
that are open. It carries the subspace topology of $`\operatorname{Spec} A`. -/
def carrier : Set (PrimeSpectrum A) :=
  {p | IsOpen (p.asIdeal : Set A)}

variable {A}

@[simp]
theorem mem_carrier {p : PrimeSpectrum A} : p ∈ carrier A ↔ IsOpen (p.asIdeal : Set A) :=
  Iff.rfl

variable {I J : Ideal A}

/-- If {lean}`I` defines the topology of {lean}`A`, a prime ideal of {lean}`A` is open if and only
if it contains {lean}`I`. -/
theorem mem_carrier_iff_le (hI : IsAdic I) {p : PrimeSpectrum A} :
    p ∈ carrier A ↔ I ≤ p.asIdeal :=
  hI.isOpen_iff_le_of_isRadical p.isPrime.isRadical

/-- If {lean}`I` defines the topology of {lean}`A`, the underlying set of $`\operatorname{Spf} A` is
the zero locus $`V(I)`. In particular it is the same for all ideals of definition. -/
theorem carrier_eq_zeroLocus (hI : IsAdic I) : carrier A = zeroLocus I := by
  ext p
  rw [mem_carrier_iff_le hI, mem_zeroLocus, SetLike.coe_subset_coe]

/-- The underlying set of the formal spectrum is Zariski closed in $`\operatorname{Spec} A`. -/
theorem isClosed_carrier (hI : IsAdic I) : IsClosed (carrier A) :=
  carrier_eq_zeroLocus hI ▸ isClosed_zeroLocus _

/-- If {lean}`I` defines the topology of {lean}`A`, the underlying space of $`\operatorname{Spf} A`
is quasi-compact. -/
theorem compactSpace_carrier (hI : IsAdic I) : CompactSpace (carrier A) :=
  isCompact_iff_compactSpace.mp (isClosed_carrier hI).isCompact

/-- If {lean}`I` defines the topology of {lean}`A`, a point of the formal spectrum is closed exactly
when it is a maximal ideal of {lean}`A`: the underlying space is closed in $`\operatorname{Spec} A`.
-/
theorem isClosed_singleton_iff_isMaximal (hI : IsAdic I) {p : carrier A} :
    IsClosed ({p} : Set (carrier A)) ↔ (p : PrimeSpectrum A).asIdeal.IsMaximal := by
  rw [(isClosed_carrier hI).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    Set.image_singleton, PrimeSpectrum.isClosed_singleton_iff_isMaximal]

/-- If {lean}`I` defines the topology of {lean}`A` and lies in the Jacobson radical of {lean}`A`,
every maximal ideal of {lean}`A` is open. This applies when {lean}`A` is {lean}`I`-adically
complete, by {name}`IsAdicComplete.le_jacobson`. Together with
{name}`isClosed_singleton_iff_isMaximal`, the closed points of $`\operatorname{Spf} A` are then
exactly the maximal ideals of {lean}`A`. -/
theorem mem_carrier_of_isMaximal (hI : IsAdic I) (hIJ : I ≤ Ring.jacobson A)
    {m : PrimeSpectrum A} (hm : m.asIdeal.IsMaximal) : m ∈ carrier A :=
  have := hm
  (mem_carrier_iff_le hI).mpr (hIJ.trans (Ring.jacobson_le_of_isMaximal _))

section IsAdicRing

variable [IsTopologicalRing A] [IsAdicRing A]

/-- The point of the formal spectrum of an adic ring {lean}`A` given by a maximal ideal {lean}`m` of
{lean}`A`, which is open since {lean}`A` is complete for an ideal of definition
({name}`mem_carrier_of_isMaximal`). The body is exposed so the point's ideal is {lean}`m` by
definition, matching its local ring with {lean}`Localization.AtPrime m`. -/
@[expose] def pointOfIsMaximal (m : Ideal A) [hm : m.IsMaximal] : carrier A :=
  have hI := IsAdicRing.ideal_spec A
  have : IsAdicComplete (IsAdicRing.ideal A) A := hI.2.2
  ⟨⟨m, hm.isPrime⟩, mem_carrier_of_isMaximal hI.2.1 (IsAdicComplete.le_jacobson _) hm⟩

@[simp]
theorem pointOfIsMaximal_asIdeal (m : Ideal A) [m.IsMaximal] :
    (pointOfIsMaximal m : PrimeSpectrum A).asIdeal = m :=
  rfl

end IsAdicRing

/-- For a discrete ring every prime is open, so the formal spectrum has the same points as the
spectrum. -/
@[simp]
theorem carrier_eq_univ [DiscreteTopology A] : carrier A = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ isOpen_discrete _

/-- The formal spectrum is empty if and only if an ideal of definition is the unit ideal. -/
theorem carrier_eq_empty_iff (hI : IsAdic I) : carrier A = ∅ ↔ I = ⊤ := by
  rw [carrier_eq_zeroLocus hI, zeroLocus_empty_iff_eq_top]

/-- If {lean}`I` defines the topology of {lean}`A` and {lean}`A` is separated, the formal spectrum
is empty if and only if {lean}`A` is zero: if {lean}`I` is the unit ideal, every neighbourhood of
$`0` is all of {lean}`A`, so separation forces {lean}`A` to be zero. -/
theorem carrier_eq_empty_iff_subsingleton [T1Space A] (hI : IsAdic I) :
    carrier A = ∅ ↔ Subsingleton A := by
  rw [carrier_eq_empty_iff hI]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hnhds (x : A) : x = 0 := by
    by_contra hx
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (isOpen_ne.mem_nhds (Ne.symm hx))
    exact hn (by simp [h, Ideal.top_pow]) rfl
  rw [hnhds a, hnhds b]

/-- If {lean}`I` defines the topology of {lean}`A` and {lean}`A` is separated and nonzero, the
formal spectrum is nonempty. -/
theorem carrier_nonempty [T1Space A] [Nontrivial A] (hI : IsAdic I) : (carrier A).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun h ↦
    not_subsingleton A ((carrier_eq_empty_iff_subsingleton hI).mp h)

section Quotient

/-- For an ideal of definition {lean}`J` of {lean}`A`, the quotient map $`A \to A / J` identifies
the underlying space of $`\operatorname{Spf} A` with $`\operatorname{Spec} (A / J)` (EGA I, Ch. I,
10.1.2). For an ideal of definition $`I`, this applies to every power $`J = I^{n + 1}`, by
{name}`is_ideal_adic_pow`. The inverse sends a prime of $`A / J` to its preimage in {lean}`A`. -/
noncomputable def homeomorphSpecQuotient (hJ : IsAdic J) :
    carrier A ≃ₜ PrimeSpectrum (A ⧸ J) :=
  (Homeomorph.setCongr (carrier_eq_zeroLocus hJ)).trans (quotientHomeomorphZeroLocus J).symm

/-- The inverse of {name}`homeomorphSpecQuotient` sends a prime of $`A / J` to its preimage in
{lean}`A`. -/
@[simp]
theorem coe_homeomorphSpecQuotient_symm_apply (hJ : IsAdic J) (q : PrimeSpectrum (A ⧸ J)) :
    ((homeomorphSpecQuotient hJ).symm q : PrimeSpectrum A) =
      PrimeSpectrum.comap (Ideal.Quotient.mk J) q := by
  simp [homeomorphSpecQuotient]

/-- {name}`homeomorphSpecQuotient` sends an open prime of {lean}`A` to its image in $`A / J`. -/
@[simp]
theorem homeomorphSpecQuotient_apply_asIdeal (hJ : IsAdic J) (p : carrier A) :
    (homeomorphSpecQuotient hJ p).asIdeal = (p : PrimeSpectrum A).asIdeal.map
      (Ideal.Quotient.mk J) := by
  conv_rhs => rw [← (homeomorphSpecQuotient hJ).symm_apply_apply p]
  rw [coe_homeomorphSpecQuotient_symm_apply, comap_asIdeal,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- The identifications of $`\operatorname{Spf} A` with the spectra of two quotients $`A / J` and
$`A / K`, for ideals of definition $`J \le K`, are compatible with the closed immersion
$`\operatorname{Spec} (A / K) \to \operatorname{Spec} (A / J)`. -/
theorem homeomorphSpecQuotient_symm_comap_factor (hJ : IsAdic J) {K : Ideal A} (hK : IsAdic K)
    (hJK : J ≤ K) (q : PrimeSpectrum (A ⧸ K)) :
    (homeomorphSpecQuotient hJ).symm (PrimeSpectrum.comap (Ideal.Quotient.factor hJK) q) =
      (homeomorphSpecQuotient hK).symm q := by
  ext1
  rw [coe_homeomorphSpecQuotient_symm_apply, coe_homeomorphSpecQuotient_symm_apply,
    ← comap_comp_apply, Ideal.Quotient.factor_comp_mk]

end Quotient

section BasicOpen

/-- The basic open set $`D(f)` of the underlying space of $`\operatorname{Spf} A`: the open primes
of {lean}`A` not containing {lean}`f`. -/
def basicOpen (f : A) : Opens (carrier A) :=
  (PrimeSpectrum.basicOpen f).comap ⟨Subtype.val, continuous_subtypeVal⟩

@[simp]
theorem mem_basicOpen {f : A} {p : carrier A} :
    p ∈ basicOpen f ↔ f ∉ (p : PrimeSpectrum A).asIdeal :=
  Iff.rfl

@[simp]
theorem basicOpen_one : basicOpen (1 : A) = ⊤ := by
  ext p
  simpa using (Ideal.ne_top_iff_one _).mp p.val.isPrime.ne_top

@[simp]
theorem basicOpen_zero : basicOpen (0 : A) = ⊥ := by
  ext p
  simp

theorem basicOpen_mul (f g : A) : basicOpen (f * g) = basicOpen f ⊓ basicOpen g := by
  ext p
  simp [p.val.isPrime.mul_mem_iff_mem_or_mem, not_or]

/-- The basic open sets $`D(f)` form a basis of the topology of the underlying space of
$`\operatorname{Spf} A`. -/
theorem isBasis_basicOpen : Opens.IsBasis (Set.range (basicOpen (A := A))) := by
  rw [Opens.IsBasis, ← Set.range_comp]
  convert IsInducing.subtypeVal.isTopologicalBasis (isTopologicalBasis_basic_opens (R := A))
  ext
  simp [basicOpen, Function.comp_def]

/-- Every point of an open set {lean}`U` of $`\operatorname{Spf} A` has a basic open neighbourhood
$`D(f) \subseteq U`. -/
theorem exists_basicOpen_le {U : Opens (carrier A)} {p : carrier A} (hp : p ∈ U) :
    ∃ f : A, p ∈ basicOpen f ∧ basicOpen f ≤ U := by
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ := Opens.isBasis_iff_nbhd.mp isBasis_basicOpen hp
  exact ⟨f, hpf, hfU⟩

/-- Every open set {lean}`U` of $`\operatorname{Spf} A` is covered by the basic open sets
$`D(f) \subseteq U`. -/
theorem le_iSup_basicOpen_le (U : Opens (carrier A)) :
    U ≤ ⨆ p : { f : A // basicOpen f ≤ U }, basicOpen p.val := fun _ hz ↦
  let ⟨f, hzf, hfU⟩ := exists_basicOpen_le hz
  Opens.mem_iSup.mpr ⟨⟨f, hfU⟩, hzf⟩

/-- If {lean}`I` defines the topology of {lean}`A`, every basic open set $`D(f)` of
$`\operatorname{Spf} A` is quasi-compact. -/
theorem isCompact_basicOpen (hI : IsAdic I) (f : A) :
    IsCompact (basicOpen f : Set (carrier A)) := by
  rw [IsInducing.subtypeVal.isCompact_iff, basicOpen, Opens.coe_comap, ContinuousMap.coe_mk,
    Set.image_preimage_eq_inter_range, Subtype.range_val]
  exact (PrimeSpectrum.isCompact_basicOpen f).inter_right (isClosed_carrier hI)

/-- If {lean}`I` defines the topology of {lean}`A`, every basic open set $`D(f)` of
$`\operatorname{Spf} A` is a compact space under the subspace topology. -/
theorem compactSpace_basicOpen (hI : IsAdic I) (f : A) : CompactSpace (basicOpen f) :=
  isCompact_iff_compactSpace.mp (isCompact_basicOpen hI f)

/-- If {lean}`I` defines the topology of {lean}`A`, then $`D(g) \subseteq D(f)` in
$`\operatorname{Spf} A` if and only if {lean}`g` lies in the radical of $`f A + I`, that is, if and
only if {lean}`f` divides a power of {lean}`g` modulo {lean}`I`. -/
theorem basicOpen_le_basicOpen_iff (hI : IsAdic I) {f g : A} :
    basicOpen g ≤ basicOpen f ↔ g ∈ (Ideal.span {f} ⊔ I).radical := by
  rw [← Ideal.span_singleton_le_iff_mem, ← zeroLocus_subset_zeroLocus_iff, zeroLocus_sup,
    zeroLocus_span, zeroLocus_span]
  refine ⟨fun h p ⟨hf, hp⟩ ↦ ?_, fun h p hg hf ↦ hg ?_⟩
  · rw [mem_zeroLocus, Set.singleton_subset_iff] at hf ⊢
    rw [mem_zeroLocus, SetLike.coe_subset_coe] at hp
    by_contra hg
    exact h (x := ⟨p, (mem_carrier_iff_le hI).mpr hp⟩) hg hf
  · exact Set.singleton_subset_iff.mp
      (h ⟨Set.singleton_subset_iff.mpr hf, (mem_carrier_iff_le hI).mp p.property⟩)

/-- If {lean}`I` defines the topology of {lean}`A`, then $`D(f)` is empty if and only if {lean}`f`
lies in the radical of {lean}`I`, that is, if and only if {lean}`f` is nilpotent modulo {lean}`I`.
-/
theorem basicOpen_eq_bot_iff (hI : IsAdic I) {f : A} :
    basicOpen f = ⊥ ↔ f ∈ I.radical := by
  rw [← le_bot_iff, ← basicOpen_zero, basicOpen_le_basicOpen_iff hI,
    Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]

end BasicOpen

section Comap

variable {B : Type*} [CommRing B] [TopologicalSpace B] {C : Type*} [CommRing C]
  [TopologicalSpace C]

/-- A continuous ring homomorphism $`\varphi : B \to A` pulls open primes of {lean}`A` back to open
primes of {lean}`B`, so it induces a continuous map from the underlying space of
$`\operatorname{Spf} A` to that of $`\operatorname{Spf} B` (EGA I, Ch. I, 10.2.1). -/
def comap (φ : B →+* A) (hφ : Continuous φ) : C(carrier A, carrier B) where
  toFun p := ⟨PrimeSpectrum.comap φ p, p.property.preimage hφ⟩
  continuous_toFun := ((continuous_comap φ).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_comap_apply (φ : B →+* A) (hφ : Continuous φ) (p : carrier A) :
    (comap φ hφ p : PrimeSpectrum B) = PrimeSpectrum.comap φ p :=
  (rfl)

@[simp]
theorem comap_id : comap (RingHom.id A) continuous_id = ContinuousMap.id (carrier A) :=
  (rfl)

theorem comap_comp (φ : B →+* A) (hφ : Continuous φ) (ψ : C →+* B) (hψ : Continuous ψ) :
    comap (φ.comp ψ) (hφ.comp hψ) = (comap ψ hψ).comp (comap φ hφ) :=
  (rfl)

/-- The preimage of $`D(b)` under the map induced by $`\varphi : B \to A` is $`D(\varphi b)`. -/
@[simp]
theorem comap_basicOpen (φ : B →+* A) (hφ : Continuous φ) (b : B) :
    (basicOpen b).comap (comap φ hφ) = basicOpen (φ b) :=
  (rfl)

end Comap

end TauCeti.FormalScheme.Spf
