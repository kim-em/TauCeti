/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
public import TauCeti.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The inertia subgroups generate the Galois group of a number field

Let $`K` be a number field that is Galois over $`\mathbb{Q}`, with Galois group $`G` acting on
the ring of integers $`\mathcal{O}_K`. Each maximal ideal $`P` of $`\mathcal{O}_K` carries an
inertia subgroup $`I_G(P)`, the elements of $`G` acting trivially on $`\mathcal{O}_K / P`, and its
cardinality is the ramification index of $`P` over $`\mathbb{Z}`
({name}`Ideal.card_inertia_eq_ramificationIdx`, in
{module}`TauCeti.NumberTheory.RamificationInertia.Galois`). This file proves that these subgroups
generate all of $`G`:

$`\bigvee_{P \in \operatorname{MaxSpec}(\mathcal{O}_K)} I_G(P) = \top`.

The engine is a dictionary between ramification in an intermediate field and containment of
inertia subgroups. For a subgroup $`H` with fixed field $`F` and a prime $`P` of $`\mathcal{O}_K`,
the prime of $`\mathcal{O}_F` below $`P` is unramified over $`\mathbb{Z}` exactly when
$`I_G(P) \le H`: multiplicativity of ramification in the tower
$`\mathbb{Z} \subseteq \mathcal{O}_F \subseteq \mathcal{O}_K` writes $`e(P / \mathbb{Z})` as
$`e(\mathfrak{q} / \mathbb{Z}) \cdot e(P / \mathcal{O}_F)`, and the two absolute indices are the
cardinalities of $`I_G(P)` and of $`I_H(P)`, which is $`I_G(P) \sqcap H`. Quantifying over the
primes above a rational prime $`p` turns this into a test for ramification of $`p` in $`F`, and
when the Galois group is commutative all those primes share an inertia subgroup, so a single prime
upstairs suffices.

Generation is then Minkowski's theorem. If $`H` contains every inertia subgroup, the dictionary
makes its fixed field $`F` unramified over $`\mathbb{Q}` at every finite prime, and Minkowski's
bound on the discriminant ({name}`NumberField.exists_not_isUnramifiedIn`) leaves
$`F = \mathbb{Q}`, that is $`H = \top`.

This is the missing input flagged as a TODO of
{module -checked}`Mathlib.RingTheory.Polynomial.Morse`, whose
[Polynomial.Splits.surjective\_toPermHom\_of\_iSup\_inertia\_eq\_top][morse-surjective] takes
generation by inertia subgroups as a hypothesis.

The second half of the file draws the consequence that genus theory needs. If $`M` is abelian over
$`\mathbb{Q}` and unramified at all finite places over the fixed field $`F` of a subgroup $`H`,
then the inertia subgroup of a prime of $`\mathcal{O}_M` meets $`\operatorname{Gal}(M/F)`
trivially, so every element of it is killed by the index of $`H`. Generation by inertia promotes
this to all of $`\operatorname{Gal}(M/\mathbb{Q})`, whose exponent therefore divides
$`[\operatorname{Gal}(M/\mathbb{Q}) : H] = [F : \mathbb{Q}]`. Taking $`F` quadratic is the
classical first step towards the genus field being multiquadratic; the passage from exponent $`2`
to a compositum of quadratic fields is Kummer theory over $`\mathbb{Q}` and is not formalised here.

## Main results

* {forward}`NumberField.ramificationIdx_under_eq_one_iff_inertia_le`: unramifiedness of the
  intermediate prime below $`P` is containment of the inertia subgroup of $`P`.
* {forward}`NumberField.notMem_ramifiedPrimes_iff_forall_inertia_le`: the same dictionary for a
  rational prime, quantified over the primes of $`\mathcal{O}_K` above it.
* {forward}`NumberField.notMem_ramifiedPrimes_iff_inertia_le`: for a commutative Galois group, one
  prime upstairs suffices.
* {forward}`NumberField.eq_top_of_forall_inertia_le`: a subgroup of $`G` containing every inertia
  subgroup is $`\top`.
* {forward}`NumberField.iSup_inertia_eq_top`: the packaged generation statement.
* {forward}`NumberField.disjoint_inertia_of_ramificationIdx_eq_one`: if $`P` is unramified over
  the fixed field of $`H`, then the inertia subgroup at $`P` meets $`H` trivially.
* {forward}`NumberField.pow_index_eq_one_of_isUnramifiedIn`: if $`G` is abelian and $`K` is
  unramified over the fixed field $`F` of $`H` at every prime of $`\mathcal{O}_F`, then the
  exponent of $`G` divides the index $`[G : H]`, which is the degree $`[F : \mathbb{Q}]`
  ({name}`Module.finrank`) by {name}`IsGaloisGroup.index_eq_finrank` (in
  {module}`TauCeti.FieldTheory.Galois.IsGaloisGroup`).
* {forward}`NumberField.aut_exponent_dvd_finrank_of_isUnramifiedIn`: the resulting degree bound
  for the automorphism group of an abelian number-field extension and an arbitrary intermediate
  field.
* {forward}`NumberField.ramifiedPrimes_iSup`: a compositum of intermediate fields of a number
  field ramifies exactly at the primes ramifying in one of them.
* {forward}`TauCeti.NumberField.exists_mem_inertia_apply_eq_neg`: if a prime $`p` ramifies in the
  quadratic field generated by a square root $`x` of a rational number, then every prime above
  $`p` has an inertia element negating $`x`.

## References

Generation of a Galois group by inertia subgroups is Section 4.4 of J. P. Serre, _Topics in
Galois Theory_; the genus-theoretic consequence is the standard proof that the
genus field is multiquadratic, as in D. A. Cox, _Primes of the Form x² + ny²_, §6.A, and
F. Lemmermeyer, _Reciprocity Laws: from Euler to Eisenstein_, §2.2.

[morse-surjective]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Morse.html#Polynomial.Splits.surjective_toPermHom_of_iSup_inertia_eq_top
-/

public section

open scoped NumberField

namespace NumberField

/-- *A number field unramified at every finite prime is $`\mathbb{Q}`.* If every nonzero prime of
{lean}`𝓞 F` is unramified over $`\mathbb{Z}`, then {lean}`Module.finrank ℚ F = 1`. This is
Minkowski's bound on the discriminant, in the form {name}`NumberField.exists_not_isUnramifiedIn`. -/
theorem finrank_eq_one_of_forall_ramificationIdx_eq_one {F : Type*} [Field F] [NumberField F]
    (h : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1) :
    Module.finrank ℚ F = 1 := by
  by_contra hne
  obtain ⟨p, hp, hnu⟩ := NumberField.exists_not_isUnramifiedIn (K := F) (𝒪 := 𝓞 F) hne
  refine hnu (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun q _ hqp => ?_)
  have : q.LiesOver (Ideal.span {(p : ℤ)}) := hqp
  refine h q inferInstance (Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) ?_ q)
  simpa using hp.ne_zero

section Intermediate

variable {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]
  {F : Type*} [Field F] [NumberField F] [Algebra F K]

omit [NumberField F] in
/-- *Unramifiedness in an intermediate field is containment of inertia.* Let {lean}`H` be a subgroup
of {lean}`G` with fixed field {lean}`F`, and let {lean}`P` be a prime of {lean}`𝓞 K`. The prime of
{lean}`𝓞 F` below {lean}`P` is unramified over $`\mathbb{Z}` exactly when the inertia subgroup of
{lean}`P` is contained in {lean}`H`.

Both directions come from one computation: multiplicativity of ramification in the tower
$`\mathbb{Z} \subseteq \mathcal{O} F \subseteq \mathcal{O} K` writes $`e(P / \mathbb{Z})` as
$`e(\mathfrak{q} / \mathbb{Z}) \cdot e(P / \mathcal{O}(F))`, while
{name}`Ideal.card_inertia_eq_ramificationIdx` reads the two absolute indices as the cardinalities of
{lean}`P.inertia G` and of {lean}`P.inertia H`, which is {lean}`P.inertia G ⊓ H`. So
$`e(\mathfrak{q} / \mathbb{Z}) = 1` says exactly that the intersection is everything.

{forward}`NumberField.disjoint_inertia_of_ramificationIdx_eq_one` is the complementary statement,
about {lean}`P` being unramified over {lean}`𝓞 F` rather than $`\mathfrak{q}` over $`\mathbb{Z}`. -/
theorem ramificationIdx_under_eq_one_iff_inertia_le (H : Subgroup G) [IsGaloisGroup H F K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) :
    (P.under (𝓞 F)).ramificationIdx ℤ = 1 ↔ P.inertia G ≤ H := by
  have : Finite G := IsGaloisGroup.finite G ℚ K
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have : P.IsPrime := hP
  have : IsGaloisGroup H (𝓞 F) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 K) F K
  have htower : P.ramificationIdx ℤ
      = (P.under (𝓞 F)).ramificationIdx ℤ * P.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 F)) P
  have hinf : Nat.card ((P.inertia G ⊓ H : Subgroup G)) = P.ramificationIdx (𝓞 F) := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) H P,
      ← AddSubgroup.inertia_map_subtype (I := P.toAddSubgroup) H]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv).symm
  rw [← Ideal.card_inertia_eq_ramificationIdx ℤ G P] at htower
  constructor
  · intro hq
    rw [hq, one_mul, ← hinf] at htower
    have hle : (P.inertia G ⊓ H : Subgroup G) ≤ P.inertia G := inf_le_left
    have htop : (P.inertia G ⊓ H).subgroupOf (P.inertia G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]; exact htower.symm)
    exact le_trans (Subgroup.subgroupOf_eq_top.mp htop) inf_le_right
  · intro hle
    rw [inf_of_le_left hle] at hinf
    rw [← hinf] at htower
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.inertia G))
      (by rw [one_mul]; exact htower.symm)

/-- *Ramification of a rational prime in an intermediate field, read off the inertia subgroups.* Let
{lean}`H` be a subgroup of {lean}`G` with fixed field {lean}`F`. A rational prime {lean}`p` is
unramified in {lean}`F` exactly when the inertia subgroup of every prime of {lean}`𝓞 K` above
{lean}`p` is contained in {lean}`H`.

Every prime of {lean}`𝓞 F` above {lean}`p` is the prime below some prime of {lean}`𝓞 K` above
{lean}`p`, so this is {name}`NumberField.ramificationIdx_under_eq_one_iff_inertia_le` quantified
over the primes upstairs. -/
theorem notMem_ramifiedPrimes_iff_forall_inertia_le (H : Subgroup G) [IsGaloisGroup H F K]
    {p : ℕ} (hp : p.Prime) :
    p ∉ ramifiedPrimes F ↔ ∀ P : Ideal (𝓞 K), P.IsPrime →
      P.LiesOver (Ideal.span {(p : ℤ)}) → P.inertia G ≤ H := by
  have hmem : p ∉ ramifiedPrimes F ↔ Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    simp only [mem_ramifiedPrimes_iff, not_and, not_not]
    exact ⟨fun h => h hp, fun h _ => h⟩
  rw [hmem, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h P hP hPp
    have : P.IsPrime := hP
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
    rw [← ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P hP]
    exact h (P.under (𝓞 F)) inferInstance
  · intro hle r hr hrp
    have : r.IsPrime := hr
    have : r.LiesOver (Ideal.span {(p : ℤ)}) := hrp
    obtain ⟨P', hP'p, hP'r⟩ := (inferInstance : Nonempty (Ideal.primesOver r (𝓞 K))).some
    have : P'.IsPrime := hP'p
    have : P'.LiesOver r := hP'r
    have hP'p2 : P'.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans P' r _
    have := (ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P' hP'p).mpr
      (hle P' hP'p hP'p2)
    rwa [← Ideal.over_def (A := 𝓞 F) P' r] at this

/-- *Ramification of a rational prime in an intermediate field, tested at one prime upstairs.* Let
{lean}`H` be a subgroup of the abelian Galois group {lean}`G` with fixed field {lean}`F`, and let
{lean}`P` be a prime of {lean}`𝓞 K` above the rational prime {lean}`p`. Then {lean}`p` is unramified
in {lean}`F` exactly when the inertia subgroup of {lean}`P` is contained in {lean}`H`.

Only one prime {lean}`P` above {lean}`p` has to be inspected: a commutative Galois group acts
transitively on the primes above {lean}`p` and translation conjugates inertia subgroups, so they all
share one inertia subgroup ({name}`Ideal.inertia_eq_of_liesOver`). -/
theorem notMem_ramifiedPrimes_iff_inertia_le [IsMulCommutative G] (H : Subgroup G)
    [IsGaloisGroup H F K] {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hPp : P.LiesOver (Ideal.span {(p : ℤ)})) :
    p ∉ ramifiedPrimes F ↔ P.inertia G ≤ H := by
  have : Finite G := IsGaloisGroup.finite G ℚ K
  have : P.IsPrime := hP
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  rw [notMem_ramifiedPrimes_iff_forall_inertia_le (K := K) (F := F) H hp]
  refine ⟨fun h => h P hP hPp, fun h P' hP' hP'p => ?_⟩
  have : P'.IsPrime := hP'
  have : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'p
  exact (Ideal.inertia_eq_of_liesOver (Ideal.span {(p : ℤ)}) P' P G).trans_le h

end Intermediate

section Generation

variable {K : Type*} [Field K] [NumberField K] (G : Type*) [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]

variable {G} in
/-- *A subgroup containing every inertia subgroup is everything.* Let {lean}`K` be a number field
Galois over $`\mathbb{Q}` with Galois group {lean}`G`. If a subgroup {lean}`H` of {lean}`G` contains
the inertia subgroup of every maximal ideal of {lean}`𝓞 K`, then $`H = \top`.

The fixed field $`F` of {lean}`H` inherits no ramification: for a prime $`P` of {lean}`𝓞 K` the
inertia subgroups of $`P` in {lean}`H` and in {lean}`G` coincide, so the ramification indices
$`e(P / \mathbb{Z})` and $`e(P / \mathcal{O} F)` agree and the intermediate index
$`e(\mathfrak{q} / \mathbb{Z})` is $`1`. By Minkowski's theorem a number field unramified over
$`\mathbb{Q}` is $`\mathbb{Q}`, so $`F = \mathbb{Q}`. -/
theorem eq_top_of_forall_inertia_le {H : Subgroup G}
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.inertia G ≤ H) : H = ⊤ := by
  classical
  have : Finite G := IsGaloisGroup.finite G ℚ K
  set F : IntermediateField ℚ K := FixedPoints.intermediateField H
  let _ : NumberField F := NumberField.of_intermediateField F
  -- Every nonzero prime of `𝓞 F` is unramified over `ℤ`.
  have hq : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1 := by
    intro q hqp hq0
    have : q.IsPrime := hqp
    obtain ⟨P, hPp, hPq⟩ := (inferInstance : Nonempty (Ideal.primesOver q (𝓞 K))).some
    have : P.IsPrime := hPp
    have : P.LiesOver q := hPq
    have hPmax : P.IsMaximal := hPp.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hq0 P)
    have hunr := (ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P hPp).mpr (h P hPmax)
    rwa [← Ideal.over_def (A := 𝓞 F) P q] at hunr
  -- Hence `F` is unramified over `ℚ`, so `F = ℚ` by Minkowski's theorem, and `H` has index `1`.
  exact Subgroup.index_eq_one.mp ((IsGaloisGroup.index_eq_finrank H ℚ F K).trans
    (finrank_eq_one_of_forall_ramificationIdx_eq_one hq))

/-- *The inertia subgroups generate the Galois group.* For a number field {lean}`K` Galois over
$`\mathbb{Q}` with Galois group {lean}`G`, the supremum of the inertia subgroups of the maximal
ideals of {lean}`𝓞 K` is {lean}`(⊤ : Subgroup G)`. -/
@[simp] theorem iSup_inertia_eq_top : ⨆ P : MaximalSpectrum (𝓞 K), P.asIdeal.inertia G = ⊤ :=
  eq_top_of_forall_inertia_le fun P hP =>
    le_iSup (fun Q : MaximalSpectrum (𝓞 K) => Q.asIdeal.inertia G) ⟨P, hP⟩

end Generation

section Unramified

variable {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]
  {F : Type*} [Field F] [Algebra F K]

omit [IsGaloisGroup G ℚ K] in
/-- *The inertia subgroup at an unramified prime meets {lean}`H` trivially.* Let {lean}`H` be a
subgroup of {lean}`G` whose fixed field is {lean}`F`. If {lean}`P` is unramified over {lean}`𝓞 F`,
then the inertia subgroup of {lean}`P` is disjoint from {lean}`H`, since its intersection with
{lean}`H` is the inertia subgroup of {lean}`P` over {lean}`𝓞 F`, of order
$`e(P / \mathcal{O} F) = 1`. -/
theorem disjoint_inertia_of_ramificationIdx_eq_one (H : Subgroup G) [IsGaloisGroup H F K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hunr : P.ramificationIdx (𝓞 F) = 1) :
    Disjoint (P.inertia G) H := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have : P.IsPrime := hP
  have : IsGaloisGroup H (𝓞 F) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 K) F K
  rw [← Subgroup.subgroupOf_eq_bot]
  refine Subgroup.eq_bot_of_card_eq _ ?_
  rw [AddSubgroup.subgroupOf_inertia, Ideal.card_inertia_eq_ramificationIdx (𝓞 F) H P]
  exact hunr

omit [IsGaloisGroup G ℚ K] in
/-- *The index of {lean}`H` kills inertia at a prime unramified over the fixed field.* If {lean}`H`
is a normal subgroup of {lean}`G` with fixed field {lean}`F` and {lean}`P` is unramified over
{lean}`𝓞 F`, then every element of the inertia subgroup at {lean}`P` is killed by {lean}`H.index`:
its {lean}`H.index`-th power lies in {lean}`H`, and it lies in the inertia subgroup, which meets
{lean}`H` trivially. If the index is infinite, {lean}`H.index = 0` and the equality is immediate; no
finiteness assumption on {lean}`G` is needed. -/
theorem pow_index_eq_one_of_ramificationIdx_eq_one {H : Subgroup G} [H.Normal]
    [IsGaloisGroup H F K] {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hunr : P.ramificationIdx (𝓞 F) = 1) {g : G} (hg : g ∈ P.inertia G) : g ^ H.index = 1 := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  by_cases hi : H.index = 0
  · simp [hi]
  have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have : Finite H := IsGaloisGroup.finite H F K
  have : H.FiniteIndex := ⟨hi⟩
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex H).2
    ⟨inferInstance, inferInstance⟩
  exact Subgroup.disjoint_def.mp (disjoint_inertia_of_ramificationIdx_eq_one H P hP hunr)
    (pow_mem hg _) (H.pow_index_mem g)

open scoped IsMulCommutative in
/-- *An abelian extension of $`\mathbb{Q}` unramified over a subfield has exponent dividing its
degree.* Let {lean}`K` be a number field, Galois over $`\mathbb{Q}` with abelian Galois group
{lean}`G`, and let {lean}`H` be a subgroup whose fixed field {lean}`F` has every prime unramified in
{lean}`𝓞 K`. Then {lean}`g ^ H.index = 1` for every $`g : G`, and {lean}`H.index` is
$`[F : \mathbb{Q}]` by {name}`IsGaloisGroup.index_eq_finrank`.

Indeed each inertia subgroup is killed by {lean}`H.index`
({name}`NumberField.pow_index_eq_one_of_ramificationIdx_eq_one`), and in an abelian group the
elements killed by a fixed exponent form a subgroup; since the inertia subgroups generate {lean}`G`
({name}`NumberField.eq_top_of_forall_inertia_le`), that subgroup is all of {lean}`G`.

For {lean}`F` quadratic this says that an abelian extension of $`\mathbb{Q}` unramified over a
quadratic subfield has exponent dividing $`2`; by Kummer theory over $`\mathbb{Q}` — not formalised
here — such an extension is a compositum of quadratic fields. -/
theorem pow_index_eq_one_of_isUnramifiedIn [IsMulCommutative G] (H : Subgroup G)
    [IsGaloisGroup H F K]
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → Algebra.IsUnramifiedIn (𝓞 K) q) (g : G) :
    g ^ H.index = 1 := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have h : (powMonoidHom H.index : G →* G).ker = ⊤ :=
    eq_top_of_forall_inertia_le fun P hP x hx => by
      have : P.IsPrime := hP.isPrime
      simpa [MonoidHom.mem_ker] using
        pow_index_eq_one_of_ramificationIdx_eq_one (F := F) (H := H) hP.isPrime
          ((hunr (P.under (𝓞 F)) inferInstance).ramificationIdx_eq_one inferInstance) hx
  simpa [MonoidHom.mem_ker] using
    (h ▸ Subgroup.mem_top g : g ∈ (powMonoidHom H.index : G →* G).ker)

end Unramified

end NumberField

namespace NumberField

open scoped IsMulCommutative NumberField

variable {M : Type*} [Field M] [NumberField M] [IsAbelianGalois ℚ M]

/-- *An abelian extension unramified over a subfield has exponent dividing its degree.* Let
$`M / \mathbb{Q}` be an abelian number-field extension and let $`F \subseteq M`. If every finite
prime of {lean}`F` is unramified in {lean}`M`, then
$`\operatorname{exponent}(\operatorname{Gal}(M/\mathbb{Q})) \mid [F : \mathbb{Q}]`. -/
theorem aut_exponent_dvd_finrank_of_isUnramifiedIn (F : IntermediateField ℚ M)
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 M) q) :
    Monoid.exponent (M ≃ₐ[ℚ] M) ∣ Module.finrank ℚ F := by
  let _ : NumberField F := NumberField.of_intermediateField F
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro σ
  let H : Subgroup (M ≃ₐ[ℚ] M) := fixingSubgroup (M ≃ₐ[ℚ] M) (F : Set M)
  have hpow := NumberField.pow_index_eq_one_of_isUnramifiedIn H (fun q hq => by
    by_cases hq0 : q = ⊥
    · subst q
      exact Algebra.isUnramifiedIn_bot (R := 𝓞 F) (S := 𝓞 M)
    · exact hunr q hq hq0) σ
  rw [IsGaloisGroup.index_eq_finrank H ℚ F M] at hpow
  exact hpow

end NumberField

namespace NumberField

private theorem ramifiedPrimes_iSup_of_isGalois
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Sort*} (E : ι → IntermediateField ℚ K) :
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) = ⋃ i, ramifiedPrimes (E i) := by
  ext p
  rw [Set.mem_iUnion, ← not_iff_not, not_exists]
  by_cases hp : p.Prime
  · have key (F : IntermediateField ℚ K) : p ∉ ramifiedPrimes F ↔
        ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
          F ≤ IntermediateField.fixedField (P.inertia Gal(K/ℚ)) := by
      rw [notMem_ramifiedPrimes_iff_forall_inertia_le (K := K) (F := F)
        (fixingSubgroup Gal(K/ℚ) (F : Set K)) hp]
      exact forall₃_congr fun P _ _ ↦
        (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).symm
    simp only [key, iSup_le_iff]
    exact ⟨fun h i P hP hPp => h P hP hPp i, fun h P hP hPp i => h i P hP hPp⟩
  · simp [mem_ramifiedPrimes_iff, hp]

/-- *The ramified primes of a compositum.* Let {lean}`K` be a number field and let $`E(i)` be
intermediate fields of {lean}`K`. A rational prime ramifies in the compositum {lean}`⨆ i, E i`
exactly when it ramifies in one of the $`E(i)`. -/
@[simp] theorem ramifiedPrimes_iSup {K : Type*} [Field K] [NumberField K]
    {ι : Sort*} (E : ι → IntermediateField ℚ K) :
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) = ⋃ i, ramifiedPrimes (E i) := by
  classical
  let A := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] A := IsAlgClosed.lift
  let N : IntermediateField ℚ A := IntermediateField.normalClosure ℚ K A
  let _ : NumberField N := NumberField.of_module_finite ℚ N
  let g : K →ₐ[ℚ] N := f.codRestrict N.toSubalgebra fun x =>
    f.fieldRange_le_normalClosure ⟨x, rfl⟩
  have hmap : (⨆ i, E i).map g = (⨆ i, (E i).map g : IntermediateField ℚ N) :=
    IntermediateField.map_iSup g E
  calc
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) =
        ramifiedPrimes ((⨆ i, E i).map g) :=
      ((⨆ i, E i).equivMap g).ramifiedPrimes_eq
    _ = ramifiedPrimes (⨆ i, (E i).map g : IntermediateField ℚ N) :=
      congrArg (fun F : IntermediateField ℚ N => ramifiedPrimes F) hmap
    _ = ⋃ i, ramifiedPrimes ((E i).map g) := ramifiedPrimes_iSup_of_isGalois _
    _ = ⋃ i, ramifiedPrimes (E i) := by
      congr 1
      funext i
      exact ((E i).equivMap g).ramifiedPrimes_eq.symm

end NumberField

namespace TauCeti.NumberField

open _root_.NumberField

/-- *Inertia negates a square root generating a ramified quadratic field.* Let $`K / \mathbb{Q}` be
Galois, let $`x \in K` square to a rational number, and let {lean}`p` be a prime ramifying in
$`\mathbb{Q}(x)`. Then the inertia group of every prime {lean}`Q` of {lean}`𝓞 K` above {lean}`p`
contains an automorphism $`\tau` with $`\tau x = -x`. -/
theorem exists_mem_inertia_apply_eq_neg {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {x : K} {c : ℚ} (hx : x ^ 2 = algebraMap ℚ K c) {p : ℕ}
    (hp : p ∈ ramifiedPrimes (IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K))
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ τ ∈ Q.inertia (K ≃ₐ[ℚ] K), τ x = -x := by
  -- Some prime `P` above `p` has an inertia element `σ` moving `x`. The prime `Q` is a Galois
  -- translate `g • P`, its inertia group contains `g σ g⁻¹`, and conjugation preserves the sign by
  -- which an automorphism acts on `x`, since every automorphism sends `x` to `± x`.
  have hpp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp
  let _ : NumberField (IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K) :=
    NumberField.of_intermediateField _
  obtain ⟨P, hP, hPp, hPx⟩ : ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ¬ P.inertia (K ≃ₐ[ℚ] K) ≤ fixingSubgroup (K ≃ₐ[ℚ] K)
        ((IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K) : Set K) := by
    by_contra hcon
    push Not at hcon
    exact (NumberField.notMem_ramifiedPrimes_iff_forall_inertia_le (K := K)
      (F := IntermediateField.adjoin ℚ {x}) _ hpp).mpr hcon hp
  obtain ⟨σ, hσI, hσx⟩ := not_le_iff_exists_mem_notMem.mp hPx
  rw [TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple, MulAction.mem_stabilizer_iff,
    AlgEquiv.smul_def] at hσx
  have hσneg : σ x = -x :=
    (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq σ hx).resolve_left hσx
  have : P.IsPrime := hP
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  obtain ⟨g, rfl⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P Q (K ≃ₐ[ℚ] K)
  refine ⟨g * σ * g⁻¹, ?_, ?_⟩
  · rw [Ideal.mem_inertia_pointwise_smul_iff]
    simpa [mul_assoc] using hσI
  · have hy : σ (g⁻¹ x) = -g⁻¹ x := by
      rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq g⁻¹ hx with h | h <;>
        rw [h] <;> simp [hσneg]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hy, map_neg, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]

end TauCeti.NumberField
