/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.Uniform
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate ring $`A_0[1/\pi]` of an element $`\pi`

Let $`A_0` be a commutative ring, $`\pi \in A_0`, and $`A` a localisation of $`A_0` away from
$`\pi`. The _$`\pi`-adic topology_ on $`A = A_0[1/\pi]` is the ring topology whose neighbourhoods of
zero have basis the images $`\pi^n A_0` of the powers of the ideal $`(\pi)`. The image $`A^+` of
$`A_0` is then an open bounded subring on which the topology is the $`\pi`-adic one, and $`\pi`
becomes a topologically nilpotent unit, so $`A` is a Tate ring. If $`\pi` is a nonzerodivisor, then
$`A_0 \to A` is injective, and $`A` is Hausdorff, resp. complete, as soon as $`A_0` is
$`\pi`-adically separated, resp. precomplete.

This is how complete Tate rings are made out of $`\pi`-adically complete rings: the untilt
$`W(R^+)[1/[\varpi]] / J` of a perfectoid Tate pair $`(R, R^+)` of characteristic $`p` along a
primitive ideal $`J`, with $`A_0 = W(R^+) / J` and $`\pi` the class of $`[\varpi]`, and more
generally the Tate ring $`R_0[1/\pi]` of an integral perfectoid ring $`R_0` with a nonzerodivisor
$`\pi`, carry this topology. It is Wedhorn's localisation topology with numerator $`\pi` and
denominator $`\pi` on the $`\pi`-adic ring $`A_0`; here $`A_0` need carry no topology, which is the
situation of these constructions.

The topology {forward}`TauCeti.Huber.awayTopology` is a definition, not an instance, since $`A` is
an arbitrary localisation. The results about it are stated for any topology on $`A` whose
neighbourhoods of zero have the basis $`\pi^n A_0`, so that they apply equally to a carrier with its
own topology instance; {forward}`TauCeti.Huber.hasBasis_nhds_zero_awayTopology` supplies the basis
for {forward (full := TauCeti.Huber.awayTopology)}`awayTopology` itself.

## Main definitions

* {forward}`TauCeti.Huber.awayNhd` of $`\pi`, $`A`, $`n`: the additive subgroup $`\pi^n A_0` of
  $`A`.
* {forward}`TauCeti.Huber.awayTopology` of $`\pi`, $`A`: the ring topology on $`A` with basis
  $`\pi^n A_0`.
* {forward}`TauCeti.Huber.awayUniformSpace` of $`\pi`, $`A`: the additive group uniformity of
  {forward (full := TauCeti.Huber.awayTopology)}`awayTopology` of $`\pi`, $`A`.

## Main results

* {forward}`TauCeti.Huber.isTopologicalRing_awayTopology`,
  {forward}`TauCeti.Huber.nonarchimedeanRing_awayTopology`:
  {forward (full := TauCeti.Huber.awayTopology)}`awayTopology` is a nonarchimedean ring topology.
* {forward}`TauCeti.Huber.hasBasis_awayNhd_of_pow_associated`: the $`\pi`-adic and $`w`-adic
  neighbourhood bases are cofinal and give the same neighbourhood filter of zero when $`\pi` is
  associated to $`w^n` with $`n \ne 0`.
* {forward}`TauCeti.Huber.algebraMap_mem_awayNhd_iff`,
  {forward}`TauCeti.Huber.sModEq_iff_algebraMap_sub_mem_awayNhd`: if $`\pi` is a nonzerodivisor,
  $`\pi^n A_0` restricts to the ideal $`(\pi^n)` of $`A_0`.
* {forward}`TauCeti.Huber.isOpen_range_algebraMap_of_hasBasis`,
  {forward}`TauCeti.Huber.isBounded_range_algebraMap_of_hasBasis`: the image of $`A_0` is open and
  bounded.
* {forward}`TauCeti.Huber.isOpen_subring_of_hasBasis`,
  {forward}`TauCeti.Huber.isBounded_subring_of_hasBasis`: the same for a subring $`S \subseteq A`
  with the topology of basis $`\varpi^n S`.
* {forward}`TauCeti.Huber.isPseudoUniformizer_algebraMap_of_hasBasis`: $`\pi` is a pseudouniformiser
  of $`A`.
* {forward}`TauCeti.Huber.isTateRing_of_hasBasis`: $`A` is a Tate ring.
* {forward}`TauCeti.Huber.t2Space_of_hasBasis`: $`A` is Hausdorff if $`\pi` is a nonzerodivisor and
  $`A_0` is $`\pi`-adically separated.
* {forward}`TauCeti.Huber.completeSpace_of_hasBasis`: $`A` is complete if $`\pi` is a nonzerodivisor
  and $`A_0` is $`\pi`-adically precomplete.
* {forward}`TauCeti.Huber.algebraMap_mul_mem_range_of_isPowerBounded`: $`\pi x \in A_0` for every
  power-bounded $`x \in A`, whenever $`\pi` is a nonzerodivisor with
  $`\pi^p \mid a^p \to \pi \mid a` ($`1 < p`).
* {forward}`TauCeti.Huber.isUniform_of_dvd_of_pow_dvd_pow`: $`A = A_0[1/\pi]` is uniform under the
  same hypotheses.

## References

* P. Scholze, _Étale cohomology of diamonds_, Theorem 3.17 and its proof.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.21.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Proposition and Definition 5.51.
-/

public section

open Filter Topology Uniformity
open scoped nonZeroDivisors

namespace TauCeti.Huber

variable {A₀ : Type*} [CommRing A₀] (π : A₀) (A : Type*) [CommRing A] [Algebra A₀ A]

/-- The additive subgroup $`\pi^n A_0` of {lean}`A`: the image of the ideal $`(\pi^n)` of
{lean}`A₀`. These are the basic neighbourhoods of zero of the {lean}`π`-adic topology on
$`A_0[1/\pi]`. -/
def awayNhd (n : ℕ) : AddSubgroup A :=
  (Ideal.span {π ^ n}).toAddSubgroup.map (algebraMap A₀ A).toAddMonoidHom

variable {π A}

/-- An element of {lean}`A` lies in $`\pi^n A_0` exactly when it is the image of a multiple of
$`\pi^n`. -/
@[simp]
theorem mem_awayNhd {n : ℕ} {x : A} :
    x ∈ awayNhd π A n ↔ ∃ a : A₀, algebraMap A₀ A (π ^ n * a) = x := by
  simp only [awayNhd, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by rw [mul_comm]; rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, mul_comm a _⟩, rfl⟩

/-- The image of $`\pi^n a` lies in $`\pi^n A_0`. -/
theorem algebraMap_pow_mul_mem_awayNhd (n : ℕ) (a : A₀) :
    algebraMap A₀ A (π ^ n * a) ∈ awayNhd π A n :=
  mem_awayNhd.mpr ⟨a, rfl⟩

/-- The neighbourhood $`\pi^0 A_0` is the image of {lean}`A₀`. -/
theorem coe_awayNhd_zero : (awayNhd π A 0 : Set A) = Set.range (algebraMap A₀ A) := by
  ext x
  simp

/-- The neighbourhoods $`\pi^n A_0` decrease. -/
theorem awayNhd_antitone : Antitone (awayNhd π A) := fun m n hmn x hx ↦ by
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
  rw [← Nat.add_sub_cancel' hmn, pow_add, mul_assoc]
  exact algebraMap_pow_mul_mem_awayNhd _ _

/-- Multiplication by the image of $`\pi^k a` carries $`\pi^n A_0` into $`\pi^{n+k} A_0`. -/
theorem algebraMap_pow_mul_mul_mem_awayNhd {n k : ℕ} (a : A₀) {x : A} (hx : x ∈ awayNhd π A n) :
    algebraMap A₀ A (π ^ k * a) * x ∈ awayNhd π A (n + k) := by
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hx
  rw [← map_mul, show π ^ k * a * (π ^ n * b) = π ^ (n + k) * (a * b) by ring]
  exact algebraMap_pow_mul_mem_awayNhd _ _

/-- The product of two elements of $`\pi^n A_0` lies in $`\pi^n A_0`. -/
theorem mul_mem_awayNhd {n : ℕ} {x y : A} (hx : x ∈ awayNhd π A n) (hy : y ∈ awayNhd π A n) :
    x * y ∈ awayNhd π A n := by
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
  exact awayNhd_antitone (Nat.le_add_right n n) (algebraMap_pow_mul_mul_mem_awayNhd a hy)

variable [IsLocalization.Away π A]

/-- Multiplication by a fixed element $`x = a / \pi^k` of $`A_0[1/\pi]` carries $`\pi^{n+k} A_0`
into $`\pi^n A_0`. -/
private theorem exists_mul_mem_awayNhd (x : A) (n : ℕ) :
    ∃ m, ∀ y ∈ awayNhd π A m, x * y ∈ awayNhd π A n := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj π x
  refine ⟨n + k, fun y hy ↦ ?_⟩
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hy
  have hx : x * algebraMap A₀ A (π ^ k) = algebraMap A₀ A a := by rw [map_pow, ha]
  rw [show π ^ (n + k) * b = π ^ k * (π ^ n * b) by ring, map_mul, ← mul_assoc, hx, ← map_mul,
    mul_left_comm]
  exact algebraMap_pow_mul_mem_awayNhd _ _

variable (π A) in
private theorem awayBasis : RingSubgroupsBasis (awayNhd π A) :=
  .of_comm _ (fun i j ↦ ⟨max i j, le_inf (awayNhd_antitone (le_max_left i j))
      (awayNhd_antitone (le_max_right i j))⟩)
    (fun i ↦ ⟨i, fun _ ⟨_, hx, _, hy, hxy⟩ ↦ hxy ▸ mul_mem_awayNhd hx hy⟩)
    fun x i ↦ (exists_mul_mem_awayNhd x i).imp fun _ h y hy ↦ h y hy

variable (π A) in
/-- *The {lean}`π`-adic topology on $`A_0[1/\pi]`*: the ring topology on a localisation {lean}`A` of
{lean}`A₀` away from {lean}`π` whose neighbourhoods of zero have basis the images $`\pi^n A_0` of
the ideals $`(\pi^n)`. It is not an instance; {forward}`hasBasis_nhds_zero_awayTopology` is its
contract. -/
@[instance_reducible] noncomputable def awayTopology : TopologicalSpace A :=
  (awayBasis π A).topology

/-- The contract of {name}`awayTopology`: the subgroups $`\pi^n A_0` are a basis of neighbourhoods
of zero. -/
theorem hasBasis_nhds_zero_awayTopology :
    (@nhds A (awayTopology π A) 0).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A) :=
  (awayBasis π A).hasBasis_nhds_zero

/-- {name}`awayTopology` is a ring topology. -/
theorem isTopologicalRing_awayTopology : @IsTopologicalRing A (awayTopology π A) _ :=
  (awayBasis π A).toRingFilterBasis.isTopologicalRing

/-- {name}`awayTopology` is nonarchimedean. -/
theorem nonarchimedeanRing_awayTopology : @NonarchimedeanRing A _ (awayTopology π A) :=
  (awayBasis π A).nonarchimedean

variable (π A) in
/-- *The {lean}`π`-adic uniformity on $`A_0[1/\pi]`*: the additive group uniformity induced by
{lean}`awayTopology π A`. It is not a global instance. -/
noncomputable abbrev awayUniformSpace : UniformSpace A :=
  letI : TopologicalSpace A := awayTopology π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  IsTopologicalAddGroup.rightUniformSpace A

theorem topologicalSpace_awayUniformSpace :
    (awayUniformSpace π A).toTopologicalSpace = awayTopology π A := (rfl)

theorem isUniformAddGroup_awayUniformSpace :
    letI := awayUniformSpace π A
    IsUniformAddGroup A :=
  letI : TopologicalSpace A := awayTopology π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  isUniformAddGroup_of_addCommGroup

/-- If {lean}`π` is a nonzerodivisor, the image of $`a \in A_0` lies in $`\pi^n A_0` exactly when
$`\pi^n` divides {lean}`a`: the neighbourhoods $`\pi^n A_0` restrict to the {lean}`π`-adic
filtration of {lean}`A₀`. -/
theorem algebraMap_mem_awayNhd_iff (hπ : π ∈ A₀⁰) {n : ℕ} {a : A₀} :
    algebraMap A₀ A a ∈ awayNhd π A n ↔ π ^ n ∣ a := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ algebraMap_pow_mul_mem_awayNhd _ _⟩
  obtain ⟨b, hb⟩ := mem_awayNhd.mp ha
  exact ⟨b, (IsLocalization.injective A (Submonoid.powers_le.mpr hπ) hb).symm⟩

/-- If {lean}`π` is a nonzerodivisor, $`a \equiv b` modulo $`(\pi)^n` in {lean}`A₀` exactly when the
image of $`a - b` lies in $`\pi^n A_0`. -/
theorem sModEq_iff_algebraMap_sub_mem_awayNhd (hπ : π ∈ A₀⁰) {n : ℕ} {a b : A₀} :
    a ≡ b [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule A₀ A₀)] ↔
      algebraMap A₀ A (a - b) ∈ awayNhd π A n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, algebraMap_mem_awayNhd_iff hπ]

/-! ### Topologies with basis $`\pi^n A_0` -/

section HasBasis

variable [TopologicalSpace A]
  (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))
include h

omit [IsLocalization.Away π A] in
/-- *The image of {lean}`A₀` is open* in $`A_0[1/\pi]` for the {lean}`π`-adic topology. -/
theorem isOpen_range_algebraMap_of_hasBasis [SeparatelyContinuousAdd A] :
    IsOpen ((algebraMap A₀ A).range : Set A) := by
  refine AddSubgroup.isOpen_of_mem_nhds (algebraMap A₀ A).range.toAddSubgroup (g := 0) ?_
  rw [Subring.coe_toAddSubgroup, RingHom.coe_range, ← coe_awayNhd_zero]
  exact h.mem_of_mem trivial

omit [IsLocalization.Away π A] in
/-- *The image of {lean}`A₀` is bounded* in $`A_0[1/\pi]` for the {lean}`π`-adic topology. -/
theorem isBounded_range_algebraMap_of_hasBasis :
    IsBounded ((algebraMap A₀ A).range : Set A) := isBounded_iff.mpr fun U hU ↦ by
  obtain ⟨n, -, hn⟩ := h.mem_iff.mp hU
  refine ⟨_, h.mem_of_mem (i := n) trivial, ?_⟩
  rintro _ ⟨x, hx, _, ⟨a, rfl⟩, rfl⟩
  dsimp only
  rw [mul_comm]
  simpa using hn (algebraMap_pow_mul_mul_mem_awayNhd (k := 0) a hx)

/-- *{lean}`π` is a pseudouniformiser* of $`A_0[1/\pi]` for the {lean}`π`-adic topology: it is a
unit, and its powers tend to zero. -/
theorem isPseudoUniformizer_algebraMap_of_hasBasis :
    IsPseudoUniformizer (algebraMap A₀ A π) := by
  refine isPseudoUniformizer_iff.mpr
    ⟨IsLocalization.Away.algebraMap_isUnit π, h.tendsto_right_iff.mpr fun n _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← map_pow, ← Nat.add_sub_cancel' hm, pow_add]
  exact algebraMap_pow_mul_mem_awayNhd _ _

/-- *$`A_0[1/\pi]` is a Tate ring* for the {lean}`π`-adic topology, with pair of definition the
image of {lean}`A₀` and its ideal generated by {lean}`π`
({name}`TauCeti.Huber.PairOfDefinition.ofIsPseudoUniformizer`). -/
theorem isTateRing_of_hasBasis [IsTopologicalRing A] : IsTateRing A :=
  IsTateRing.of_isOpen_isBounded _ (isOpen_range_algebraMap_of_hasBasis h)
    (isBounded_range_algebraMap_of_hasBasis h) (isPseudoUniformizer_algebraMap_of_hasBasis h)

/-- *$`A_0[1/\pi]` is Hausdorff* for the {lean}`π`-adic topology when {lean}`π` is a nonzerodivisor
and {lean}`A₀` is {lean}`π`-adically separated. -/
theorem t2Space_of_hasBasis [IsTopologicalAddGroup A] (hπ : π ∈ A₀⁰)
    [IsHausdorff (Ideal.span {π}) A₀] : T2Space A := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! hU
  have hmem (n : ℕ) : x ∈ awayNhd π A n := hU _ (h.mem_of_mem trivial)
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp (hmem 0)
  refine hx ?_
  rw [IsHausdorff.haus (I := Ideal.span {π}) inferInstance (π ^ 0 * a) fun n ↦
    (sModEq_iff_algebraMap_sub_mem_awayNhd (A := A) hπ).mpr (by simpa using hmem n), map_zero]

omit [IsLocalization.Away π A] in
/-- If {lean}`π` is associated to $`w^n` with $`n \ne 0`, the {lean}`π`-adic and {lean}`w`-adic
neighbourhood bases of zero are cofinal and give the same neighbourhood filter of zero on {lean}`A`.
-/
theorem hasBasis_awayNhd_of_pow_associated {w : A₀} {n : ℕ} (hn : n ≠ 0)
    (hass : Associated π (w ^ n)) :
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun k ↦ (awayNhd w A k : Set A) := by
  obtain ⟨u, hu⟩ := hass
  refine h.to_hasBasis (fun k _ ↦ ⟨k * n, trivial, fun x hx ↦ ?_⟩)
    fun k _ ↦ ⟨k, trivial, fun x hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
    refine mem_awayNhd.mpr ⟨(u : A₀) ^ k * a, ?_⟩
    rw [← mul_assoc, ← mul_pow, hu, ← pow_mul, mul_comm n k]
  · obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
    refine mem_awayNhd.mpr ⟨w ^ (k * (n - 1)) * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a, ?_⟩
    congr 1
    calc w ^ k * (w ^ (k * (n - 1)) * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a)
      _ = (w ^ n) ^ k * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul]
          congr 3
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          dsimp only [Nat.add_one_sub_one]
          rw [Nat.succ_eq_add_one]
          ring
      _ = π ^ k * a := by
          rw [← hu, mul_pow, mul_assoc (π ^ k), ← mul_pow, Units.mul_inv, one_pow, mul_one]

omit [TopologicalSpace A] h in
/-- In the image {lean}`(algebraMap A₀ A).range` of {lean}`A₀` in $`A = A_0[1/\pi]`, if {lean}`π` is
a nonzerodivisor satisfying $`\pi^p \mid a^p \to \pi \mid a`, then the same root divisibility holds
for the image of {lean}`π`. -/
theorem dvd_of_pow_dvd_pow_range_algebraMap {p : ℕ} (hπ : π ∈ A₀⁰)
    (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a) (y : (algebraMap A₀ A).range)
    (hy : (⟨algebraMap A₀ A π, π, rfl⟩ : (algebraMap A₀ A).range) ^ p ∣ y ^ p) :
    (⟨algebraMap A₀ A π, π, rfl⟩ : (algebraMap A₀ A).range) ∣ y := by
  obtain ⟨_, a, rfl⟩ := y
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := hy
  have hca : a ^ p = π ^ p * c := IsLocalization.injective A (Submonoid.powers_le.mpr hπ) <| by
    simpa [map_pow, map_mul] using congrArg Subtype.val hc
  obtain ⟨d, hd⟩ := hroot a ⟨c, hca⟩
  exact ⟨⟨algebraMap A₀ A d, d, rfl⟩, Subtype.ext (by simp [hd])⟩

/-- *$`\pi A^\circ \subseteq A_0`*: in $`A = A_0[1/\pi]` with the {lean}`π`-adic topology, if
{lean}`π` is a nonzerodivisor satisfying $`\pi^p \mid a^p \to \pi \mid a` for some $`p > 1`, then
multiplying any power-bounded element of {lean}`A` by {lean}`π` lands in the image of {lean}`A₀`. -/
theorem algebraMap_mul_mem_range_of_isPowerBounded [IsTopologicalRing A] {p : ℕ} (hp : 1 < p)
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a)
    {x : A} (hx : IsPowerBounded x) :
    algebraMap A₀ A π * x ∈ (algebraMap A₀ A).range :=
  mul_mem_of_isPowerBounded_of_pow_dvd_pow (B := (algebraMap A₀ A).range)
    (ϖ := ⟨algebraMap A₀ A π, π, rfl⟩) (isOpen_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) hp
    (dvd_of_pow_dvd_pow_range_algebraMap hπ hroot) hx

/-- *Uniformity of $`A_0[1/\pi]`*: under the hypotheses of
{name}`algebraMap_mul_mem_range_of_isPowerBounded`, the power-bounded elements lie in
$`\pi^{-1} A_0` and are therefore bounded, so {lean}`A` is uniform. -/
theorem isUniform_of_dvd_of_pow_dvd_pow [IsTopologicalRing A] {p : ℕ} (hp : 1 < p)
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a) : IsUniform A :=
  isUniform_of_pow_dvd_pow (B := (algebraMap A₀ A).range) (ϖ := ⟨algebraMap A₀ A π, π, rfl⟩)
    (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) hp
    (dvd_of_pow_dvd_pow_range_algebraMap hπ hroot)

end HasBasis

section Subring

/-! ### A subring $`S \subseteq A` with $`A = S[1/\pi]`

For a subring $`S` of $`A` and $`\pi \in S`, the image of $`S` in $`A` is $`S` itself, so the
results above say that $`S` is open and bounded in $`A`. -/

variable [TopologicalSpace A] {S : Subring A} {ϖ : S}
  (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd ϖ A n : Set A))
include h

/-- *A subring {lean}`S` is open* in {lean}`A` for the topology with basis $`\varpi^n S`. -/
theorem isOpen_subring_of_hasBasis [SeparatelyContinuousAdd A] : IsOpen (S : Set A) := by
  rw [← Subring.range_subtype S]
  exact isOpen_range_algebraMap_of_hasBasis h

/-- *A subring {lean}`S` is bounded* in {lean}`A` for the topology with basis $`\varpi^n S`. -/
theorem isBounded_subring_of_hasBasis : IsBounded (S : Set A) := by
  rw [← Subring.range_subtype S]
  exact isBounded_range_algebraMap_of_hasBasis h

end Subring

/-- *$`A_0[1/\pi]` is complete* for the {lean}`π`-adic topology when {lean}`π` is a nonzerodivisor
and {lean}`A₀` is {lean}`π`-adically precomplete. Here {lean}`A` carries any uniform structure
compatible with its additive group whose neighbourhoods of zero have basis $`\pi^n A_0`. -/
theorem completeSpace_of_hasBasis [UniformSpace A] [IsUniformAddGroup A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A)) (hπ : π ∈ A₀⁰)
    [IsPrecomplete (Ideal.span {π}) A₀] : CompleteSpace A := by
  -- A Cauchy sequence eventually stays in a coset of the image of `A₀`, where it is the image of a
  -- `π`-adically Cauchy sequence of `A₀`; the image of its limit, translated back, is a limit of
  -- the sequence.
  have hu := h.uniformity_of_nhds_zero
  have : (𝓤 A).IsCountablyGenerated := hu.isCountablyGenerated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hcau ↦ ?_
  -- `u n - u m ∈ πⁱ A₀` for all `n, m ≥ N₀ i`; make the thresholds monotone.
  have hN₀ (i : ℕ) : ∃ N, ∀ n ≥ N, u N - u n ∈ awayNhd π A i := hu.cauchySeq_iff'.mp hcau i trivial
  choose N₀ hN₀ using hN₀
  have hsub {i n m : ℕ} (hn : N₀ i ≤ n) (hm : N₀ i ≤ m) : u n - u m ∈ awayNhd π A i := by
    simpa using sub_mem (hN₀ i m hm) (hN₀ i n hn)
  let N (i : ℕ) : ℕ := (Finset.range (i + 1)).sup N₀
  have hN {i j : ℕ} (hij : i ≤ j) : N₀ i ≤ N j :=
    Finset.le_sup (f := N₀) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
  -- Write `u (N i) - u (N 0) = f i` with `f i ∈ A₀`; these are `π`-adically Cauchy.
  have hf (i : ℕ) : ∃ a : A₀, algebraMap A₀ A a = u (N i) - u (N 0) := by
    simpa [mem_awayNhd] using hsub (hN (Nat.zero_le i)) (hN le_rfl)
  choose f hf using hf
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) inferInstance (f := f)
    fun {i j} hij ↦ by
      rw [sModEq_iff_algebraMap_sub_mem_awayNhd (A := A) hπ, map_sub, hf, hf,
        sub_sub_sub_cancel_right]
      exact hsub (hN le_rfl) (hN hij)
  refine ⟨u (N 0) + algebraMap A₀ A L,
    tendsto_sub_nhds_zero_iff.mp (h.tendsto_right_iff.mpr fun i _ ↦ ?_)⟩
  filter_upwards [eventually_ge_atTop (N₀ i)] with n hn
  have hfL : algebraMap A₀ A (f i - L) ∈ awayNhd π A i :=
    (sModEq_iff_algebraMap_sub_mem_awayNhd hπ).mp (hL i)
  have hdecomp : u n - (u (N 0) + algebraMap A₀ A L) =
      (u n - u (N i)) + algebraMap A₀ A (f i - L) := by
    rw [map_sub, hf]
    ring
  rw [hdecomp]
  exact add_mem (hsub hn (hN le_rfl)) hfL

end TauCeti.Huber
