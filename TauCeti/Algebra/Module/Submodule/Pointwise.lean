/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Group.Action
import Mathlib.Algebra.Ring.Action.Pointwise.Set
import TauCeti.GroupTheory.Index.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise scalar actions on submodules

This file also records how scalar products that fix or annihilate a scalar control its pointwise
image of the whole module, and that $`b M \le a M` when $`a` divides $`b`, as well as
$`(a) P \le (b) P` for the principal left ideals and any submodule $`P` when $`b` divides $`a`. If
$`P + I M = M`, then $`P + I^n M = M` for every $`n`; if $`P + r M = M`, then $`r` acts surjectively
on $`M / S` for every $`S \ge P`. The image-membership result needs only a distributive monoid
action. Over a ring of scalars, negating the scalar does not change the pointwise image of a
submodule, since a submodule is closed under negation, and when $`I` has finite quotient $`M / I`,
finiteness of $`a \cdot (I \sqcap D)` implies finiteness of $`a \cdot D`. A unit of a ring
stabilizes an additive subgroup, viewed as a $`\mathbb{Z}`-submodule, exactly when multiplication by
the unit and by its inverse both preserve it.

Membership in a pointwise translate under a group action is tested by the inverse action, and
translation by a nonzero element of a group with zero preserves and reflects membership. A
group acts on submodules by order automorphisms, so an element stabilizes a submodule exactly when
it and its inverse both carry the submodule into itself. Pointwise actions of commuting monoids on
submodules commute, and commute with multiplication by an ideal.
For a subalgebra $`C`, two translates $`s C` and $`t C` by ambient units agree exactly when
$`s^{-1} t` is a unit of $`C`. In a scalar tower, an $`M`-regular scalar restricts to an injective
self-map of any finite submodule $`N`, hence surjects onto $`N` and satisfies $`a \cdot N = N`.

Let $`S` be a subring of a commutative ring $`A`, $`M` an $`A`-module and $`M_0` an $`S`-submodule
of $`M`. This file collects the elementary facts about the family $`r^n \cdot M_0`, for $`r : S`, in
Mathlib's pointwise action on submodules.

The family is written out as $`r^n \cdot M_0` rather than wrapped in a definition of its own:
{name}`Submodule.mem_smul_pointwise_iff_exists` already characterises membership and
{name}`Submodule.smul_le_self_of_tower` already gives the shrinking, so a wrapper would only oblige
this file to restate both.

## Main results

* {forward}`Submodule.mem_pointwise_smul_iff_inv_smul_mem`: membership in $`g \cdot N` is equivalent
  to membership of $`g^{-1} \cdot x` in $`N`.
* {forward}`Submodule.mem_units_smul_iff_inv_mul_mem`: membership in the translate $`u N` of a
  submodule of an algebra by a unit $`u` is membership of $`u^{-1} x` in $`N`.
* {forward}`Submodule.smul_mem_pointwise_smul_iff₀`: for $`a \ne 0` in a group with zero,
  $`a \cdot x \in a \cdot S \leftrightarrow x \in S`.
* {forward}`Submodule.comap_restrictScalars_units_smul`: pulling back along a $`K`-linear map
  commutes with the homothety by $`t \in K^x`.
* {forward}`Submodule.finite_pointwise_smul_of_finite_quotient`: if $`M / I` and
  $`a \cdot (I \sqcap D)` are finite, then $`a \cdot D` is finite.
* {forward}`Submodule.smul_eq_self_of_finite`: an $`M`-regular scalar in a tower fixes any finite
  submodule $`N`, $`a \cdot N = N`.
* {forward}`Submodule.mem_stabilizer_iff_smul_le`: a group element stabilizes a submodule exactly
  when it and its inverse both carry the submodule into itself.
* {forward}`Submodule.pointwise_smul_le_pointwise_smul_iff`,
  {forward}`Submodule.pointwise_smul_lt_pointwise_smul_iff`: a group acts on submodules by order
  automorphisms.
* {forward}`Submodule.pointwise_smul_le_iff`, {forward}`Submodule.le_pointwise_smul_iff`:
  translating by a group element moves across an inclusion as translation by its inverse.
* {forward}`Submodule.pointwiseSMulCommClass`: pointwise actions of commuting monoids on submodules
  commute.
* {forward}`Submodule.ideal_smul_pointwise_smul`: multiplying by an ideal commutes with a linear
  translation.
* {forward}`Submodule.units_smul_eq_smul_of_val_eq`: a unit of an $`R`-algebra coming from $`c : R`
  translates submodules as $`c` does.
* {forward}`Submodule.zpow_smul_le_zpow_smul`: translates of a submodule by powers of such a unit
  shrink as the exponent grows.
* {forward}`Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff`: translates $`s C` and $`t C` by
  ambient units agree exactly when $`s^{-1} t` is a unit of $`C`.
* {forward}`Submodule.pow_smul_mem_pow_smul`: the ambient-scalar bridge — an element of $`M_0`
  scaled by $`s^n : A` lands in $`\langle s, \_ \rangle^n \cdot M_0`, so a consumer speaking $`A`
  needs no coercion plumbing.
* {forward}`Submodule.pow_smul_antitone`: the family is antitone in the exponent.
* {forward}`Submodule.pow_add_smul_mem`: $`M_0` absorbs further powers of a scalar drawn from $`S`.
* {forward}`Submodule.smul_top_le_smul_top_of_dvd`: $`b M \le a M` when $`a \mid b`.
* {forward}`Submodule.ideal_span_singleton_smul_le_of_dvd`: $`(a) P \le (b) P` when $`b \mid a`, for
  the principal left ideals of a semiring acting on any submodule $`P`.
* {forward}`Submodule.sup_pow_smul_top_eq_top`: $`P + I M = M` implies $`P + I^n M = M`.
* {forward}`Submodule.surjective_smul_quotient_of_sup_smul_top_eq_top`: if $`P + r M = M`, then $`r`
  acts surjectively on $`M / S` for every $`S \ge P`.
* {forward}`Submodule.neg_smul_eq_smul`: over a ring of scalars, $`(-a) \cdot N = a \cdot N`.
* {forward}`Submodule.smul_top_eq_span_singleton`: pointwise scaling of the top submodule
  $`\top` of $`R` by $`e` equals {name}`Ideal.span` $`\{e\}`.
* {forward}`Ideal.span_singleton_eq_op_smul_top`: the left ideal $`A e` is {name}`MulOpposite.op`
  $`e \cdot \top`.
* {forward}`Submodule.mem_stabilizer_units_iff`: a unit $`u` of a ring stabilizes an additive
  subgroup $`L` under the pointwise action exactly when multiplication by $`u` and by $`u^{-1}`
  carries $`L` into itself.
-/

public section

open scoped Pointwise

namespace Submodule

/-- Membership in a pointwise translate under a group action is tested by the inverse action. -/
theorem mem_pointwise_smul_iff_inv_smul_mem {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {N : Submodule R M} {g : G} {x : M} : x ∈ g • N ↔ g⁻¹ • x ∈ N := by
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]

/-- Membership in the translate $`u N` of a submodule of an algebra by a unit {lean}`u` of the
algebra: $`x \in u N \leftrightarrow u^{-1} x \in N`, with the action of $`u^{-1}` written as
multiplication. -/
theorem mem_units_smul_iff_inv_mul_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {N : Submodule R A} {u : Aˣ} {x : A} : x ∈ u • N ↔ ↑u⁻¹ * x ∈ N :=
  mem_pointwise_smul_iff_inv_smul_mem

/-- Translating by a nonzero element of a group with zero preserves and reflects membership:
$`a \cdot x \in a \cdot S \leftrightarrow x \in S`. This is the submodule form of
{name}`AddSubmonoid.smul_mem_pointwise_smul_iff₀`. -/
@[simp]
theorem smul_mem_pointwise_smul_iff₀ {R M G₀ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [GroupWithZero G₀] [DistribMulAction G₀ M] [SMulCommClass G₀ R M] {a : G₀}
    (ha : a ≠ 0) (S : Submodule R M) (x : M) : a • x ∈ a • S ↔ x ∈ S := by
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.smul_mem_smul_set_iff₀ ha, SetLike.mem_coe]

/-- Pulling back along a {lean}`K`-linear map commutes with homotheties:
$`f^{-1}(tS) = t \cdot f^{-1}(S)` for an {lean}`O`-submodule {lean}`S` and $`t \in K^x`. -/
theorem comap_restrictScalars_units_smul {O K V V' : Type*} [CommRing O] [Field K]
    [Algebra O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    [AddCommGroup V'] [Module K V'] [Module O V'] [IsScalarTower O K V'] (f : V' →ₗ[K] V)
    (t : Kˣ) (S : Submodule O V) :
    (t • S).comap (f.restrictScalars O) = t • S.comap (f.restrictScalars O) := by
  ext x
  -- `t • S` is the action of the scalar `(t : K)`; test membership with its preimage `(t : K)⁻¹`.
  simp only [Units.smul_def, mem_comap, mem_smul_pointwise_iff_exists,
    LinearMap.restrictScalars_apply]
  constructor
  · rintro ⟨s, hs, hsx⟩
    refine ⟨(t : K)⁻¹ • x, ?_, smul_inv_smul₀ t.ne_zero x⟩
    rwa [map_smul, ← hsx, inv_smul_smul₀ t.ne_zero]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, hy, (map_smul f _ y).symm⟩

/-- If {lean}`I` has finite quotient $`M / I` and $`a \cdot (I \sqcap D)` is finite, then
$`a \cdot D` is finite: $`D / (I \sqcap D)` embeds into $`M / I` and surjects onto
$`(a \cdot D) / (a \cdot (I \sqcap D))`. -/
theorem finite_pointwise_smul_of_finite_quotient {α R M : Type*} [Monoid α] [Ring R]
    [AddCommGroup M] [Module R M] [DistribMulAction α M] [SMulCommClass α R M]
    {I D : Submodule R M} (hI : Finite (M ⧸ I)) {a : α} (hID : Finite ↥(a • (I ⊓ D))) :
    Finite ↥(a • D) := by
  let S : Submodule R M := a • D
  let T : Submodule R M := a • (I ⊓ D)
  let U : Submodule R ↥S := T.comap S.subtype
  have hTS : T ≤ S := smul_mono_right a inf_le_right
  have : Finite ↥U := Finite.of_equiv ↥T (Submodule.comapSubtypeEquivOfLe hTS).symm.toEquiv
  let K : Submodule R ↥D := I.comap D.subtype
  have : Finite (↥D ⧸ K) :=
    Finite.of_injective _ (LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot' K (I.mkQ ∘ₗ D.subtype)
        (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])))
  let π₀ : ↥D →ₗ[R] ↥S ⧸ U :=
    U.mkQ ∘ₗ (DistribSMul.toLinearMap R M a).submoduleMap D
  have hK_le : K ≤ LinearMap.ker π₀ := fun y hy ↦ by
    rw [LinearMap.mem_ker]
    simp only [π₀, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul y.val a (I ⊓ D) ⟨hy, y.property⟩
  have hπ₀_surj : Function.Surjective π₀ :=
    U.mkQ_surjective.comp (LinearMap.submoduleMap_surjective _ D)
  have : Finite (↥S ⧸ U) :=
    Finite.of_surjective (Submodule.liftQ K π₀ hK_le)
      (LinearMap.range_eq_top.mp ((Submodule.range_liftQ K π₀ hK_le).trans
        (LinearMap.range_eq_top.mpr hπ₀_surj)))
  exact (LinearMap.exact_subtype_mkQ U).finite

/-- If scalar multiplication by {lean}`a` is injective on {lean}`M` and {lean}`N` is a finite
submodule of {lean}`M`, then $`a \cdot N = N`: an injective self-map of the finite type {lean}`N` is
surjective. -/
theorem smul_eq_self_of_finite {α R M : Type*} [Monoid α] [Semiring R] [AddCommMonoid M]
    [Module R M] [SMul α R] [DistribMulAction α M] [SMulCommClass α R M] [IsScalarTower α R M]
    (N : Submodule R M) [Finite N] {a : α} (ha : IsSMulRegular M a) : a • N = N := by
  have hle : N.map (DistribSMul.toLinearMap R M a) ≤ N := by
    rw [← pointwise_smul_def]
    exact N.smul_le_self_of_tower a
  rw [pointwise_smul_def]
  exact N.map_eq_self_of_finite (fun _ _ h ↦ ha h) hle

/-- A group acts on submodules by order automorphisms: translating two submodules by the same
element preserves and reflects inclusion. -/
@[simp]
theorem pointwise_smul_le_pointwise_smul_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : g • S ≤ g • T ↔ S ≤ T :=
  ⟨fun h => by simpa using smul_le_smul_left g⁻¹ h, smul_le_smul_left g⟩

/-- An element {lean}`g` of a group stabilizes a submodule {lean}`N` exactly when {lean}`g` and
$`g^{-1}` both carry {lean}`N` into itself. -/
theorem mem_stabilizer_iff_smul_le {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {N : Submodule R M} :
    g ∈ MulAction.stabilizer G N ↔ g • N ≤ N ∧ g⁻¹ • N ≤ N := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨h, h'⟩ ↦ h.antisymm ?_⟩
  · calc g⁻¹ • N = g⁻¹ • g • N := by rw [h]
      _ ≤ N := (inv_smul_smul g N).le
  · calc N = g • g⁻¹ • N := (smul_inv_smul g N).symm
      _ ≤ g • N := pointwise_smul_le_pointwise_smul_iff.mpr h'

/-- Translating two submodules by the same element of a group preserves and reflects strict
inclusion. -/
@[simp]
theorem pointwise_smul_lt_pointwise_smul_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : g • S < g • T ↔ S < T := by
  simp only [lt_iff_le_not_ge, pointwise_smul_le_pointwise_smul_iff]

/-- Translating a submodule by a group element into {lean}`T` is the same as lying in the translate
of {lean}`T` by the inverse. -/
theorem pointwise_smul_le_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : g • S ≤ T ↔ S ≤ g⁻¹ • T := by
  rw [← pointwise_smul_le_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- A submodule lies in the translate of {lean}`T` by a group element exactly when its translate by
the inverse lies in {lean}`T`. -/
theorem le_pointwise_smul_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : S ≤ g • T ↔ g⁻¹ • S ≤ T := by
  rw [← pointwise_smul_le_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- The strict form of {name}`Submodule.pointwise_smul_le_iff`. -/
theorem pointwise_smul_lt_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : g • S < T ↔ S < g⁻¹ • T := by
  rw [← pointwise_smul_lt_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- The strict form of {name}`Submodule.le_pointwise_smul_iff`. -/
theorem lt_pointwise_smul_iff {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {g : G} {S T : Submodule R M} : S < g • T ↔ g⁻¹ • S < T := by
  rw [← pointwise_smul_lt_pointwise_smul_iff (g := g⁻¹), inv_smul_smul]

/-- The pointwise actions on submodules of two monoids acting by commuting linear maps
commute. -/
instance pointwiseSMulCommClass {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid α] [Monoid β] [DistribMulAction α M] [DistribMulAction β M] [SMulCommClass α R M]
    [SMulCommClass β R M] [SMulCommClass α β M] : SMulCommClass α β (Submodule R M) :=
  ⟨fun a b S => by
    simp only [pointwise_smul_def, ← map_comp]
    congr 1
    ext x
    exact smul_comm a b x⟩

/-- Multiplying by an ideal commutes with translating by an element acting linearly. -/
theorem ideal_smul_pointwise_smul {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Monoid G] [DistribMulAction G M] [SMulCommClass G R M] (I : Ideal R) (g : G)
    (N : Submodule R M) : I • (g • N) = g • (I • N) := by
  simp only [pointwise_smul_def, map_smul'']

/-- Translating a submodule by a unit of an {lean}`R`-algebra {lean}`A` which comes from $`c : R` is
multiplying it by {lean}`c`. -/
theorem units_smul_eq_smul_of_val_eq {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) (N : Submodule R M) : a • N = c • N := by
  ext x
  simp only [mem_smul_pointwise_iff_exists, Units.smul_def, h, algebraMap_smul]

/-- If {lean}`a` is the image in $`A^x` of $`c : R`, the translates $`a^n N` of a submodule
{lean}`N` shrink as the exponent {lean}`n` grows: $`a^n \cdot N \le a^m \cdot N` for $`m \le n`. -/
theorem zpow_smul_le_zpow_smul {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {a : Aˣ} {c : R}
    (h : (a : A) = algebraMap R A c) {m n : ℤ} (hmn : m ≤ n) (N : Submodule R M) :
    a ^ n • N ≤ a ^ m • N := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn)
  rw [show n = m + k by omega, zpow_add, mul_smul, zpow_natCast]
  refine pointwise_smul_le_pointwise_smul_iff.2 ?_
  rw [units_smul_eq_smul_of_val_eq (c := c ^ k) (by rw [Units.val_pow_eq_pow_val, h, map_pow])]
  exact N.smul_le_self_of_tower _

variable {A : Type*} [CommRing A] {M : Type*} [AddCommMonoid M] [Module A M]

/-- *The ambient-scalar bridge.* Membership in $`r^n \cdot M_0` is stated in Mathlib's terms with
the subring scalar $`r : S`, while a caller typically holds the ambient $`s : A`. This is the
crossing, so the coercion plumbing is done once here.

Only this direction holds: the converse would need multiplication by $`s^n` to be injective.

Not {attr}`@[simp]`: the left-hand side is already reducible by
{name}`Submodule.mem_smul_pointwise_iff_exists`, so simp would rather rewrite it than close it, and
the simpNF linter says so. This is a bridge to apply, not a normalisation. -/
theorem pow_smul_mem_pow_smul {S : Subring A} (M₀ : Submodule S M) {s : A} (hs0 : s ∈ S) {y : M}
    (hy : y ∈ M₀) (n : ℕ) : s ^ n • y ∈ (⟨s, hs0⟩ : S) ^ n • M₀ :=
  Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mpr
    ⟨y, hy, by rw [Subring.smul_def]; push_cast; rfl⟩

/-- *The family $`r^n \cdot M_0` is antitone in $`n`.* Raising the exponent multiplies by a further
{lean}`r`, and {name}`Submodule.smul_le_self_of_tower` says that shrinks the submodule. -/
theorem pow_smul_antitone {S : Subring A} (M₀ : Submodule S M) {r : S} :
    Antitone fun n : ℕ ↦ r ^ n • M₀ := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc r ^ (i + d) • M₀ = r ^ i • (r ^ d • M₀) := by rw [pow_add, mul_smul]
    _ ≤ r ^ i • M₀ := smul_mono_right _ (M₀.smul_le_self_of_tower _)

/-- *A submodule over a subring absorbs further powers of a scalar from that subring*: raising
the exponent cannot leave {lean}`M₀`, because the extra factor is itself a scalar from {lean}`S`. -/
theorem pow_add_smul_mem {S : Subring A} (M₀ : Submodule S M) {s : A} (hs0 : s ∈ S)
    (j k : ℕ) (z : M) (hz : s ^ k • z ∈ M₀) : s ^ (j + k) • z ∈ M₀ := by
  have he : s ^ (j + k) • z = (⟨s, hs0⟩ : S) ^ j • (s ^ k • z) := by
    rw [Subring.smul_def, ← smul_assoc, smul_eq_mul]
    congr 1
    push_cast
    rw [pow_add]
  rw [he]; exact M₀.smul_mem _ hz

/-- *Scaling into $`s^n \cdot M_0`.* If {lean}`c` factors as $`s^{n + k} \cdot b` with $`b : S`, and
$`s^k \cdot m` already lies in {lean}`M₀`, then $`c \cdot m` lies in $`s^n \cdot M_0`.

This is the step that both a submodules-basis {name}`smul` condition and a module-filter-basis
{name (scope := "Mathlib.Topology.Algebra.FilterBasis")}`ModuleFilterBasis.smul_right'` axiom reduce
to, which is why it is stated once here rather than inline at each. -/
theorem smul_mem_pow_smul {S : Subring A} (M₀ : Submodule S M) {s : A} (hs0 : s ∈ S) {b : A}
    (hb : b ∈ S) {c : A} {m : M} {n k : ℕ} (hcb : s ^ (n + k) • b = c)
    (hk : s ^ k • m ∈ M₀) : c • m ∈ (⟨s, hs0⟩ : S) ^ n • M₀ := by
  have hmem : (⟨b, hb⟩ : S) • (s ^ k • m) ∈ M₀ := M₀.smul_mem _ hk
  have he : c • m = ((⟨s, hs0⟩ : S) ^ n) • ((⟨b, hb⟩ : S) • (s ^ k • m)) := by
    have hscal : ((⟨s, hs0⟩ : S) ^ n • (⟨b, hb⟩ : S)) • (s ^ k) = c := by
      simp only [Subring.smul_def, smul_eq_mul]
      push_cast
      rw [← hcb, smul_eq_mul, pow_add]
      exact mul_right_comm _ _ _
    rw [← smul_assoc, ← smul_assoc, hscal]
  rw [he]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hmem

/-- If {lean}`a` divides {lean}`b`, then $`b M \le a M`. -/
theorem smul_top_le_smul_top_of_dvd {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {a b : R} (h : a ∣ b) : b • (⊤ : Submodule R M) ≤ a • ⊤ := by
  obtain ⟨c, rfl⟩ := h
  intro _ hm
  obtain ⟨m, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hm
  rw [mul_smul]
  exact smul_mem_pointwise_smul _ _ ⊤ mem_top

/-- If {lean}`b` divides {lean}`a`, then $`(a) P \le (b) P` for the actions of the principal left
ideals on any submodule {lean}`P`, over any semiring. -/
theorem ideal_span_singleton_smul_le_of_dvd {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {a b : R} (h : b ∣ a) (P : Submodule R M) :
    Ideal.span {a} • P ≤ Ideal.span {b} • P := by
  obtain ⟨c, rfl⟩ := h
  refine smul_le.2 fun r hr n hn ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [mul_smul, mul_smul]
  exact smul_mem _ s (smul_mem_smul (Ideal.mem_span_singleton_self b) (P.smul_mem c hn))

/-- If {lean}`P` and $`I M` together span {lean}`M`, then so do {lean}`P` and $`I^n M`, for every
{lean}`n`. -/
theorem sup_pow_smul_top_eq_top {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {P : Submodule R M} (h : P ⊔ I • ⊤ = ⊤)
    (n : ℕ) : P ⊔ I ^ n • ⊤ = ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine eq_top_iff.mpr ?_
    calc (⊤ : Submodule R M) = P ⊔ I ^ n • (P ⊔ I • ⊤) := by rw [h, ih]
      _ ≤ P ⊔ I ^ (n + 1) • ⊤ := by
        rw [smul_sup, ← sup_assoc, pow_succ, Submodule.mul_smul]
        exact sup_le_sup_right (sup_le le_rfl smul_le_right) _

/-- If {lean}`P` and $`r M` together span {lean}`M`, then multiplication by {lean}`r` is surjective
on $`M / S` for every $`S \ge P`. -/
theorem surjective_smul_quotient_of_sup_smul_top_eq_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {r : R} {P S : Submodule R M} (h : P ⊔ r • ⊤ = ⊤)
    (hPS : P ≤ S) : Function.Surjective fun x : M ⧸ S ↦ r • x := by
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  have hx : x ∈ P ⊔ r • ⊤ := by rw [h]; exact mem_top
  obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup.mp hx
  obtain ⟨y, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hz
  refine ⟨Quotient.mk y, ?_⟩
  beta_reduce
  rw [← Quotient.mk_smul, eq_comm, Quotient.eq, add_sub_cancel_right]
  exact hPS ha

section Ring

variable {α R M : Type*} [Ring α] [Ring R] [AddCommGroup M] [Module α M] [Module R M]
  [SMulCommClass α R M]

/-- *Negating the scalar does not change the image.* Over a ring of scalars,
$`(-a) \cdot N = -(a \cdot N)`, and a submodule is its own negation. -/
@[simp]
theorem neg_smul_eq_smul (a : α) (N : Submodule R M) : (-a) • N = a • N :=
  SetLike.coe_injective <| by
    rw [coe_pointwise_smul, Set.neg_smul_set, ← coe_pointwise_smul, ← coe_set_neg, neg_eq_self]

/-- A unit {lean}`u` of a ring stabilizes an additive subgroup {lean}`L` exactly when multiplication
by {lean}`u` and by $`u^{-1}` both carry {lean}`L` into itself. -/
theorem mem_stabilizer_units_iff {R : Type*} [Ring R] {L : Submodule ℤ R} {u : Rˣ} :
    u ∈ MulAction.stabilizer Rˣ L ↔
      (∀ l ∈ L, (u : R) * l ∈ L) ∧ ∀ l ∈ L, ((u⁻¹ : Rˣ) : R) * l ∈ L := by
  have hle {v : Rˣ} : v • L ≤ L ↔ ∀ l ∈ L, (v : R) * l ∈ L := by
    simp [IsMemLE.le_iff_mem_imp_mem, mem_smul_pointwise_iff_exists, Units.smul_def]
  exact mem_stabilizer_iff_smul_le.trans (and_congr hle hle)

end Ring

/-- Pointwise scaling of {lean}`⊤ : Submodule R R` by a single element $`e : R` equals the principal
ideal {lean}`Ideal.span {e}`. -/
theorem smul_top_eq_span_singleton {R : Type*} [CommSemiring R] (e : R) :
    e • (⊤ : Submodule R R) = Ideal.span {e} :=
  (singleton_set_smul (⊤ : Submodule R R) e).symm.trans (set_smul_top_eq_span {e})

end Submodule

section Subalgebra

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- Two translates $`s C` and $`t C` of a subalgebra agree exactly when $`s^{-1} t` is a unit of
{lean}`C`. -/
theorem Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff {C : Subalgebra R S} {s t : Sˣ} :
    s • Subalgebra.toSubmodule C = t • Subalgebra.toSubmodule C ↔
      s⁻¹ * t ∈ C.toSubmonoid.units := by
  -- If `s C ≤ t C`, then `s ∈ t C`, that is `t⁻¹ s ∈ C`.
  have key {s t : Sˣ} (h : s • Subalgebra.toSubmodule C ≤ t • Subalgebra.toSubmodule C) :
      (↑(t⁻¹ * s) : S) ∈ C := by
    have hs : (s : S) ∈ s • Subalgebra.toSubmodule C := by
      exact (Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := s)).2
        (by simp [Units.smul_def])
    have hmem := h hs
    exact (Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := t)).1 hmem
  refine ⟨fun h ↦ ⟨key h.ge, by simpa using key h.le⟩, fun h ↦ ?_⟩
  -- If `u = s⁻¹ t` is a unit of `C`, then `t C = s u C = s C`.
  obtain ⟨h₁, h₂⟩ := (Submonoid.mem_units_iff _ _).1 h
  rw [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring] at h₁ h₂
  ext z
  suffices h : (↑s⁻¹ : S) * z ∈ C ↔ (↑t⁻¹ : S) * z ∈ C from
    (Submodule.mem_pointwise_smul_iff_inv_smul_mem (N := C.toSubmodule) (g := s) (x := z)).trans
      (h.trans (Submodule.mem_pointwise_smul_iff_inv_smul_mem
        (N := C.toSubmodule) (g := t) (x := z)).symm)
  constructor
  · intro hz
    have := mul_mem h₂ hz
    rwa [← mul_assoc, ← Units.val_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
  · intro hz
    have := mul_mem h₁ hz
    rwa [← mul_assoc, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one] at this

end Subalgebra

namespace Ideal

variable {A : Type*} [Semiring A] {e : A}

/-- *The principal left ideal {lean}`(Ideal.span {e} : Ideal A)` $`= A e` is the pointwise image
{name}`MulOpposite.op` $`e \cdot \top`* of {lean}`A` under right multiplication by {lean}`e`, acting
through the opposite ring. For an idempotent {lean}`e` this is the bridge to the Peirce
decomposition
{name (scope := "TauCeti.RingTheory.Idempotents.Module")}`TauCeti.isInternal_smul_top`.
-/
theorem span_singleton_eq_op_smul_top :
    (Ideal.span {e} : Ideal A) = MulOpposite.op e • (⊤ : Submodule A A) := by
  ext x
  simp [Ideal.mem_span_singleton', Submodule.mem_smul_pointwise_iff_exists]

end Ideal

namespace TauCeti

section Monoid

variable {S M R : Type*} [Semiring S] [Monoid R]
  [AddCommMonoid M] [Module S M] [DistribMulAction R M] [SMulCommClass R S M]

/-- *An element {lean}`r` fixed on the left by {lean}`f` carries the whole module into
$`f \cdot M`*: if $`f \cdot r = r` then every multiple of {lean}`r` lies in $`f \cdot M`. No
idempotency is needed. -/
theorem smul_mem_smul_top_of_mul_eq_self {f r : R} (hr : f * r = r) (x : M) :
    r • x ∈ f • (⊤ : Submodule S M) := by
  rw [← hr, mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

end Monoid

section Semiring

variable {S M R : Type*} [Semiring S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M]

/-- *An element that kills {lean}`e` on the right annihilates $`e \cdot M`*: if $`r \cdot e = 0`
then {lean}`r` sends every element of $`e \cdot M` to zero. No idempotency is needed. -/
theorem smul_eq_zero_of_mul_eq_zero_of_mem_smul_top {r e : R} (hr : r * e = 0) {x : M}
    (hx : x ∈ e • (⊤ : Submodule S M)) : r • x = 0 := by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  rw [smul_smul, hr, zero_smul]

end Semiring

end TauCeti
