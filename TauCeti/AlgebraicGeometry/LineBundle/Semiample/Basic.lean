/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Semiample line-bundle classes

A line-bundle class $`a` on a scheme $`X` is _semiample_ if some positive power $`a^n` is globally
generated
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample)}`LineBundleClass.IsSemiample`).
Over a field $`k`, for a line bundle $`L` on a scheme proper over $`k`, this agrees with
Lazarsfeld's definition of semiampleness (Definition 2.1.26). A finite set of global sections
generating such a tensor power defines a morphism to projective space. This morphism is the starting
point for the contraction associated to $`L`.

The exponent may be replaced by any positive multiple of it
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.exists_pos_isGloballyGenerated_pow_mul)}`LineBundleClass.IsSemiample.exists_pos_isGloballyGenerated_pow_mul`),
and a class is semiample exactly when one of its positive powers is
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pow_iff)}`LineBundleClass.isSemiample_pow_iff`).
Semiample classes form a submonoid of the Picard group containing every torsion class and every
globally generated class, and they are preserved by pullback along every morphism of schemes. Every
ample class is semiample
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isSemiample)}`LineBundleClass.IsAmple.isSemiample`),
by Serre's global generation theorem.

On a quasi-compact quasi-separated scheme $`X` over a ring $`R`, global generation descends along
the base change $`X \times_R S \to X` for a faithfully flat $`R \to S`
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.isGloballyGenerated_pullback_iff_of_isPullback)}`LineBundleClass.isGloballyGenerated_pullback_iff_of_isPullback`),
so a class is semiample exactly when its pullback to $`X \times_R S` is
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_isPullback)}`LineBundleClass.isSemiample_pullback_iff_of_isPullback`).
For a quasi-compact quasi-separated scheme over a field $`k` and an extension $`K / k`, a line
bundle $`L` is thus semiample exactly when $`L_K` is.

*Semiample classes are nef.* A globally generated line bundle $`L` has nonnegative degree on every
integral curve $`C` proper over $`k` mapping to $`X` by a closed immersion: the restriction of $`L`
to $`C` is again globally generated, so it has a global section that does not vanish at the generic
point of $`C`, and a line bundle with a nonzero section on a proper integral curve has nonnegative
degree. Hence globally generated classes are nef
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsGloballyGenerated.isNef)}`LineBundleClass.IsGloballyGenerated.isNef`),
and so are semiample classes, whose positive power is nef
({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.isNef)}`LineBundleClass.IsSemiample.isNef`).
No properness of $`X` is needed, as nefness only tests proper curves.

On the projective line $`\mathbb{P}^1_k`, the class of $`\mathcal{O}(n)` is semiample exactly when
$`n \ge 0`
({forward (full := TauCeti.AlgebraicGeometry.projectiveLine.isSemiample_picardDegreeEquiv_symm_iff)}`projectiveLine.isSemiample_picardDegreeEquiv_symm_iff`).
In particular $`\mathcal{O}(-1)` is not semiample, although its zeroth power $`\mathcal{O}` is
globally generated: the exponent in the definition must be positive.

## Main declarations

* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple)}`LineBundleClass.IsSemiample a`:
  some positive power of $`a` is globally generated.
* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple)}`LineBundleClass.semiampleClasses X`:
  the submonoid of semiample classes.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.pullback)}`LineBundleClass.IsSemiample.pullback`:
  semiampleness is preserved by pullback.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_isPullback)}`LineBundleClass.isSemiample_pullback_iff_of_isPullback`:
  semiampleness is tested after a faithfully flat base change, for instance an extension of the
  ground field.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isSemiample)}`LineBundleClass.IsAmple.isSemiample`:
  ample classes are semiample, and more generally
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eventually_isGloballyGenerated_mul_pow)}`LineBundleClass.IsAmple.eventually_isGloballyGenerated_mul_pow`:
  twists $`b \cdot a^n` of any class by high powers of an ample class $`a` are globally generated,
  hence nef
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eventually_isNef_mul_pow)}`LineBundleClass.IsAmple.eventually_isNef_mul_pow`).
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsGloballyGenerated.isNef)}`LineBundleClass.IsGloballyGenerated.isNef`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.isNef)}`LineBundleClass.IsSemiample.isNef`:
  globally generated and semiample classes are nef, so
  $`\operatorname{semiampleClasses}(X) \le \operatorname{nefClasses}(k, x)`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.isSemiample_picardDegreeEquiv_symm_iff)}`projectiveLine.isSemiample_picardDegreeEquiv_symm_iff`:
  $`\mathcal{O}(n)` on $`\mathbb{P}^1_k` is semiample exactly when $`n \ge 0`.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter II, Section 5 for global generation and Section 7
  for morphisms to projective space.
* R. Lazarsfeld, _Positivity in Algebraic Geometry I_, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 2.1.26 and Example 1.4.5.
* The nefness of globally generated line bundles and of high ample twists is adapted from the
  source's lemma that globally generated invertible sheaves are nef and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eventually_isNef_mul_pow)}`LineBundleClass.IsAmple.eventually_isNef_mul_pow`
  in [QPainleve's nefness of globally generated line
  bundles](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace LineBundleClass

variable {X Y : Scheme.{u}}

/-! ### Semiample classes -/

/-- A line-bundle class {lean}`a` on {lean}`X` is *semiample* if some positive power $`a^n`,
$`n > 0`, is globally generated, that is, represented by a line bundle generated by its global
sections. -/
def IsSemiample (a : LineBundleClass X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (a ^ n).IsGloballyGenerated

/-- Semiampleness unfolded: some positive power is globally generated. -/
theorem isSemiample_iff {a : LineBundleClass X} :
    a.IsSemiample ↔ ∃ n : ℕ, 0 < n ∧ (a ^ n).IsGloballyGenerated :=
  Iff.rfl

/-- A globally generated class is semiample, with exponent one. -/
theorem IsGloballyGenerated.isSemiample {a : LineBundleClass X} (h : a.IsGloballyGenerated) :
    a.IsSemiample :=
  ⟨1, Nat.one_pos, by rwa [pow_one]⟩

/-- The trivial class is semiample. -/
@[simp]
theorem isSemiample_one : (1 : LineBundleClass X).IsSemiample :=
  isGloballyGenerated_one.isSemiample

/-- A torsion class is semiample: if $`a^n = 1` with $`n > 0`, then $`a^n` is globally generated. -/
theorem isSemiample_of_pow_eq_one {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) :
    a.IsSemiample :=
  ⟨n, hn, h ▸ isGloballyGenerated_one⟩

/-- The exponent witnessing semiampleness can be replaced by any multiple of it: if {lean}`a` is
semiample, then there is $`m > 0` with $`a^{m \cdot n}` globally generated for every $`n`. -/
theorem IsSemiample.exists_pos_isGloballyGenerated_pow_mul {a : LineBundleClass X}
    (h : a.IsSemiample) : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (a ^ (m * n)).IsGloballyGenerated := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨m, hm, fun n ↦ by simpa only [pow_mul] using hgen.pow n⟩

/-- Every natural power of a semiample class is semiample. -/
theorem IsSemiample.pow {a : LineBundleClass X} (h : a.IsSemiample) (n : ℕ) :
    (a ^ n).IsSemiample := by
  obtain ⟨m, hm, hgen⟩ := h.exists_pos_isGloballyGenerated_pow_mul
  exact ⟨m, hm, by simpa only [← pow_mul, mul_comm n m] using hgen n⟩

/-- If a positive power of {lean}`a` is semiample, then so is {lean}`a`. -/
theorem IsSemiample.of_pow {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsSemiample) :
    a.IsSemiample := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

/-- A positive power $`a^n` is semiample exactly when {lean}`a` is. -/
@[simp]
theorem isSemiample_pow_iff {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) :
    (a ^ n).IsSemiample ↔ a.IsSemiample :=
  ⟨IsSemiample.of_pow hn, fun h ↦ h.pow n⟩

/-- The product of two semiample classes is semiample. -/
theorem IsSemiample.mul {a b : LineBundleClass X} (ha : a.IsSemiample) (hb : b.IsSemiample) :
    (a * b).IsSemiample := by
  obtain ⟨m, hm, hma⟩ := ha.exists_pos_isGloballyGenerated_pow_mul
  obtain ⟨n, hn, hnb⟩ := hb.exists_pos_isGloballyGenerated_pow_mul
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow]
  exact (hma n).mul (by simpa only [mul_comm n m] using hnb m)

/-- The pullback of a semiample class along any morphism of schemes is semiample. -/
theorem IsSemiample.pullback {a : LineBundleClass Y} (h : a.IsSemiample) (f : X ⟶ Y) :
    (LineBundleClass.pullback f a).IsSemiample := by
  obtain ⟨n, hn, hgen⟩ := h
  exact ⟨n, hn, by simpa only [pullback_pow] using hgen.pullback f⟩

/-- Along an isomorphism of schemes, the pullback of a class is semiample exactly when the class
is. -/
@[simp]
theorem isSemiample_pullback_iff_of_isIso (f : X ⟶ Y) [IsIso f] {a : LineBundleClass Y} :
    (LineBundleClass.pullback f a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback f⟩
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using h.pullback (inv f)

variable (X) in
/-- The *semiample classes* of {lean}`X`, a submonoid of the Picard group. -/
def semiampleClasses : Submonoid (LineBundleClass X) where
  carrier := {a | a.IsSemiample}
  one_mem' := isSemiample_one
  mul_mem' ha hb := IsSemiample.mul ha hb

/-- Membership in the submonoid of semiample classes is semiampleness. -/
@[simp]
theorem mem_semiampleClasses {a : LineBundleClass X} :
    a ∈ semiampleClasses X ↔ a.IsSemiample :=
  Iff.rfl

variable (X) in
/-- Globally generated classes are semiample. -/
theorem globallyGeneratedClasses_le_semiampleClasses :
    globallyGeneratedClasses X ≤ semiampleClasses X :=
  fun _ ha ↦ (mem_globallyGeneratedClasses.mp ha).isSemiample

/-- *Serre's global generation theorem on classes.* If {lean}`a` is ample, then for every class
{lean}`b` the twist $`b \cdot a^n` is globally generated for all sufficiently large $`n`. -/
theorem IsAmple.eventually_isGloballyGenerated_mul_pow {a : LineBundleClass X} (h : a.IsAmple)
    (b : LineBundleClass X) : ∀ᶠ n : ℕ in Filter.atTop, (b * a ^ n).IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨K, rfl⟩ := mk_surjective b
  obtain ⟨n₀, hn₀⟩ := L.exists_isGloballyGenerated_tensorProduct_tensorPow h K
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  rw [← mk_tensorPow, ← mk_tensorProduct, isGloballyGenerated_mk_iff]
  exact hn₀ n hn

/-- *Ample classes are semiample.* By Serre's global generation theorem, high powers of an ample
line bundle are globally generated. -/
theorem IsAmple.isSemiample {a : LineBundleClass X} (h : a.IsAmple) : a.IsSemiample := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨n₀, hn₀⟩ := L.exists_isGloballyGenerated_tensorPow h
  refine ⟨n₀ + 1, n₀.succ_pos, ?_⟩
  rw [← mk_tensorPow, isGloballyGenerated_mk_iff]
  exact hn₀ (n₀ + 1) n₀.le_succ

/-! ### Flat base change -/

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [CompactSpace X] [QuasiSeparatedSpace X]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

include H in
/-- *Semiampleness descends along flat surjective base change.* Let {lean}`X` be a quasi-compact
quasi-separated scheme over {lean}`R`, let $`R \to S` be flat and let $`g : Y = X \times_R S \to X`
be the base change, assumed surjective. If the pullback of a class {lean}`a` on {lean}`X` is
semiample, then so is {lean}`a`. -/
theorem IsSemiample.of_pullback [Module.Flat R S] [Surjective g] {a : LineBundleClass X}
    (h : (LineBundleClass.pullback g a).IsSemiample) : a.IsSemiample := by
  -- A globally generated positive power of the pullback is the pullback of the same power of `a`.
  obtain ⟨n, hn, hgen⟩ := h
  rw [← pullback_pow] at hgen
  exact ⟨n, hn, hgen.of_pullback H⟩

include H in
/-- *Semiampleness is tested after faithfully flat base change.* Let {lean}`X` be a quasi-compact
quasi-separated scheme over {lean}`R`, let $`R \to S` be faithfully flat and let
$`g : Y = X \times_R S \to X` be the base change. A class {lean}`a` on {lean}`X` is semiample
exactly when its pullback to {lean}`Y` is. In particular, for a quasi-compact quasi-separated scheme
{lean}`X` over a field $`k` and any field extension $`K / k`, a line bundle $`L` on {lean}`X` is
semiample exactly when its base change $`L_K` to $`X_K` is. -/
theorem isSemiample_pullback_iff_of_isPullback [Module.FaithfullyFlat R S]
    {a : LineBundleClass X} :
    (LineBundleClass.pullback g a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun ⟨n, hn, hgen⟩ ↦ ⟨n, hn, ?_⟩, fun h ↦ h.pullback g⟩
  rwa [← pullback_pow, isGloballyGenerated_pullback_iff_of_isPullback H] at hgen

end BaseChange

/-! ### Nefness -/

section Nef

variable (k : Type u) [Field k] (x : X ⟶ Spec (.of k))

/-- *Globally generated classes are nef.* Over {lean}`x`, a globally generated class has nonnegative
intersection number with every integral closed curve in {lean}`X` proper over {lean}`k`. -/
theorem IsGloballyGenerated.isNef {a : LineBundleClass X} (h : a.IsGloballyGenerated) :
    a.IsNef k x := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  have hL := isGloballyGenerated_mk_iff.mp h
  refine (isNef_iff k x _).mpr fun C _ _ _ i _ _ hdim ↦ ?_
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    hdim.le
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp (hL.pullback i) (genericPoint C)
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simp [Scheme.Modules.nonvanishingLocus_zero] at hs
  rw [intersectionNumber_def, pullback_mk, eulerDegree_mk]
  exact InvertibleSheaf.eulerDegree_nonneg_of_ne_zero k _ s hs₀

/-- *Semiample classes are nef*: a positive power is globally generated, hence nef. -/
theorem IsSemiample.isNef {a : LineBundleClass X} (h : a.IsSemiample) : a.IsNef k x := by
  obtain ⟨n, hn, hgen⟩ := h
  exact (isNef_pow_iff hn.ne').mp (hgen.isNef k x)

/-- Ample classes are nef. -/
theorem IsAmple.isNef {a : LineBundleClass X} (h : a.IsAmple) : a.IsNef k x :=
  h.isSemiample.isNef k x

/-- Twisting any class by a sufficiently high power of an ample class makes it nef. -/
theorem IsAmple.eventually_isNef_mul_pow {a : LineBundleClass X} (h : a.IsAmple)
    (b : LineBundleClass X) : ∀ᶠ n : ℕ in Filter.atTop, (b * a ^ n).IsNef k x :=
  (h.eventually_isGloballyGenerated_mul_pow b).mono fun _ hn ↦ hn.isNef k x

/-- The semiample classes are contained in the nef classes. -/
theorem semiampleClasses_le_nefClasses : semiampleClasses X ≤ nefClasses k x :=
  fun _ ha ↦ mem_nefClasses.mpr (IsSemiample.isNef k x ha)

end Nef

end LineBundleClass

namespace projectiveLine

variable (k : Type u) [Field k]

/-- *Semiampleness on the projective line.* The class of the twisting sheaf $`\mathcal{O}(n)` on
$`\mathbb{P}^1_k`, which is {lean}`(picardDegreeEquiv k).symm n`, is semiample exactly when
$`n \ge 0`. For $`n \ge 0` it is globally generated; for $`n < 0` it is not even nef. -/
theorem isSemiample_picardDegreeEquiv_symm_iff (n : ℤ) :
    ((picardDegreeEquiv k).symm n).toMul.IsSemiample ↔ 0 ≤ n := by
  refine ⟨fun h ↦ (isNef_picardDegreeEquiv_symm_iff k n).mp
    (h.isNef k (projectiveLine k ↘ Spec (.of k))), fun hn ↦ ?_⟩
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective ((picardDegreeEquiv k).symm n).toMul
  have hdeg : L.eulerDegree k = n := by
    rw [← LineBundleClass.eulerDegree_mk, hL, ← picardDegreeEquiv_apply,
      AddEquiv.apply_symm_apply]
  rw [← hL]
  exact (LineBundleClass.isGloballyGenerated_mk_iff.mpr
    (isGloballyGenerated_of_nonneg_eulerDegree k L (hdeg ▸ hn))).isSemiample

end projectiveLine

end TauCeti.AlgebraicGeometry
