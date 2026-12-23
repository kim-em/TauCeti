/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Nef line-bundle classes

Let $`X` be a scheme over a field $`k`. A line-bundle class $`a` on $`X` is _nef_ when its
intersection number $`(a \cdot C) = \deg_k (a|_C)` is nonnegative for every integral closed curve
$`C \subseteq X` proper over $`k`, singular curves included. The intersection number is the
Euler-characteristic degree, which is meaningful only on proper curves: on a nonproper curve, such
as a fibre $`\mathbb{A}^1` of $`\mathbb{P}^1 \times \mathbb{A}^1 \longrightarrow \mathbb{P}^1`, the
cohomology is infinite-dimensional. When $`X` itself is proper over $`k`, every integral closed
curve is proper. This is the positivity notion dual to the cone of curves: the nef classes are those
pairing nonnegatively with every complete curve, and ampleness criteria such as Kleiman's are stated
in terms of it.

On every test curve the intersection number is additive. Hence the nef classes form a submonoid of
$`\operatorname{Pic} X`, the nef cone at the level of the Picard group, closed under positive
powers, and nefness of a positive power $`a^n` is nefness of $`a`. Numerically trivial classes are
nef, and twisting by a numerically trivial class does not change nefness. When $`X` is proper over
$`k`, a class is numerically trivial exactly when it and its inverse are both nef, so that nefness
depends only on the numerical class.

On a proper integral curve, the only integral closed curve is the curve itself, so a class is nef
exactly when its degree is nonnegative. On the projective line this gives that $`\mathcal{O}(n)` is
nef exactly when $`n \ge 0`; in particular nefness is weaker than numerical triviality. For a finite
field extension $`K / k`, a class on a $`K`-scheme is nef over $`K` exactly when it is nef over
$`k`.

For a morphism $`f : X \longrightarrow S`, a class $`a` on $`X` is _relatively nef_ ($`f`-nef) when
for every point $`s` of $`S` its pullback to the scheme-theoretic fibre
$`X_s = X \times_S \operatorname{Spec} \kappa(s)` is nef over the residue field $`\kappa(s)`. This
is the all-points form of relative nefness, in which the relative ampleness criteria are stated; it
needs no hypothesis on $`S` or $`f`. The relatively nef classes again form a submonoid of
$`\operatorname{Pic} X`, containing every class pulled back from $`S` and every relatively
numerically trivial class, and twisting by a relatively numerically trivial class does not change
relative nefness. Relative to a structure morphism $`X \longrightarrow \operatorname{Spec} k` it is
nefness over $`k`.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsNef)}`LineBundleClass.IsNef` applied
  to $`k`, $`x` and $`a`: the class $`a` on a scheme $`X` with structure morphism
  $`x : X \longrightarrow \operatorname{Spec} k` has nonnegative degree on every integral closed
  curve of $`X` proper over $`k`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial.isNef)}`LineBundleClass.NumericallyTrivial.isNef`:
  numerically trivial classes are nef;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsNef.mul)}`LineBundleClass.IsNef.mul`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsNef.pow)}`LineBundleClass.IsNef.pow`:
  nef classes are closed under products and powers, and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isNef_pow_iff)}`LineBundleClass.isNef_pow_iff`
  says that $`a^n` is nef for $`n \ne 0` exactly when $`a` is;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.nefClasses)}`LineBundleClass.nefClasses`
  applied to $`k` and $`x`: the submonoid of nef classes, which for $`X` proper over $`k` contains
  $`\operatorname{Pic}^{\tau}(X/k)`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivialClasses_le_nefClasses)}`LineBundleClass.numericallyTrivialClasses_le_nefClasses`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericallyTrivial_iff_isNef_and_isNef_inv)}`LineBundleClass.numericallyTrivial_iff_isNef_and_isNef_inv`:
  on a proper $`k`-scheme, a class is numerically trivial exactly when it and its inverse are nef;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isNef_mul_iff_of_numericallyTrivial)}`LineBundleClass.isNef_mul_iff_of_numericallyTrivial`:
  twisting by a numerically trivial class preserves and reflects nefness;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.IsNef.pullback_of_isClosedImmersion)}`LineBundleClass.IsNef.pullback_of_isClosedImmersion`:
  nefness restricts to closed subschemes;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isNef_iff_eulerDegree_nonneg)}`LineBundleClass.isNef_iff_eulerDegree_nonneg`:
  on a proper integral curve, a class is nef exactly when its degree is nonnegative;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isNef_iff_of_finiteDimensional)}`LineBundleClass.isNef_iff_of_finiteDimensional`:
  for a finite field extension $`K / k`, nefness over $`k` and over $`K` agree;
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.isNef_picardDegreeEquiv_symm_iff)}`projectiveLine.isNef_picardDegreeEquiv_symm_iff`:
  on $`\mathbb{P}^1_k`, the class of $`\mathcal{O}(n)` is nef exactly when $`n \ge 0`;
* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.IsRelNef)}`LineBundleClass.IsRelNef f a`:
  relative nefness, tested on the scheme-theoretic fibres of $`f`;
* {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass.IsRelNef)}`LineBundleClass.relNefClasses f`:
  the submonoid of relatively nef classes, which contains every pullback from the base
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isRelNef_pullback)}`LineBundleClass.isRelNef_pullback`)
  and, for proper $`f`, $`\operatorname{Pic}^{\tau}(X/S)`
  ({forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivialClasses_le_relNefClasses)}`LineBundleClass.relNumericallyTrivialClasses_le_relNefClasses`);
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv)}`LineBundleClass.relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv`:
  for proper $`f`, a class is relatively numerically trivial exactly when it and its inverse are
  relatively nef;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isRelNef_mul_iff_of_relNumericallyTrivial)}`LineBundleClass.isRelNef_mul_iff_of_relNumericallyTrivial`:
  twisting by a relatively numerically trivial class preserves and reflects relative nefness;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.isRelNef_iff_isNef)}`LineBundleClass.isRelNef_iff_isNef`:
  relative to a structure morphism $`x : X \longrightarrow \operatorname{Spec} k`, relative nefness
  is nefness over $`k`.

## References

* R. Lazarsfeld, _Positivity in Algebraic Geometry I_, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 1.4.1 and Example 1.4.3.
* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), Section 2.5.
* J. Witaszek, _Keel's base point free theorem and quotients in mixed characteristic_, Ann. of
  Math. 195 (2022), Section 2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace LineBundleClass

section Absolute

variable (k : Type u) [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (.of k))

/-- A line-bundle class {lean}`a` on a scheme {lean}`X` with structure morphism
$`x : X \longrightarrow \operatorname{Spec} k` is *nef* when its intersection number over {lean}`k`
with every integral closed curve $`C \subseteq X` proper over {lean}`k` is nonnegative. The curve is
a {lean}`k`-scheme through its closed immersion $`i : C \longrightarrow X`, and singular curves are
included. When {lean}`X` is proper over {lean}`k`, every integral closed curve is proper over
{lean}`k`. -/
def IsNef (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (i : C ⟶ X) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → 0 ≤ intersectionNumber k i a

/-- Nefness unfolded: nonnegativity of the intersection number with every integral closed curve
proper over {lean}`k`. -/
theorem isNef_iff (a : LineBundleClass X) :
    IsNef k x a ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      [IsProper (C ↘ Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
        C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → 0 ≤ intersectionNumber k i a :=
  Iff.rfl

variable {k x}

/-- The intersection number of a nef class with an integral closed curve proper over {lean}`k` is
nonnegative. -/
theorem IsNef.intersectionNumber_nonneg {a : LineBundleClass X} (ha : IsNef k x a)
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (i : C ⟶ X) [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x)
    (hC : topologicalKrullDim C = 1) : 0 ≤ intersectionNumber k i a :=
  ha C i hi hC

/-- A numerically trivial class is nef: its intersection number with every integral closed curve
is zero. -/
theorem NumericallyTrivial.isNef {a : LineBundleClass X} (ha : NumericallyTrivial k x a) :
    IsNef k x a :=
  fun _ _ _ _ i _ hi hC ↦ (ha.intersectionNumber_eq_zero i hi hC).ge

variable (k x) in
/-- The trivial class is nef. -/
@[simp]
theorem isNef_one : IsNef k x (1 : LineBundleClass X) :=
  (numericallyTrivial_one k x).isNef

variable {a b : LineBundleClass X}

/-- A product of nef classes is nef. -/
theorem IsNef.mul (ha : IsNef k x a) (hb : IsNef k x b) : IsNef k x (a * b) :=
  fun C _ _ _ i _ hi hC ↦ by
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
    rw [intersectionNumber_mul_of_isIntegral]
    exact add_nonneg (ha.intersectionNumber_nonneg i hi hC) (hb.intersectionNumber_nonneg i hi hC)

/-- Every power of a nef class is nef. -/
theorem IsNef.pow (ha : IsNef k x a) (n : ℕ) : IsNef k x (a ^ n) :=
  fun C _ _ _ i _ hi hC ↦ by
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
    rw [intersectionNumber_pow_of_isIntegral]
    exact mul_nonneg (Int.natCast_nonneg n) (ha.intersectionNumber_nonneg i hi hC)

/-- A positive power $`a^n` of a class is nef exactly when {lean}`a` is: the intersection numbers of
$`a^n` are {lean}`n` times those of {lean}`a`. -/
@[simp]
theorem isNef_pow_iff {n : ℕ} (hn : n ≠ 0) : IsNef k x (a ^ n) ↔ IsNef k x a := by
  refine ⟨fun ha C _ _ _ i _ hi hC ↦ ?_, fun ha ↦ ha.pow n⟩
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  have h := ha.intersectionNumber_nonneg i hi hC
  rw [intersectionNumber_pow_of_isIntegral] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- Nefness is unchanged by twisting with a numerically trivial class {lean}`b`: on every test curve
the intersection number of $`a \cdot b` is that of {lean}`a`. -/
theorem isNef_mul_iff_of_numericallyTrivial (hb : NumericallyTrivial k x b) :
    IsNef k x (a * b) ↔ IsNef k x a := by
  refine ⟨fun h C _ _ _ i _ hi hC ↦ ?_, fun ha ↦ ha.mul hb.isNef⟩
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  have h₀ := h.intersectionNumber_nonneg i hi hC
  rwa [intersectionNumber_mul_of_isIntegral, hb.intersectionNumber_eq_zero i hi hC, add_zero] at h₀

variable (k x) in
/-- The submonoid of nef classes on a {lean}`k`-scheme {lean}`X`: the nef cone at the level of the
Picard group. -/
def nefClasses : Submonoid (LineBundleClass X) where
  carrier := {a | IsNef k x a}
  mul_mem' := IsNef.mul
  one_mem' := isNef_one k x

/-- Membership in the submonoid of nef classes is nefness. -/
@[simp]
theorem mem_nefClasses : a ∈ nefClasses k x ↔ IsNef k x a :=
  Iff.rfl

section Proper

variable [IsProper x]

/-- On a proper {lean}`k`-scheme, a class is numerically trivial exactly when it and its inverse are
both nef: every integral closed curve is then proper over {lean}`k`. -/
theorem numericallyTrivial_iff_isNef_and_isNef_inv :
    NumericallyTrivial k x a ↔ IsNef k x a ∧ IsNef k x a⁻¹ := by
  refine ⟨fun ha ↦ ⟨ha.isNef, ha.inv.isNef⟩, fun ⟨ha, ha'⟩ ↦
    (numericallyTrivial_iff k x a).mpr fun C _ _ i _ hi hC ↦ ?_⟩
  have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
  have h := ha'.intersectionNumber_nonneg i hi hC
  rw [intersectionNumber_inv_of_isClosedImmersion k i hi hC] at h
  exact le_antisymm (neg_nonneg.mp h) (ha.intersectionNumber_nonneg i hi hC)

variable (k x) in
/-- On a proper {lean}`k`-scheme, the numerically trivial classes $`\operatorname{Pic}^{\tau}(X/k)`
are nef. -/
theorem numericallyTrivialClasses_le_nefClasses :
    (numericallyTrivialClasses k x).toSubmonoid ≤ nefClasses k x :=
  fun _ ha ↦ (mem_numericallyTrivialClasses.mp ha).isNef

end Proper

/-- Nefness restricts to closed subschemes: if {lean}`a` is nef on {lean}`X` and
$`j : Z \longrightarrow X` is a closed immersion, then $`j^* a` is nef on {lean}`Z`. -/
theorem IsNef.pullback_of_isClosedImmersion {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    {a : LineBundleClass X} (ha : IsNef k x a) : IsNef k (j ≫ x) (pullback j a) :=
  fun C _ _ _ i _ hi hC ↦ by
    rw [intersectionNumber_pullback]
    exact ha.intersectionNumber_nonneg (i ≫ j) (hi.trans (Category.assoc _ _ _).symm) hC

/-- Nefness is invariant under isomorphisms: for an isomorphism $`g : Y \longrightarrow X`, the
class $`g^* a` is nef over {lean}`k` exactly when {lean}`a` is. -/
theorem isNef_pullback_iff_of_isIso {Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g]
    {a : LineBundleClass X} : IsNef k (g ≫ x) (pullback g a) ↔ IsNef k x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback_of_isClosedImmersion g⟩
  simpa [pullback_comp, pullback_id] using h.pullback_of_isClosedImmersion (inv g)

/-- *Nefness on a curve.* On an integral {lean}`k`-scheme of dimension one, proper over {lean}`k`, a
class is nef exactly when its degree is nonnegative: the scheme is its only integral closed curve.
-/
theorem isNef_iff_eulerDegree_nonneg [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 1) {a : LineBundleClass X} :
    IsNef k (X ↘ Spec (.of k)) a ↔ 0 ≤ eulerDegree k a := by
  refine ⟨fun ha ↦ ?_, fun ha C _ _ _ i _ hi hC ↦ ?_⟩
  · simpa [intersectionNumber_def] using
      ha.intersectionNumber_nonneg (𝟙 X) (Category.id_comp _).symm hX
  · rwa [intersectionNumber_eq_eulerDegree_of_isClosedImmersion k i hX.le hi hC]

end Absolute

section RestrictScalars

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
  {x : X ⟶ Spec (.of K)} {a : LineBundleClass X}

/-- *Restriction of scalars.* Let $`K / k` be a field extension and
$`x : X \longrightarrow \operatorname{Spec} K`. A class nef over {lean}`K` is nef over {lean}`k`,
for {lean}`X` regarded as a {lean}`k`-scheme through
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k`: an integral closed curve of
{lean}`X` proper over {lean}`k` lies over {lean}`K` through {lean}`X`, it is proper over {lean}`K`
since $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k` is separated, and its degree
over {lean}`k` is $`[K : k]` times its degree over {lean}`K`. -/
theorem IsNef.restrictScalars (h : IsNef K x a) :
    IsNef k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a :=
  fun C _ _ _ i _ hi hC ↦ by
    let : C.Over (Spec (.of K)) := ⟨i ≫ x⟩
    -- Under the local `Over` instance, `C ↘ Spec K` is by definition `i ≫ x`.
    have hK : C ↘ Spec (.of K) = i ≫ x := rfl
    have : IsProper ((C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
      rw [hK, Category.assoc, ← hi]
      infer_instance
    have : IsProper (C ↘ Spec (.of K)) :=
      .of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    rw [intersectionNumber_eq_finrank_mul (κ := K) i (by rw [hK, hi, Category.assoc])]
    exact mul_nonneg (Int.natCast_nonneg _) (h.intersectionNumber_nonneg i hK hC)

/-- *Nefness along a finite extension.* Let $`K / k` be a finite field extension and
$`x : X \longrightarrow \operatorname{Spec} K`. A class is nef over {lean}`k` exactly when it is nef
over {lean}`K`: the integral closed curves of {lean}`X` proper over {lean}`k` and proper over
{lean}`K` are the same, since $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k` is
finite, and their degrees over {lean}`k` are $`[K : k] > 0` times their degrees over {lean}`K`. -/
theorem isNef_iff_of_finiteDimensional [FiniteDimensional k K] :
    IsNef k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a ↔ IsNef K x a := by
  refine ⟨fun h C _ _ _ i _ hi hC ↦ ?_, IsNef.restrictScalars⟩
  let : C.Over (Spec (.of k)) :=
    ⟨(C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))⟩
  -- Under the local `Over` instance, `C ↘ Spec k` is by definition `(C ↘ Spec K) ≫ Spec.map _`.
  have hk : C ↘ Spec (.of k) =
      (C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := rfl
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper (C ↘ Spec (.of k)) := hk ▸ inferInstance
  have h₀ := h.intersectionNumber_nonneg i (by rw [hk, hi, Category.assoc]) hC
  rw [intersectionNumber_eq_finrank_mul i rfl] at h₀
  exact nonneg_of_mul_nonneg_right h₀ (by exact_mod_cast Module.finrank_pos)

end RestrictScalars

section Relative

variable {X Y S : Scheme.{u}}

/-- *Relative nefness* of a line-bundle class {lean}`a` on {lean}`X` for a morphism
$`f : X \longrightarrow S`: for every point $`s` of {lean}`S`, the pullback of {lean}`a` to the
scheme-theoretic fibre $`X_s = X \times_S \operatorname{Spec} \kappa(s)` is nef over the residue
field $`\kappa(s)`. Every point of {lean}`S` is tested, closed or not, and degrees are taken over
$`\kappa(s)`. -/
def IsRelNef (f : X ⟶ S) (a : LineBundleClass X) : Prop :=
  ∀ s : S, IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a)

/-- Relative nefness unfolded: nefness over $`\kappa(s)` on each fibre. -/
theorem isRelNef_iff (f : X ⟶ S) (a : LineBundleClass X) :
    IsRelNef f a ↔ ∀ s : S, IsNef (S.residueField s) (f.fiberToSpecResidueField s)
      (pullback (f.fiberι s) a) :=
  Iff.rfl

/-- A relatively numerically trivial class is relatively nef. -/
theorem RelNumericallyTrivial.isRelNef {f : X ⟶ S} {a : LineBundleClass X}
    (ha : RelNumericallyTrivial f a) : IsRelNef f a :=
  fun s ↦ ((relNumericallyTrivial_iff f a).mp ha s).isNef

/-- The trivial class is relatively nef. -/
@[simp]
theorem isRelNef_one (f : X ⟶ S) : IsRelNef f (1 : LineBundleClass X) :=
  (relNumericallyTrivial_one f).isRelNef

/-- *Pullbacks from the base are relatively nef*: $`f^* N` is {lean}`f`-nef for every line-bundle
class {lean}`N` on {lean}`S`, being relatively numerically trivial. -/
theorem isRelNef_pullback (f : X ⟶ S) (N : LineBundleClass S) : IsRelNef f (pullback f N) :=
  (relNumericallyTrivial_pullback f N).isRelNef

section Monoid

variable {f : X ⟶ S} {a b : LineBundleClass X}

/-- A product of relatively nef classes is relatively nef. -/
theorem IsRelNef.mul (ha : IsRelNef f a) (hb : IsRelNef f b) : IsRelNef f (a * b) := fun s ↦ by
  rw [pullback_mul]
  exact (ha s).mul (hb s)

/-- Every power of a relatively nef class is relatively nef. -/
theorem IsRelNef.pow (ha : IsRelNef f a) (n : ℕ) : IsRelNef f (a ^ n) := fun s ↦ by
  rw [pullback_pow]
  exact (ha s).pow n

/-- A positive power $`a^n` of a class is relatively nef exactly when {lean}`a` is. -/
@[simp]
theorem isRelNef_pow_iff {n : ℕ} (hn : n ≠ 0) : IsRelNef f (a ^ n) ↔ IsRelNef f a :=
  forall_congr' fun s ↦ by rw [pullback_pow, isNef_pow_iff hn]

/-- Relative nefness is unchanged by twisting with a relatively numerically trivial class {lean}`b`.
-/
theorem isRelNef_mul_iff_of_relNumericallyTrivial (hb : RelNumericallyTrivial f b) :
    IsRelNef f (a * b) ↔ IsRelNef f a :=
  forall_congr' fun s ↦ by
    rw [pullback_mul, isNef_mul_iff_of_numericallyTrivial ((relNumericallyTrivial_iff f b).mp hb s)]

variable (f) in
/-- The submonoid of relatively nef classes for a morphism $`f : X \longrightarrow S`: the relative
nef cone at the level of the Picard group. -/
def relNefClasses : Submonoid (LineBundleClass X) where
  carrier := {a | IsRelNef f a}
  mul_mem' := IsRelNef.mul
  one_mem' := isRelNef_one f

/-- Membership in the submonoid of relatively nef classes is relative nefness. -/
@[simp]
theorem mem_relNefClasses : a ∈ relNefClasses f ↔ IsRelNef f a :=
  Iff.rfl

end Monoid

section Proper

variable {f : X ⟶ S} [IsProper f] {a : LineBundleClass X}

/-- For proper {lean}`f`, a class is relatively numerically trivial exactly when it and its inverse
are both relatively nef. -/
theorem relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv :
    RelNumericallyTrivial f a ↔ IsRelNef f a ∧ IsRelNef f a⁻¹ := by
  rw [relNumericallyTrivial_iff, isRelNef_iff, isRelNef_iff, ← forall_and]
  exact forall_congr' fun s ↦ by rw [numericallyTrivial_iff_isNef_and_isNef_inv, pullback_inv]

variable (f) in
/-- For proper {lean}`f`, the relatively numerically trivial classes
$`\operatorname{Pic}^{\tau}(X/S)` are relatively nef. -/
theorem relNumericallyTrivialClasses_le_relNefClasses :
    (relNumericallyTrivialClasses f).toSubmonoid ≤ relNefClasses f :=
  fun _ ha ↦ (mem_relNumericallyTrivialClasses.mp ha).isRelNef

end Proper

/-- For the identity of {lean}`S` every class is relatively nef: there are no curves in the fibres.
-/
@[simp]
theorem isRelNef_id (a : LineBundleClass S) : IsRelNef (𝟙 S) a :=
  pullback_id a ▸ isRelNef_pullback (𝟙 S) a

/-- Relative nefness restricts to closed subschemes: if {lean}`a` is {lean}`f`-nef and
$`j : Z \longrightarrow X` is a closed immersion, then $`j^* a` is $`(j \gg f)`-nef. -/
theorem IsRelNef.pullback_of_isClosedImmersion {f : X ⟶ S} (j : Y ⟶ X) [IsClosedImmersion j]
    {a : LineBundleClass X} (ha : IsRelNef f a) : IsRelNef (j ≫ f) (pullback j a) := fun s ↦ by
  rw [pullback_comp, ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
    ← Scheme.Hom.fiberCompMap_fiberToSpecResidueField]
  exact (ha s).pullback_of_isClosedImmersion (j.fiberCompMap f s)

/-- *Comparison with the absolute notion.* Relative to a structure morphism
$`x : X \longrightarrow \operatorname{Spec} k`, a class is relatively nef exactly when it is nef
over {lean}`k`: the fibre of {lean}`x` over the unique point $`s` of $`\operatorname{Spec} k` is
{lean}`X` itself, and $`\kappa(s) = k`. -/
theorem isRelNef_iff_isNef {k : Type u} [Field k] (x : X ⟶ Spec (.of k)) (a : LineBundleClass X) :
    IsRelNef x a ↔ IsNef k x a := by
  have key (s : Spec (.of k)) :
      IsNef ((Spec (.of k)).residueField s) (x.fiberToSpecResidueField s)
        (pullback (x.fiberι s) a) ↔ IsNef k x a := by
    obtain ⟨_, _, he⟩ := Spec.exists_algebra_residueField s
    rw [← isNef_iff_of_finiteDimensional (k := k), he, ← Scheme.Hom.fiber_fac,
      isNef_pullback_iff_of_isIso]
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact ⟨fun h ↦ (key s).mp (h s), fun h t ↦ (key t).mpr h⟩

/-- Relative to a structure morphism $`x : X \longrightarrow \operatorname{Spec} k`, the relatively
nef classes are the classes nef over {lean}`k`. -/
theorem relNefClasses_eq_nefClasses {k : Type u} [Field k] (x : X ⟶ Spec (.of k)) :
    relNefClasses x = nefClasses k x :=
  Submonoid.ext fun a ↦ isRelNef_iff_isNef x a

end Relative

end LineBundleClass

namespace projectiveLine

variable (k : Type u) [Field k]

/-- *Nefness on the projective line.* The class of the twisting sheaf $`\mathcal{O}(n)` on
$`\mathbb{P}^1_k`, which is {lean}`(picardDegreeEquiv k).symm n`
({name}`projectiveLine.picardDegreeEquiv_symm_apply`), is nef exactly when $`n \ge 0`: a class on
$`\mathbb{P}^1_k` is nef exactly when its degree is nonnegative. -/
theorem isNef_picardDegreeEquiv_symm_iff (n : ℤ) :
    LineBundleClass.IsNef k (projectiveLine k ↘ Spec (.of k))
      ((picardDegreeEquiv k).symm n).toMul ↔ 0 ≤ n := by
  rw [LineBundleClass.isNef_iff_eulerDegree_nonneg
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k), ← picardDegreeEquiv_apply,
    AddEquiv.apply_symm_apply]

end projectiveLine

end TauCeti.AlgebraicGeometry
