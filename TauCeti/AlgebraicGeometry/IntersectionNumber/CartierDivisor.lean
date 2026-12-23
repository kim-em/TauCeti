/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.BaseChange
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial
import TauCeti.AlgebraicGeometry.Curves.Normalization
import scripts.DocRoles

set_option doc.verso true

/-!
# The curve pairing of Cartier, $`\mathbb{Q}`-Cartier and $`\mathbb{R}`-Cartier divisors

Let $`X` be an integral scheme and $`\operatorname{Div}(X)` its group of Cartier divisors. For a
proper integral curve $`C` over a field $`k` with a morphism $`\iota : C \longrightarrow X`, the
intersection number of a Cartier divisor $`D` with $`C` is that of the invertible sheaf
$`\mathcal{O}_X(D)`,

$`(D \cdot C) = (\mathcal{O}_X(D) \cdot C) = \deg_k(\iota^* \mathcal{O}_X(D))`.

It restricts the sheaf $`\mathcal{O}_X(D)` to $`C` rather than a local equation of $`D`, so curves
contained in the support of $`D` are included. It is additive in $`D`, and principal divisors pair
to zero with every curve, since their sheaves are trivial.

For a commutative ring $`K`, write
$`\operatorname{Div}(X)_K = K \otimes_{\mathbb{Z}} \operatorname{Div}(X)`; the cases of interest are
$`\operatorname{Div}(X)_{\mathbb{Q}}` and $`\operatorname{Div}(X)_{\mathbb{R}}`, the
$`\mathbb{Q}`-Cartier and $`\mathbb{R}`-Cartier divisors. The pairing extends $`K`-linearly to
$`\operatorname{Div}(X)_K`. A $`K`-Cartier divisor $`D` on a proper $`k`-scheme $`X` is *numerically
trivial*, $`D \equiv 0`, when $`(D \cdot C) = 0` for every integral closed curve $`C \subseteq X`;
for a proper morphism $`f : X \longrightarrow S` it is _relatively numerically trivial_,
$`D \equiv_f 0`, when $`(D \cdot C) = 0` for every integral closed curve $`C` in every
scheme-theoretic fibre $`X_s`, with degrees over $`\kappa(s)`. These are the same test curves and
degrees as for the numerical triviality of line-bundle classes,
{name (full := TauCeti.AlgebraicGeometry.LineBundleClass.NumericallyTrivial)}`LineBundleClass.NumericallyTrivial`
and
{name (full := TauCeti.AlgebraicGeometry.LineBundleClass.RelNumericallyTrivial)}`LineBundleClass.RelNumericallyTrivial`:
when $`K` has characteristic zero, $`1 \otimes D \equiv_f 0` exactly when
$`\mathcal{O}_X(D) \equiv_f 0`. Two $`K`-Cartier divisors are _$`K`-linearly equivalent_ when their
difference is a $`K`-combination of principal divisors, and $`K`-linear equivalence implies
numerical equivalence.

When $`X` is moreover Noetherian and normal, the Cartier-to-Weil map is injective
({name (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_injective)}`Scheme.CartierDivisor.toWeilDivisorHom_injective`),
and so is its extension
$`\operatorname{Div}(X)_{\mathbb{Q}} \longrightarrow \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{Weil}(X)`,
since $`\mathbb{Q}` is flat over $`\mathbb{Z}`. A Weil divisor $`D` with rational coefficients is
_$`\mathbb{Q}`-Cartier_ when $`r D` is the Weil divisor of a Cartier divisor $`A` for some integer
$`r \ge 1`; these form the range of that extension, a $`\mathbb{Q}`-subspace. The pairing
transported along this embedding is $`(D \cdot C) = (A \cdot C) / r`, independent of the pair
$`(r, A)`, and $`\mathbb{Q}`-linearly equivalent $`\mathbb{Q}`-Cartier Weil divisors have the same
pairings with every curve. The divisor-theoretic side, $`K`-linear equivalence and the
$`\mathbb{Q}`-Cartier Weil divisors, is in
{module}`TauCeti.AlgebraicGeometry.CartierDivisor.BaseChange`.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.intersectionNumberHom)}`Scheme.CartierDivisor.intersectionNumberHom`
  applied to $`k` and ι: the pairing $`D \mapsto (D \cdot C)` on $`\operatorname{Div}(X)`;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.baseChangeIntersectionNumber)}`Scheme.CartierDivisor.baseChangeIntersectionNumber`
  applied to $`K`, $`k` and ι: its $`K`-linear extension to $`\operatorname{Div}(X)_K`, with
  $`(a \otimes D \cdot C) = a (D \cdot C)`;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.principalSubmodule_le_ker_baseChangeIntersectionNumber)}`Scheme.CartierDivisor.principalSubmodule_le_ker_baseChangeIntersectionNumber`:
  every pairing vanishes on the $`K`-combinations of principal divisors;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.NumericallyTrivial)}`Scheme.CartierDivisor.NumericallyTrivial`
  applied to $`K`, $`k` and $`x`, and
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.RelNumericallyTrivial)}`Scheme.CartierDivisor.RelNumericallyTrivial`
  applied to $`K` and $`f`: numerical and relative numerical triviality of $`K`-Cartier divisors,
  forming the $`K`-subspaces
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.numericallyTrivialSubmodule)}`numericallyTrivialSubmodule`
  applied to $`K`, $`k` and $`x`, and
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.relNumericallyTrivialSubmodule)}`relNumericallyTrivialSubmodule`
  applied to $`K` and $`f`, which contain $`\operatorname{principalSubmodule}(K, X)`;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.numericallyTrivial_one_tmul_iff)}`Scheme.CartierDivisor.numericallyTrivial_one_tmul_iff`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.relNumericallyTrivial_one_tmul_iff)}`Scheme.CartierDivisor.relNumericallyTrivial_one_tmul_iff`:
  $`1 \otimes D \equiv_f 0` iff $`\mathcal{O}_X(D) \equiv_f 0`;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierIntersectionNumber)}`Scheme.CartierDivisor.qCartierIntersectionNumber`
  applied to $`k` and ι: the pairing of $`\mathbb{Q}`-Cartier Weil divisors
  ({name (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierSubmodule)}`Scheme.CartierDivisor.qCartierSubmodule`
  of $`X`) with curves, computed by
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierIntersectionNumber_eq_div)}`Scheme.CartierDivisor.qCartierIntersectionNumber_eq_div`
  and invariant under $`\mathbb{Q}`-linear equivalence
  ({forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierIntersectionNumber_eq_of_sub_mem_baseChange_principalSubgroup)}`Scheme.CartierDivisor.qCartierIntersectionNumber_eq_of_sub_mem_baseChange_principalSubgroup`);
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.numericallyTrivial_one_tmul_iff_toLineBundleClass_eq_one)}`projectiveLine.numericallyTrivial_one_tmul_iff_toLineBundleClass_eq_one`:
  on $`\mathbb{P}^1_k` the numerically trivial Cartier divisors are those with trivial sheaf.

## References

* R. Lazarsfeld, _Positivity in Algebraic Geometry I_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 48, Springer, 2004, §1.1.C and §1.3.B: the pairing of Cartier and
  $`\mathbb{R}`-Cartier divisors with curves, numerical equivalence, and $`\mathbb{R}`-linear
  equivalence.
* [The Stacks Project, Lemma 10.157.6](https://stacks.math.columbia.edu/tag/031T): a Noetherian
  normal domain is the intersection of its localizations at height-one primes, the input to the
  injectivity of the Cartier-to-Weil map.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

noncomputable section

variable (K : Type*) [CommRing K] {X : Scheme.{u}} [IsIntegral X]

section Pairing

variable (k : Type u) [Field k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))] (ι : C ⟶ X) [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

/-- The *intersection number* $`(D \cdot C)` of a Cartier divisor $`D` with a proper integral curve
{lean}`C` over {lean}`k` mapping to {lean}`X` by {lean}`ι`, as an additive map from
$`\operatorname{Div}(X)` to $`\mathbb{Z}`: the intersection number of the class of
$`\mathcal{O}_X(D)`. The curve may be singular, and may lie in the support of $`D`. -/
def intersectionNumberHom : CartierDivisor X →+ ℤ :=
  (LineBundleClass.intersectionNumberHom k ι).comp toLineBundleClassHom

/-- The intersection number of a Cartier divisor is that of the class of its sheaf. -/
@[simp]
lemma intersectionNumberHom_apply (D : CartierDivisor X) :
    intersectionNumberHom k ι D = LineBundleClass.intersectionNumber k ι D.toLineBundleClass := by
  simp [intersectionNumberHom]

/-- *Principal divisors pair to zero* with every curve. -/
theorem intersectionNumberHom_principalCartierDivisor (f : X.functionFieldˣ) :
    intersectionNumberHom k ι (principalCartierDivisor X f) = 0 := by
  rw [intersectionNumberHom_apply, toLineBundleClass_principalCartierDivisor,
    LineBundleClass.intersectionNumber_one]

/-- Every principal Cartier divisor lies in the kernel of every curve pairing; hence linearly
equivalent Cartier divisors have the same intersection number with every curve. -/
theorem principalSubgroup_le_ker_intersectionNumberHom :
    principalSubgroup X ≤ (intersectionNumberHom k ι).ker := by
  intro D hD
  obtain ⟨f, rfl⟩ := mem_principalSubgroup.mp hD
  exact intersectionNumberHom_principalCartierDivisor k ι f

/-- The *pairing of {lean}`K`-Cartier divisors* with a proper integral curve {lean}`C` over
{lean}`k`: the {lean}`K`-linear extension (a $`K`-linear map from $`\operatorname{Div}(X)_K` to
$`K`) of $`D \mapsto (D \cdot C)` to
$`\operatorname{Div}(X)_K = K \otimes_{\mathbb{Z}} \operatorname{Div}(X)`. For $`K = \mathbb{Q}` and
$`K = \mathbb{R}` this is the pairing of $`\mathbb{Q}`-Cartier and $`\mathbb{R}`-Cartier divisors
with curves. -/
def baseChangeIntersectionNumber : K ⊗[ℤ] CartierDivisor X →ₗ[K] K :=
  ((Int.castAddHom K).comp (intersectionNumberHom k ι)).toIntLinearMap.liftBaseChange K

/-- The pairing of $`a \otimes D` with a curve is $`a (D \cdot C)`. -/
@[simp]
lemma baseChangeIntersectionNumber_tmul (a : K) (D : CartierDivisor X) :
    baseChangeIntersectionNumber K k ι (a ⊗ₜ D) = a * intersectionNumberHom k ι D := by
  rw [baseChangeIntersectionNumber, LinearMap.liftBaseChange_tmul, smul_eq_mul,
    AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, Int.coe_castAddHom]

/-- *{lean}`K`-linearly equivalent {lean}`K`-Cartier divisors have the same intersection number*
with every curve: the pairing vanishes on {lean}`K`-combinations of principal divisors. -/
theorem principalSubmodule_le_ker_baseChangeIntersectionNumber :
    principalSubmodule K X ≤ LinearMap.ker (baseChangeIntersectionNumber K k ι) := by
  refine (principalSubmodule_le_iff K).mpr fun D hD ↦ ?_
  obtain ⟨f, rfl⟩ := mem_principalSubgroup.mp hD
  rw [LinearMap.mem_ker, baseChangeIntersectionNumber_tmul,
    intersectionNumberHom_principalCartierDivisor, Int.cast_zero, mul_zero]

end Pairing

section Absolute

variable (k : Type u) [Field k] (x : X ⟶ Spec (.of k)) [IsProper x]

/-- A {lean}`K`-Cartier divisor {lean}`D` on an integral proper scheme {lean}`X` over {lean}`k` with
structure morphism {lean}`x` is *numerically trivial*, $`D \equiv 0`, when its intersection number
over {lean}`k` with every integral closed curve $`C \subseteq X` vanishes. The test curves are those
of {name}`LineBundleClass.NumericallyTrivial`; such a curve is proper over {lean}`k` of dimension
one, which makes the pairing available. -/
def NumericallyTrivial (D : K ⊗[ℤ] CartierDivisor X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1),
    have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    baseChangeIntersectionNumber K k i D = 0

variable {K k x}

/-- Numerical triviality of a {lean}`K`-Cartier divisor, as vanishing of its pairing with every
integral closed curve. -/
theorem numericallyTrivial_iff {D : K ⊗[ℤ] CartierDivisor X} :
    NumericallyTrivial K k x D ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))] (i : C ⟶ X)
      [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 →
        baseChangeIntersectionNumber K k i D = 0 := by
  refine ⟨fun h C _ _ _ _ i _ hi hC ↦ h C i hi hC, fun h C _ _ i _ hi hC ↦ ?_⟩
  have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hC.le
  exact h C i hi hC

/-- The pairing of a numerically trivial {lean}`K`-Cartier divisor with an integral closed curve
vanishes. -/
theorem NumericallyTrivial.baseChangeIntersectionNumber_eq_zero {D : K ⊗[ℤ] CartierDivisor X}
    (hD : NumericallyTrivial K k x D) {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))] (i : C ⟶ X)
    [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1) :
    baseChangeIntersectionNumber K k i D = 0 :=
  numericallyTrivial_iff.mp hD C i hi hC

variable (K k x) in
/-- The {lean}`K`-subspace of numerically trivial {lean}`K`-Cartier divisors on an integral proper
{lean}`k`-scheme. -/
def numericallyTrivialSubmodule : Submodule K (K ⊗[ℤ] CartierDivisor X) where
  carrier := {D | NumericallyTrivial K k x D}
  add_mem' {D E} hD hE := numericallyTrivial_iff.mpr fun C _ _ _ _ i _ hi hC ↦ by
    rw [map_add, hD.baseChangeIntersectionNumber_eq_zero i hi hC,
      hE.baseChangeIntersectionNumber_eq_zero i hi hC, add_zero]
  zero_mem' := numericallyTrivial_iff.mpr fun C _ _ _ _ i _ _ _ ↦ map_zero _
  smul_mem' a D hD := numericallyTrivial_iff.mpr fun C _ _ _ _ i _ hi hC ↦ by
    rw [map_smul, hD.baseChangeIntersectionNumber_eq_zero i hi hC, smul_zero]

/-- Membership in the subspace of numerically trivial {lean}`K`-Cartier divisors. -/
@[simp]
theorem mem_numericallyTrivialSubmodule {D : K ⊗[ℤ] CartierDivisor X} :
    D ∈ numericallyTrivialSubmodule K k x ↔ NumericallyTrivial K k x D :=
  Iff.rfl

/-- *Numerical triviality of a Cartier divisor is that of its sheaf.* Over a ring {lean}`K` of
characteristic zero, $`1 \otimes D` is numerically trivial exactly when $`\mathcal{O}_X(D)` is. -/
@[simp]
theorem numericallyTrivial_one_tmul_iff [CharZero K] (D : CartierDivisor X) :
    NumericallyTrivial K k x (1 ⊗ₜ D) ↔
      LineBundleClass.NumericallyTrivial k x D.toLineBundleClass := by
  rw [LineBundleClass.numericallyTrivial_iff]
  refine ⟨fun h C _ _ i _ hi hC ↦ by simpa using h C i hi hC,
    fun h ↦ numericallyTrivial_iff.mpr fun C _ _ _ _ i _ hi hC ↦ by simpa using h C i hi hC⟩

variable (K k x) in
/-- *{lean}`K`-linear equivalence implies numerical equivalence*: every {lean}`K`-combination of
principal divisors is numerically trivial. -/
theorem principalSubmodule_le_numericallyTrivialSubmodule :
    principalSubmodule K X ≤ numericallyTrivialSubmodule K k x := fun _ hD ↦
  numericallyTrivial_iff.mpr fun _ _ _ _ _ i _ _ _ ↦
    principalSubmodule_le_ker_baseChangeIntersectionNumber K k i hD

end Absolute

section Relative

variable {S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- A {lean}`K`-Cartier divisor {lean}`D` on {lean}`X` is *relatively numerically trivial* for a
proper morphism $`f : X \longrightarrow S`, $`D \equiv_f 0`, when for every point $`s` of {lean}`S`
its intersection number over $`\kappa(s)` with every integral closed curve $`C` of the
scheme-theoretic fibre $`X_s`, mapping to {lean}`X` through $`X_s \longrightarrow X`, vanishes. The
test curves are those of {name}`LineBundleClass.RelNumericallyTrivial`. -/
def RelNumericallyTrivial (D : K ⊗[ℤ] CartierDivisor X) : Prop :=
  ∀ (s : S) (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (S.residueField s))]
    (i : C ⟶ f.fiber s) [IsClosedImmersion i]
    (hi : C ↘ Spec (S.residueField s) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1),
    have : IsProper (C ↘ Spec (S.residueField s)) := hi ▸ inferInstance
    have : RelativeDimensionLE 1 (C ↘ Spec (S.residueField s)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    baseChangeIntersectionNumber K (S.residueField s) (i ≫ f.fiberι s) D = 0

variable {K f}

/-- Relative numerical triviality of a {lean}`K`-Cartier divisor, as vanishing of its pairing with
every integral closed curve in every fibre. -/
theorem relNumericallyTrivial_iff {D : K ⊗[ℤ] CartierDivisor X} :
    RelNumericallyTrivial K f D ↔ ∀ (s : S) (C : Scheme.{u}) [IsIntegral C]
      [C.Over (Spec (S.residueField s))] [IsProper (C ↘ Spec (S.residueField s))]
      [RelativeDimensionLE 1 (C ↘ Spec (S.residueField s))] (i : C ⟶ f.fiber s)
      [IsClosedImmersion i], C ↘ Spec (S.residueField s) = i ≫ f.fiberToSpecResidueField s →
        topologicalKrullDim C = 1 →
          baseChangeIntersectionNumber K (S.residueField s) (i ≫ f.fiberι s) D = 0 := by
  refine ⟨fun h s C _ _ _ _ i _ hi hC ↦ h s C i hi hC, fun h s C _ _ i _ hi hC ↦ ?_⟩
  have : IsProper (C ↘ Spec (S.residueField s)) := hi ▸ inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (S.residueField s)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  exact h s C i hi hC

/-- The pairing of a relatively numerically trivial {lean}`K`-Cartier divisor with an integral
closed curve in a fibre vanishes. -/
theorem RelNumericallyTrivial.baseChangeIntersectionNumber_eq_zero
    {D : K ⊗[ℤ] CartierDivisor X} (hD : RelNumericallyTrivial K f D) (s : S) {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (S.residueField s))] [IsProper (C ↘ Spec (S.residueField s))]
    [RelativeDimensionLE 1 (C ↘ Spec (S.residueField s))] (i : C ⟶ f.fiber s)
    [IsClosedImmersion i] (hi : C ↘ Spec (S.residueField s) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1) :
    baseChangeIntersectionNumber K (S.residueField s) (i ≫ f.fiberι s) D = 0 :=
  relNumericallyTrivial_iff.mp hD s C i hi hC

variable (K f) in
/-- The {lean}`K`-subspace of relatively numerically trivial {lean}`K`-Cartier divisors for a proper
morphism {lean}`f`. -/
def relNumericallyTrivialSubmodule : Submodule K (K ⊗[ℤ] CartierDivisor X) where
  carrier := {D | RelNumericallyTrivial K f D}
  add_mem' {D E} hD hE := relNumericallyTrivial_iff.mpr fun s C _ _ _ _ i _ hi hC ↦ by
    rw [map_add, hD.baseChangeIntersectionNumber_eq_zero s i hi hC,
      hE.baseChangeIntersectionNumber_eq_zero s i hi hC, add_zero]
  zero_mem' := relNumericallyTrivial_iff.mpr fun _ C _ _ _ _ i _ _ _ ↦ map_zero _
  smul_mem' a D hD := relNumericallyTrivial_iff.mpr fun s C _ _ _ _ i _ hi hC ↦ by
    rw [map_smul, hD.baseChangeIntersectionNumber_eq_zero s i hi hC, smul_zero]

/-- Membership in the subspace of relatively numerically trivial {lean}`K`-Cartier divisors. -/
@[simp]
theorem mem_relNumericallyTrivialSubmodule {D : K ⊗[ℤ] CartierDivisor X} :
    D ∈ relNumericallyTrivialSubmodule K f ↔ RelNumericallyTrivial K f D :=
  Iff.rfl

/-- *Relative numerical triviality of a Cartier divisor is that of its sheaf.* Over a ring {lean}`K`
of characteristic zero, $`1 \otimes D \equiv_f 0` exactly when $`\mathcal{O}_X(D) \equiv_f 0`. -/
@[simp]
theorem relNumericallyTrivial_one_tmul_iff [CharZero K] (D : CartierDivisor X) :
    RelNumericallyTrivial K f (1 ⊗ₜ D) ↔
      LineBundleClass.RelNumericallyTrivial f D.toLineBundleClass := by
  rw [relNumericallyTrivial_iff, LineBundleClass.relNumericallyTrivial_iff]
  refine ⟨fun h s ↦ (LineBundleClass.numericallyTrivial_iff _ _ _).mpr fun C _ _ i _ hi hC ↦ ?_,
    fun h s C _ _ _ _ i _ hi hC ↦ ?_⟩
  · have : IsProper (C ↘ Spec (S.residueField s)) := hi ▸ inferInstance
    have : RelativeDimensionLE 1 (C ↘ Spec (S.residueField s)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    simpa using h s C i hi hC
  · simpa using (h s).intersectionNumber_eq_zero i hi hC

variable (K f) in
/-- *{lean}`K`-linear equivalence implies relative numerical equivalence*: every
{lean}`K`-combination of principal divisors is relatively numerically trivial. -/
theorem principalSubmodule_le_relNumericallyTrivialSubmodule :
    principalSubmodule K X ≤ relNumericallyTrivialSubmodule K f := fun _ hD ↦
  relNumericallyTrivial_iff.mpr fun s _ _ _ _ _ i _ _ _ ↦
    principalSubmodule_le_ker_baseChangeIntersectionNumber K (S.residueField s) (i ≫ f.fiberι s) hD

end Relative

section Weil

variable [IsNoetherian X]

variable [IsNormalScheme X]

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] (ι : C ⟶ X)
  [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

/-- The *pairing of $`\mathbb{Q}`-Cartier Weil divisors* with a proper integral curve {lean}`C` over
{lean}`k`: the pairing of $`\operatorname{Div}(X)_{\mathbb{Q}}` transported along
{lean}`qCartierEquiv X`. -/
def qCartierIntersectionNumber : qCartierSubmodule X →ₗ[ℚ] ℚ :=
  baseChangeIntersectionNumber ℚ k ι ∘ₗ (qCartierEquiv X).symm.toLinearMap

/-- The pairing of the Weil divisor of a $`\mathbb{Q}`-Cartier divisor is the pairing of the latter.
-/
@[simp]
theorem qCartierIntersectionNumber_qCartierEquiv (E : ℚ ⊗[ℤ] CartierDivisor X) :
    qCartierIntersectionNumber k ι (qCartierEquiv X E) = baseChangeIntersectionNumber ℚ k ι E := by
  rw [qCartierIntersectionNumber, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- *The pairing of a $`\mathbb{Q}`-Cartier Weil divisor.* If $`r D` is the Weil divisor of a
Cartier divisor {lean}`A` with $`r \ge 1`, then $`(D \cdot C) = (A \cdot C) / r`; in particular the
right side does not depend on the pair $`(r, A)`. -/
theorem qCartierIntersectionNumber_eq_div (D : qCartierSubmodule X) {r : ℕ} (hr : 0 < r)
    {A : CartierDivisor X} (h : (r : ℚ) • (D : ℚ ⊗[ℤ] SchemeWeilDivisor X) = 1 ⊗ₜ A.toWeilDivisor) :
    qCartierIntersectionNumber k ι D = intersectionNumberHom k ι A / r := by
  have hD : qCartierEquiv X ((r⁻¹ : ℚ) ⊗ₜ A) = D :=
    Subtype.ext <| (coe_qCartierEquiv_apply _).trans <|
      baseChangeToWeilDivisor_inv_tmul (Nat.cast_ne_zero.mpr hr.ne') h
  rw [← hD, qCartierIntersectionNumber_qCartierEquiv, baseChangeIntersectionNumber_tmul,
    inv_mul_eq_div]

/-- *$`\mathbb{Q}`-linearly equivalent $`\mathbb{Q}`-Cartier Weil divisors have equal pairings* with
every curve: if $`D - D'` is a $`\mathbb{Q}`-combination of principal Weil divisors, then
$`(D \cdot C) = (D' \cdot C)`. -/
theorem qCartierIntersectionNumber_eq_of_sub_mem_baseChange_principalSubgroup
    {D D' : qCartierSubmodule X}
    (h : (D - D' : ℚ ⊗[ℤ] SchemeWeilDivisor X) ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup.toIntSubmodule.baseChange ℚ) :
    qCartierIntersectionNumber k ι D = qCartierIntersectionNumber k ι D' := by
  rw [← sub_eq_zero, ← map_sub]
  exact principalSubmodule_le_ker_baseChangeIntersectionNumber ℚ k ι
    (qCartierEquiv_symm_mem_principalSubmodule h)

end Weil

end

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

/-- *Numerically trivial Cartier divisors on the projective line.* Over a ring {lean}`K` of
characteristic zero, a Cartier divisor {lean}`D` on $`\mathbb{P}^1_k` is numerically trivial as a
{lean}`K`-Cartier divisor exactly when $`\mathcal{O}(D)` is trivial; for instance a divisor with
$`\mathcal{O}(D) \cong \mathcal{O}(1)` is not. -/
theorem numericallyTrivial_one_tmul_iff_toLineBundleClass_eq_one (K : Type*) [CommRing K]
    [CharZero K] (k : Type u) [Field k] (D : Scheme.CartierDivisor (projectiveLine k)) :
    Scheme.CartierDivisor.NumericallyTrivial K k (projectiveLine k ↘ Spec (.of k)) (1 ⊗ₜ D) ↔
      D.toLineBundleClass = 1 := by
  simp

end TauCeti.AlgebraicGeometry.projectiveLine
