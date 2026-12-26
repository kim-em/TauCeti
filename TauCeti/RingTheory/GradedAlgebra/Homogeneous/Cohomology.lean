/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Cocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# The group of grading cocycles up to cohomology

Let $`A` be a commutative $`R`-algebra graded by $`\mathbb{Z}` through $`\mathcal{A}`, so that the
multiplicative group $`\mathbb{G}_m` acts on $`\operatorname{Spec} A` with coaction
$`\rho = \operatorname{decomposeLaurent}(\mathcal{A}) : A \to A[T;T^{-1}]`. A
$`\mathbb{G}_m`-linearisation of the trivial line bundle on $`\operatorname{Spec} A` is a grading
cocycle $`u \in A[T;T^{-1}]` ({name}`TauCeti.GradedAlgebra.IsGradingCocycle`), and two of them give
isomorphic linearised bundles exactly when they are cohomologous, $`\rho(v) u' = v u` for a unit
$`v` of $`A`. This file shows that these classes form an abelian group, the group law being the
tensor product of linearisations, that is, the product of cocycles, and compares it with the shift
classes.

Writing $`s` for a second variable, the cocycle identity $`u(s t) = \rho_t(u(s)) u(t)` holds in
$`A[t;t^{-1}][s;s^{-1}]`, where both sides are multiplicative in $`u`. So the cocycles are a
subgroup {forward}`TauCeti.GradedAlgebra.gradingCocycles` of $`\mathcal{A}` of the units of
$`A[T;T^{-1}]`, the coboundaries $`v \rho(v)^{-1}` form the range of a homomorphism
{forward}`TauCeti.GradedAlgebra.gradingCoboundary` of $`\mathcal{A}` from $`A^\times` to the
cocycles, and the quotient is {forward}`TauCeti.GradedAlgebra.GradingCohomology` of
$`\mathcal{A}`, the group of $`\mathbb{G}_m`-linearisations of the trivial line bundle on
$`\operatorname{Spec} A` up to isomorphism. Two cocycles have the same class exactly when the
gradings of the $`A`-module $`A` that they define are isomorphic
({forward (full := TauCeti.GradedAlgebra.GradingCohomology.mk_eq_mk_iff_exists_linearEquiv)}`GradingCohomology.mk_eq_mk_iff_exists_linearEquiv`).

The shift $`A(d)` is the grading defined by the cocycle $`T(-d)`
({forward}`TauCeti.GradedAlgebra.shiftCocycle` of $`\mathcal{A}` and $`d`). This gives an
injective homomorphism {forward}`TauCeti.GradedAlgebra.shiftClassToGradingCohomology` of
$`\mathcal{A}` from {name}`TauCeti.ShiftClassGroup` of $`\mathcal{A}`, and when
$`\operatorname{Spec} A` is connected it is an isomorphism
({forward (full := TauCeti.GradedAlgebra.shiftClassGroupEquivGradingCohomology)}`shiftClassGroupEquivGradingCohomology`):
every linearisation of the trivial line bundle is then isomorphic to that of a character.

## Main definitions

* {forward}`TauCeti.GradedAlgebra.gradingCocycles` of $`\mathcal{A}`: the grading cocycles, as a
  subgroup of the units of $`A[T;T^{-1}]`.
* {forward}`TauCeti.GradedAlgebra.gradingCoboundary` of $`\mathcal{A}`: the coboundary
  $`v \mapsto v \rho(v)^{-1}` of a unit of $`A`.
* {forward}`TauCeti.GradedAlgebra.GradingCohomology` of $`\mathcal{A}`: grading cocycles modulo
  coboundaries.
* {forward}`TauCeti.GradedAlgebra.shiftCocycle` of $`\mathcal{A}` and $`d`: the cocycle $`T(-d)` of
  the shift $`A(d)`.
* {forward}`TauCeti.GradedAlgebra.shiftClassToGradingCohomology` of $`\mathcal{A}`: the class of
  the shift $`A(d)`, as a homomorphism from {name}`TauCeti.ShiftClassGroup` of $`\mathcal{A}`.

## Main results

* {forward}`TauCeti.GradedAlgebra.GradingCohomology.mk_eq_mk_iff`: two cocycles have the same class
  iff they are cohomologous.
* {forward}`TauCeti.GradedAlgebra.GradingCohomology.mk_eq_mk_iff_exists_linearEquiv`: two cocycles
  have the same class iff the gradings they define are isomorphic.
* {forward}`TauCeti.GradedAlgebra.shiftClassToGradingCohomology_injective`: distinct shift classes
  give non-isomorphic linearisations.
* {forward}`TauCeti.GradedAlgebra.shiftClassGroupEquivGradingCohomology`: on a connected spectrum,
  the shift class group is isomorphic to the group of linearisations of the trivial line bundle.

## References

* D. Mumford, J. Fogarty, F. Kirwan, _Geometric Invariant Theory_, 3rd ed., Springer (1994),
  Chapter 1, §3.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.GradedAlgebra

noncomputable section

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

/-! ### The cocycle identity in two variables -/

section TwoVariables

/-- The coaction applied to the coefficients of {lean}`u`, times {lean}`u`, has the coefficient
$`\rho(u_e) \cdot u` at $`s^e`. -/
private theorem coeff_mapRingHom_mul_C (u : A[T;T⁻¹]) (e : ℤ) :
    (AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜) u * C u).coeff e =
      decomposeLaurent 𝒜 (u.coeff e) * u := by
  rw [mul_comm, coeff_C_mul, AddMonoidAlgebra.coeff_mapRingHom, coe_decomposeLaurentRingHom,
    mul_comm]

/-- The cocycle identity $`u(t s) = \rho_t(u(s)) u(t)` in $`A[t;t^{-1}][s;s^{-1}]`, which is
multiplicative in {lean}`u`. -/
private theorem isGradingCocycle_iff {u : A[T;T⁻¹]} :
    IsGradingCocycle 𝒜 u ↔
      AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜) u * C u = comulRingHom A u ∧
        eval₂ (RingHom.id A) 1 u = 1 := by
  refine ⟨fun h ↦ ⟨LaurentPolynomial.ext fun e ↦ ?_, h.eval₂_one⟩, fun ⟨h, h1⟩ ↦ ⟨fun e ↦ ?_, h1⟩⟩
  · rw [coeff_mapRingHom_mul_C, coeff_comulRingHom, h.decomposeLaurent_coeff_mul]
  · have := congrArg (·.coeff e) h
    simpa only [coeff_mapRingHom_mul_C, coeff_comulRingHom] using this

end TwoVariables

/-! ### Cocycles and coboundaries -/

/-- The grading cocycles for {lean}`𝒜`, the $`\mathbb{G}_m`-linearisations of the trivial line
bundle on $`\operatorname{Spec} A`, as a subgroup of the units of {lean}`A[T;T⁻¹]`. The product of
two cocycles is the cocycle of the tensor product of the linearisations. -/
def gradingCocycles : Subgroup A[T;T⁻¹]ˣ where
  carrier := {u | IsGradingCocycle 𝒜 u}
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, isGradingCocycle_iff] at hu hv ⊢
    simp only [Units.val_mul, map_mul]
    rw [← hu.1, ← hv.1, hu.2, hv.2, one_mul]
    exact ⟨by ring, rfl⟩
  one_mem' := by simpa using isGradingCocycle_T 𝒜 0
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, isGradingCocycle_iff] at hu ⊢
    -- The identity for `u` is an identity of units in `A[t;t⁻¹][s;s⁻¹]`; invert it.
    have h : Units.map (C : A[T;T⁻¹] →+* A[T;T⁻¹][T;T⁻¹]).toMonoidHom u *
        Units.map (AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜)).toMonoidHom u =
          Units.map (comulRingHom A).toMonoidHom u :=
      Units.ext (by simpa [mul_comm] using hu.1)
    have h₁ : Units.map (eval₂ (RingHom.id A) 1).toMonoidHom u = 1 :=
      Units.ext (by simpa using hu.2)
    constructor
    · simpa using congrArg (fun w ↦ ((w⁻¹ : Units _) : A[T;T⁻¹][T;T⁻¹])) h
    · simpa using congrArg (fun w ↦ ((w⁻¹ : Aˣ) : A)) h₁

/-- A unit of {lean}`A[T;T⁻¹]` lies in {lean}`gradingCocycles 𝒜` exactly when it is a grading
cocycle. -/
@[simp]
theorem mem_gradingCocycles {u : A[T;T⁻¹]ˣ} : u ∈ gradingCocycles 𝒜 ↔ IsGradingCocycle 𝒜 u :=
  Iff.rfl

/-- The coboundary $`v \rho(v^{-1})` of a unit of {lean}`A` is a cocycle. -/
private theorem isGradingCocycle_C_mul_decomposeLaurent_inv (v : Aˣ) :
    IsGradingCocycle 𝒜 (C (v : A) * decomposeLaurent 𝒜 ↑v⁻¹) := by
  have hρ := mapRingHom_decomposeLaurent 𝒜 ↑v⁻¹
  rw [isGradingCocycle_iff]
  refine ⟨?_, ?_⟩
  · simp only [map_mul, mapRingHom_C, comulRingHom_C, coe_decomposeLaurentRingHom, ← hρ]
    calc _ = C (C (v : A)) * AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜)
          (decomposeLaurent 𝒜 ↑v⁻¹) *
          C (decomposeLaurent 𝒜 (v : A) * decomposeLaurent 𝒜 ↑v⁻¹) := by
            rw [map_mul]; ring
      _ = _ := by rw [decomposeLaurent_mul_decomposeLaurent_inv, map_one, mul_one]
  · simp

/-- The unit $`v \rho(v^{-1})` of {lean}`A[T;T⁻¹]`, before restricting to the cocycles. -/
private theorem coe_map_C_mul_inv_map_decomposeLaurentRingHom (v : Aˣ) :
    (((Units.map (C : A →+* A[T;T⁻¹]).toMonoidHom *
        (Units.map (decomposeLaurentRingHom 𝒜).toMonoidHom)⁻¹) v : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) =
      C (v : A) * decomposeLaurent 𝒜 ↑v⁻¹ := by
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, ← map_inv, Units.val_mul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, coe_decomposeLaurentRingHom]

/-- The coboundary $`v \mapsto v \rho(v)^{-1}` of a unit of {lean}`A`, with $`\rho` the coaction.
Multiplying a cocycle by a coboundary does not change the isomorphism class of the linearisation it
defines. -/
def gradingCoboundary : Aˣ →* gradingCocycles 𝒜 :=
  (Units.map (C : A →+* A[T;T⁻¹]).toMonoidHom *
      (Units.map (decomposeLaurentRingHom 𝒜).toMonoidHom)⁻¹).codRestrict _ fun v ↦ by
    rw [mem_gradingCocycles, coe_map_C_mul_inv_map_decomposeLaurentRingHom]
    exact isGradingCocycle_C_mul_decomposeLaurent_inv 𝒜 v

/-- The coboundary of {lean}`v` is $`v \rho(v^{-1})`. -/
@[simp]
theorem coe_gradingCoboundary (v : Aˣ) :
    ((gradingCoboundary 𝒜 v : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = C (v : A) * decomposeLaurent 𝒜 ↑v⁻¹ := by
  rw [gradingCoboundary, MonoidHom.codRestrict_apply,
    coe_map_C_mul_inv_map_decomposeLaurentRingHom]

/-- The group of grading cocycles modulo coboundaries: the $`\mathbb{G}_m`-linearisations of the
trivial line bundle on $`\operatorname{Spec} A` up to isomorphism, with the group law of the tensor
product. -/
abbrev GradingCohomology : Type _ :=
  gradingCocycles 𝒜 ⧸ (gradingCoboundary 𝒜).range

variable {𝒜}

/-- Two cocycles have the same class exactly when they are cohomologous:
$`\rho(v) \cdot u' = v \cdot u` for a unit $`v` of {lean}`A`. -/
theorem GradingCohomology.mk_eq_mk_iff {u u' : gradingCocycles 𝒜} :
    (u : GradingCohomology 𝒜) = u' ↔
      ∃ v : Aˣ, decomposeLaurent 𝒜 (v : A) * ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) =
        C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  refine ⟨fun ⟨v, h⟩ ↦ ⟨v, ?_⟩, fun ⟨v, h⟩ ↦ ⟨v, ?_⟩⟩
  · rw [eq_inv_mul_iff_mul_eq] at h
    rw [← h, Subgroup.coe_mul, Units.val_mul, coe_gradingCoboundary]
    calc _ = C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) *
          (decomposeLaurent 𝒜 (v : A) * decomposeLaurent 𝒜 ↑v⁻¹) := by ring
      _ = _ := by rw [decomposeLaurent_mul_decomposeLaurent_inv, mul_one]
  · rw [eq_inv_mul_iff_mul_eq]
    refine Subtype.ext (Units.ext ?_)
    rw [Subgroup.coe_mul, Units.val_mul, coe_gradingCoboundary]
    calc _ = decomposeLaurent 𝒜 ↑v⁻¹ * (C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) := by ring
      _ = decomposeLaurent 𝒜 ↑v⁻¹ * decomposeLaurent 𝒜 (v : A) *
          ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) := by rw [← h, mul_assoc]
      _ = _ := by
        rw [mul_comm (decomposeLaurent 𝒜 ↑v⁻¹), decomposeLaurent_mul_decomposeLaurent_inv, one_mul]

/-- *Classes of cocycles are isomorphism classes of gradings.* Two cocycles have the same class
exactly when the gradings of the {lean}`A`-module {lean}`A` that they define are isomorphic. -/
theorem GradingCohomology.mk_eq_mk_iff_exists_linearEquiv {u u' : gradingCocycles 𝒜} :
    (u : GradingCohomology 𝒜) = u' ↔
      ∃ φ : A ≃ₗ[A] A, ∀ n x, φ x ∈ cocycleGrading 𝒜 ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n ↔
        x ∈ cocycleGrading 𝒜 ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n := by
  rw [mk_eq_mk_iff, exists_linearEquiv_iff_exists_mul_eq u.property]

/-! ### Shifts -/

variable (𝒜)

/-- The cocycle $`T(-d)` of the shift $`A(d)`, the grading whose degree-$`n` piece is
$`\mathcal{A} (n + d)`. -/
def shiftCocycle (d : ℤ) : gradingCocycles 𝒜 :=
  ⟨genericUnit A ^ (-d), by
    rw [mem_gradingCocycles, genericUnit_zpow_val]
    exact isGradingCocycle_T 𝒜 (-d)⟩

/-- The cocycle of the shift $`A(d)` is the monomial $`T(-d)`. -/
@[simp]
theorem coe_shiftCocycle (d : ℤ) :
    ((shiftCocycle 𝒜 d : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T (-d) :=
  genericUnit_zpow_val A (-d)

/-- The grading defined by the cocycle of the shift $`A(d)` is $`A(d)`. -/
theorem cocycleGrading_shiftCocycle (d n : ℤ) :
    cocycleGrading 𝒜 ((shiftCocycle 𝒜 d : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n = 𝒜 (n + d) := by
  rw [coe_shiftCocycle, cocycleGrading_T, sub_neg_eq_add]

/-- The cocycle of the shift $`A(0) = A` is the trivial cocycle. -/
@[simp]
theorem shiftCocycle_zero : shiftCocycle 𝒜 0 = 1 :=
  Subtype.ext (by simp [shiftCocycle])

/-- The cocycle of $`A(d + e) = A(d) \otimes A(e)` is the product of the cocycles. -/
@[simp]
theorem shiftCocycle_add (d e : ℤ) :
    shiftCocycle 𝒜 (d + e) = shiftCocycle 𝒜 d * shiftCocycle 𝒜 e :=
  Subtype.ext (by simp only [shiftCocycle, Subgroup.coe_mul, neg_add, zpow_add])

/-- The cocycles of two shifts have the same class exactly when the shifts differ by the degree of
a homogeneous unit. -/
theorem mk_shiftCocycle_eq_mk_shiftCocycle_iff {d e : ℤ} :
    (shiftCocycle 𝒜 d : GradingCohomology 𝒜) = shiftCocycle 𝒜 e ↔
      e - d ∈ homogeneousUnitDegrees 𝒜 := by
  rw [GradingCohomology.mk_eq_mk_iff, coe_shiftCocycle, coe_shiftCocycle, exists_mul_T_eq_iff,
    neg_sub_neg]

/-- The cocycle of a shift $`A(d)` is a coboundary exactly when {lean}`d` is the degree of a
homogeneous unit. -/
theorem mk_shiftCocycle_eq_one_iff {d : ℤ} :
    (shiftCocycle 𝒜 d : GradingCohomology 𝒜) = 1 ↔ d ∈ homogeneousUnitDegrees 𝒜 := by
  rw [← QuotientGroup.mk_one, ← shiftCocycle_zero, mk_shiftCocycle_eq_mk_shiftCocycle_iff,
    zero_sub, neg_mem_iff]

/-- The class of the shift $`A(d)` in the group of linearisations of the trivial line bundle, as a
homomorphism from the shift class group. It is injective
({forward}`shiftClassToGradingCohomology_injective`), and bijective when $`\operatorname{Spec} A` is
connected ({forward}`shiftClassGroupEquivGradingCohomology`). -/
def shiftClassToGradingCohomology : ShiftClassGroup 𝒜 →+ Additive (GradingCohomology 𝒜) :=
  QuotientAddGroup.lift _
    { toFun d := Additive.ofMul (shiftCocycle 𝒜 d : GradingCohomology 𝒜)
      map_zero' := by simp
      map_add' d e := by simp only [shiftCocycle_add, QuotientGroup.mk_mul, ofMul_mul] }
    fun d hd ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        (mk_shiftCocycle_eq_one_iff 𝒜).2 hd, ofMul_one]

/-- The image of the class of {lean}`d` is the class of the cocycle of the shift $`A(d)`. -/
@[simp]
theorem shiftClassToGradingCohomology_mk (d : ℤ) :
    shiftClassToGradingCohomology 𝒜 (d : ShiftClassGroup 𝒜) =
      Additive.ofMul (shiftCocycle 𝒜 d : GradingCohomology 𝒜) :=
  (rfl)

/-- Distinct shift classes give non-isomorphic linearisations of the trivial line bundle. -/
theorem shiftClassToGradingCohomology_injective :
    Function.Injective (shiftClassToGradingCohomology 𝒜) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ d
  rw [shiftClassToGradingCohomology_mk, ← ofMul_one, EmbeddingLike.apply_eq_iff_eq,
    mk_shiftCocycle_eq_one_iff] at hx
  exact (QuotientAddGroup.eq_zero_iff d).2 hx

end Semiring

section Ring

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] [PreconnectedSpace (PrimeSpectrum A)]

/-- On a connected spectrum, every linearisation of the trivial line bundle is isomorphic to that
of a shift. -/
theorem shiftClassToGradingCohomology_surjective :
    Function.Surjective (shiftClassToGradingCohomology 𝒜) := by
  intro x
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  induction x using QuotientGroup.induction_on with | _ u
  obtain ⟨v, c, hv⟩ := u.property.exists_mul_eq_T
  refine ⟨((-c : ℤ) : ShiftClassGroup 𝒜), ?_⟩
  rw [shiftClassToGradingCohomology_mk, EmbeddingLike.apply_eq_iff_eq,
    GradingCohomology.mk_eq_mk_iff]
  exact ⟨v, by rw [hv, coe_shiftCocycle, neg_neg]⟩

/-- *Linearisations of the trivial line bundle on a connected spectrum.* When
$`\operatorname{Spec} A` is connected, the shift class group is isomorphic to the group of
$`\mathbb{G}_m`-linearisations of the trivial line bundle on $`\operatorname{Spec} A` up to
isomorphism, the class of $`d` going to that of the shift $`A(d)`. -/
def shiftClassGroupEquivGradingCohomology :
    ShiftClassGroup 𝒜 ≃+ Additive (GradingCohomology 𝒜) :=
  AddEquiv.ofBijective (shiftClassToGradingCohomology 𝒜)
    ⟨shiftClassToGradingCohomology_injective 𝒜, shiftClassToGradingCohomology_surjective 𝒜⟩

/-- The isomorphism is the class map {name}`shiftClassToGradingCohomology`. -/
@[simp]
theorem shiftClassGroupEquivGradingCohomology_apply (x : ShiftClassGroup 𝒜) :
    shiftClassGroupEquivGradingCohomology 𝒜 x = shiftClassToGradingCohomology 𝒜 x :=
  (rfl)

end Ring

end

end TauCeti.GradedAlgebra
