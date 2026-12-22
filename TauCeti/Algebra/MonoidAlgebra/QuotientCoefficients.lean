/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Module.CentralScalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoid-algebra actions with quotient coefficients

Let $`S` be a module over the monoid algebra $`R[\Delta]`, and let $`I` be an ideal of $`R` whose
elements annihilate $`S` through the algebra map. The scalar action of $`R` on $`S` then factors
through the quotient $`R / I` (see {name}`TauCeti.quotientScalarIntRingHom`), and the whole
monoid-algebra action lifts along $`R \to R / I`: $`S` carries a module structure over
$`(R / I)[\Delta]`, namely {name}`Module.compHom` $`S` applied to
{forward}`TauCeti.coefficientFieldLiftHom` with arguments R, Δ, S, I and the annihilation hypothesis
hann, whose generators act exactly as the original generators of $`R[\Delta]` do.

The actions are assembled in the endomorphism ring over $`\mathbb{Z}`: recording both the scalar and
the group action as additive endomorphisms puts them in a single ring, where they commute,
without introducing an additional module structure over the base ring on $`S`.

## Main definitions

* {forward}`TauCeti.coefficientFieldLiftHom`: the action of $`(R / I)[\Delta]` on $`S` by additive
  endomorphisms, assembled from the factored scalar action and the group action. The
  lifted module structure on $`S` is {name}`Module.compHom` applied to $`S` of this homomorphism.
* {forward}`TauCeti.monoidAlgebraOfIntMonoidHom`: the group action on a monoid-algebra module, as
  a monoid homomorphism into the additive endomorphism ring.

## Main results

* {forward}`Ideal.coefficientFieldLift_smul_mapRingHom`: under the lifted module structure, the
  action of $`(R / I)[\Delta]` on $`S` agrees with the original action of $`R[\Delta]` along
  {name}`MonoidAlgebra.mapRingHom` applied to the quotient map {name}`Ideal.Quotient.mk`.
-/

public section

namespace TauCeti

/-- The group action on a monoid-algebra module, as a monoid homomorphism into the additive
endomorphism ring. -/
noncomputable def monoidAlgebraOfIntMonoidHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] : Δ →* Module.End ℤ S :=
  (Module.toModuleEnd ℤ S).toMonoidHom.comp (MonoidAlgebra.of R Δ)

@[simp]
theorem monoidAlgebraOfIntMonoidHom_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (m : Δ) (s : S) :
    monoidAlgebraOfIntMonoidHom R Δ S m s = MonoidAlgebra.single m (1 : R) • s := by
  have h : monoidAlgebraOfIntMonoidHom R Δ S m s = MonoidAlgebra.of R Δ m • s := rfl
  rw [h, MonoidAlgebra.of_apply]

end TauCeti

/-- The scalar action of $`R / I` commutes with the group action on {lean}`S`. -/
theorem Ideal.commute_quotientScalarIntRingHom_of {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0)
    (c : R ⧸ I) (m : Δ) :
    Commute (TauCeti.quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann c)
      (TauCeti.monoidAlgebraOfIntMonoidHom R Δ S m) :=
  Ideal.commute_quotientScalarIntRingHom I hann c (MonoidAlgebra.of R Δ m)

namespace TauCeti

/-- The action of the monoid algebra $`(R / I)[\Delta]` on {lean}`S` by additive endomorphisms,
assembled from the factored scalar action of $`R / I` and the action of {lean}`Δ`. -/
noncomputable def coefficientFieldLiftHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    MonoidAlgebra (R ⧸ I) Δ →+* Module.End ℤ S :=
  MonoidAlgebra.liftNCRingHom (quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann)
    (monoidAlgebraOfIntMonoidHom R Δ S) (Ideal.commute_quotientScalarIntRingHom_of I hann)
end TauCeti

@[simp]
theorem Ideal.coefficientFieldLiftHom_single_one_apply {R Δ S : Type*} [CommRing R]
    [Monoid Δ] [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    TauCeti.coefficientFieldLiftHom R Δ S I hann (MonoidAlgebra.single m 1) s =
      MonoidAlgebra.single m (1 : R) • s := by
  unfold TauCeti.coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single,
    map_one (TauCeti.quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann), one_mul]
  exact TauCeti.monoidAlgebraOfIntMonoidHom_apply m s

theorem Ideal.coefficientFieldLiftHom_single_one_mk_apply {R Δ S : Type*} [CommRing R]
    [Monoid Δ] [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    TauCeti.coefficientFieldLiftHom R Δ S I hann
        (MonoidAlgebra.single 1 (Ideal.Quotient.mk I r)) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s := by
  unfold TauCeti.coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single,
    map_one (TauCeti.monoidAlgebraOfIntMonoidHom R Δ S), mul_one]
  exact Ideal.quotientScalarIntRingHom_apply_mk I hann r s

/-- The lifted action of a general monomial {lean}`MonoidAlgebra.single m (Ideal.Quotient.mk I r)`
of $`(R / I)[\Delta]`: the scalar {lean}`r` and the group element {lean}`m` act through their
original actions on {lean}`S`. -/
@[simp]
theorem Ideal.coefficientFieldLiftHom_single_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (r : R)
    (s : S) :
    TauCeti.coefficientFieldLiftHom R Δ S I hann
        (MonoidAlgebra.single m (Ideal.Quotient.mk I r)) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • (MonoidAlgebra.of R Δ m • s) := by
  unfold TauCeti.coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp,
    Ideal.quotientScalarIntRingHom_apply_mk, TauCeti.monoidAlgebraOfIntMonoidHom_apply,
    MonoidAlgebra.of_apply]

/-- Under the lifted module structure, the group elements act as they did originally. -/
@[simp]
theorem Ideal.coefficientFieldLift_single_one_smul {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    letI := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single m (1 : R ⧸ I) • s = MonoidAlgebra.single m (1 : R) • s :=
  Ideal.coefficientFieldLiftHom_single_one_apply I hann m s

/-- Under the lifted module structure, the scalars of $`R / I` act through their lifts to
{lean}`R`. -/
@[simp]
theorem Ideal.coefficientFieldLift_single_mk_smul {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    letI := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) • s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s :=
  Ideal.coefficientFieldLiftHom_single_one_mk_apply I hann r s

/-- Under the lifted module structure, the action of $`(R / I)[\Delta]` on {lean}`S` agrees with the
original action of $`R[\Delta]` along {lean}`MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`: the
lifted action of the image of every $`a : R[\Delta]` is the original action of {lean}`a`. -/
@[simp]
theorem Ideal.coefficientFieldLift_smul_mapRingHom {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0)
    (a : MonoidAlgebra R Δ) (s : S) :
    letI := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
    (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) a • s = a • s := by
  let := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    have h1 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) (MonoidAlgebra.of R Δ m)
        = MonoidAlgebra.single m (1 : R ⧸ I) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]
    rw [h1, Ideal.coefficientFieldLift_single_one_smul, MonoidAlgebra.of_apply]
  | add x y hx hy => rw [map_add, add_smul, add_smul, hx, hy]
  | smul r x hx =>
    have h2 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
        (algebraMap R (MonoidAlgebra R Δ) r)
        = MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) := by
      have h := RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap
        (M := Δ) (Ideal.Quotient.mk I)) r
      simp only [RingHom.comp_apply] at h
      rw [h]
      have h3 := congr_fun (MonoidAlgebra.coe_algebraMap (R := R ⧸ I) (A := R ⧸ I)
        (M := Δ)) (Ideal.Quotient.mk I r)
      simpa only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] using h3
    rw [Algebra.smul_def, map_mul, h2, mul_smul, mul_smul,
      Ideal.coefficientFieldLift_single_mk_smul, hx]

/-- The lift homomorphism, precomposed with the coefficient map
{lean}`MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`, is the original action of $`R[\Delta]` on
{lean}`S` recorded in the endomorphism ring. -/
theorem Ideal.coefficientFieldLiftHom_comp_mapRingHom {R Δ S : Type*} [CommRing R]
    [Monoid Δ] [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    (TauCeti.coefficientFieldLiftHom R Δ S I hann).comp
        (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) = Module.toModuleEnd ℤ S := by
  refine RingHom.ext fun a ↦ DFunLike.ext _ _ fun s ↦ ?_
  exact Ideal.coefficientFieldLift_smul_mapRingHom I hann a s
