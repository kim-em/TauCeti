/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PolynomialLaw.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Ground values and the polynomial law of a linear map

An $`R`-linear map $`u : M \to N` induces the polynomial law
{forward}`LinearMap.toPolynomialLaw` of $`u`, from $`M` to $`N`, whose
component at a commutative $`R`-algebra $`S` is the base change
$`\operatorname{baseChange}_S(u) : S \otimes_R M \to S \otimes_R N`. These are exactly the
polynomial laws which are homogeneous of degree one (see
{module -checked}`TauCeti.RingTheory.PolynomialLaw.Homogeneous`).

## Main declarations

* {forward}`PolynomialLaw.rid_toFun_one_tmul`: a law with values in the base semiring recovers its
  ground values after any scalar extension.
* {forward}`PolynomialLaw.ground_comp`: the ground map of a composite law is the composite of the
  ground maps.
* {forward}`LinearMap.toPolynomialLaw`: the polynomial law induced by a linear map.
* {forward}`LinearMap.toPolynomialLaw_toFun`: its component at an algebra in any universe is the
  base change of the linear map.
* {forward}`LinearMap.ground_toPolynomialLaw`, {forward}`LinearMap.toPolynomialLaw_injective`: the
  ground map of $`\operatorname{toPolynomialLaw}(u)` is $`u`, so a linear map is determined by its
  polynomial law.
* {forward}`LinearMap.toPolynomialLaw_id`, {forward}`LinearMap.toPolynomialLaw_comp`: compatibility
  with identities and composition.
* {forward}`LinearMap.toPolynomialLawₗ`: {forward}`LinearMap.toPolynomialLaw` as an $`R`-linear map.

## References

* N. Roby, _Lois polynômes et lois formelles en théorie des modules_, Ann. Sci. École Norm.
  Sup. (3) 80 (1963), 213-348
-/

public section

noncomputable section

universe u

open TensorProduct

/-- After scalar extension, a scalar-valued polynomial law sends $`1 \otimes x` to the image of its
ground value, under the identification {lean}`S ⊗[R] R ≃ₐ[R] S`. -/
theorem PolynomialLaw.rid_toFun_one_tmul {R : Type u} [CommSemiring R]
    {M S : Type*} [AddCommMonoid M] [Module R M] [CommSemiring S] [Algebra R S]
    (f : M →ₚₗ[R] R) (x : M) :
    Algebra.TensorProduct.rid R R S (f.toFun S (1 ⊗ₜ[R] x)) = algebraMap R S (f.ground x) := by
  rw [← PolynomialLaw.one_tmul_ground, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

/-- The ground map of a composite polynomial law is the composite of the ground maps. -/
@[simp]
theorem PolynomialLaw.ground_comp {R : Type u} [CommSemiring R] {M N P : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) (m : M) : (g.comp f).ground m = g.ground (f.ground m) := by
  rw [ground_apply, ground_apply, one_tmul_ground_apply', comp_toFun', Function.comp_apply]

namespace LinearMap

variable {R : Type u} [CommSemiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The polynomial law {lean}`M →ₚₗ[R] N` induced by an {lean}`R`-linear map {lean}`u`: its
component at a commutative {lean}`R`-algebra $`S` is the base change
$`\operatorname{baseChange}_S(u) : S \otimes_R M \to S \otimes_R N`. -/
def toPolynomialLaw (u : M →ₗ[R] N) : M →ₚₗ[R] N where
  toFun' S _ _ := u.baseChange S
  isCompat' φ := funext fun x ↦ rTensor_baseChange φ x u

/-- The component of {lean}`u.toPolynomialLaw` at an {lean}`R`-algebra in the universe of {lean}`R`
is the base change of {lean}`u`; {forward}`LinearMap.toPolynomialLaw_toFun` extends this to all
universes. -/
theorem toPolynomialLaw_toFun' (u : M →ₗ[R] N) (S : Type u) [CommSemiring S] [Algebra R S] :
    u.toPolynomialLaw.toFun' S = u.baseChange S :=
  (rfl)

/-- The component of {lean}`u.toPolynomialLaw` at an {lean}`R`-algebra in an arbitrary universe is
the base change of {lean}`u`. -/
@[simp]
theorem toPolynomialLaw_toFun (u : M →ₗ[R] N) (S : Type*) [CommSemiring S] [Algebra R S] :
    u.toPolynomialLaw.toFun S = u.baseChange S := by
  ext x
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun, toPolynomialLaw_toFun']
  exact rTensor_baseChange ψ p u

/-- The ground map of the polynomial law of a linear map {lean}`u` is {lean}`u`. -/
@[simp]
theorem ground_toPolynomialLaw (u : M →ₗ[R] N) : u.toPolynomialLaw.ground = u := by
  ext m
  simp [PolynomialLaw.ground_apply]

/-- A linear map is determined by its polynomial law. -/
theorem toPolynomialLaw_injective :
    Function.Injective (toPolynomialLaw : (M →ₗ[R] N) → M →ₚₗ[R] N) := fun u v huv ↦ by
  ext m
  simpa using congr(PolynomialLaw.ground $huv m)

@[simp]
theorem toPolynomialLaw_inj {u v : M →ₗ[R] N} : u.toPolynomialLaw = v.toPolynomialLaw ↔ u = v :=
  toPolynomialLaw_injective.eq_iff

/-- The identity linear map induces the identity polynomial law. -/
@[simp]
theorem toPolynomialLaw_id : (LinearMap.id : M →ₗ[R] M).toPolynomialLaw = PolynomialLaw.id := by
  ext S _ _ x
  simp only [toPolynomialLaw_toFun', PolynomialLaw.id_apply', baseChange_id, LinearMap.id_apply,
    id_eq]

/-- The polynomial law of {lean}`v ∘ₗ u` is the composite of the polynomial laws of {lean}`v` and
{lean}`u`. -/
@[simp]
theorem toPolynomialLaw_comp (v : N →ₗ[R] P) (u : M →ₗ[R] N) :
    (v ∘ₗ u).toPolynomialLaw = v.toPolynomialLaw.comp u.toPolynomialLaw := by
  ext S _ _ x
  simp only [toPolynomialLaw_toFun', PolynomialLaw.comp_toFun', baseChange_comp,
    LinearMap.coe_comp]

@[simp]
theorem toPolynomialLaw_zero : (0 : M →ₗ[R] N).toPolynomialLaw = 0 := by
  ext S _ _ x
  simp

@[simp]
theorem toPolynomialLaw_add (u v : M →ₗ[R] N) :
    (u + v).toPolynomialLaw = u.toPolynomialLaw + v.toPolynomialLaw := by
  ext S _ _ x
  simp [baseChange_add]

@[simp]
theorem toPolynomialLaw_smul (r : R) (u : M →ₗ[R] N) :
    (r • u).toPolynomialLaw = r • u.toPolynomialLaw := by
  ext S _ _ x
  simp [baseChange_smul]

variable (R M N) in
/-- {name}`LinearMap.toPolynomialLaw`, bundled as an {lean}`R`-linear map. -/
def toPolynomialLawₗ : (M →ₗ[R] N) →ₗ[R] M →ₚₗ[R] N where
  toFun := toPolynomialLaw
  map_add' := toPolynomialLaw_add
  map_smul' := toPolynomialLaw_smul

@[simp]
theorem toPolynomialLawₗ_apply (u : M →ₗ[R] N) : toPolynomialLawₗ R M N u = u.toPolynomialLaw :=
  (rfl)

theorem toPolynomialLawₗ_injective : Function.Injective (toPolynomialLawₗ R M N) :=
  toPolynomialLaw_injective

end LinearMap
