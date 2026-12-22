/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear maps and scalars acting through a ring homomorphism

Let $`\sigma \colon R \to S` be a ring homomorphism. A map semilinear along $`\sigma` kills
$`\ker \sigma \cdot P` ({forward}`LinearMap.map_eq_zero_of_mem_ker_smul_top`). When $`R` acts on
$`S`-modules through $`\sigma`, a $`\sigma`-semilinear map into such a module is $`R`-linear
({forward}`LinearMap.toLinearMapOfCompHom`, with inverse
{forward}`LinearMap.toSemilinearMapOfCompHom`), and an $`S`-linear map between such modules
restricts to an $`R`-linear map through Mathlib's {name}`LinearMap.restrictScalars`
({forward}`LinearMap.CompatibleSMul.of_compHom`). In these results the action of $`R` is given by
hypotheses $`a \cdot m = \sigma a \cdot m` rather than by {name}`Module.compHom`, so they also apply
to modules whose $`R`-module structure is already present.

Finally, when $`R` acts on an $`S`-module $`M` through a representation
$`\rho \colon R \to \operatorname{End}_S(M)`, that is under the module structure
{forward_lean}`Module.compHom M ρ`, the element $`a \in R` acts as the $`S`-linear map $`\rho a`
({forward}`DistribSMul.toLinearMap_compHom`).

## Main definitions

* {forward}`LinearMap.toLinearMapOfCompHom`: a $`\sigma`-semilinear map into a module on which $`R`
  acts through $`\sigma`, as an $`R`-linear map.
* {forward}`LinearMap.toSemilinearMapOfCompHom`: the inverse conversion, viewing an $`R`-linear map
  into a module on which $`R` acts through $`\sigma` as a $`\sigma`-semilinear map.
* {forward}`LinearMap.semilinearEquivLinearOfCompHom`: the bundled $`K`-linear equivalence between
  $`\sigma`-semilinear maps from $`P` to $`M` and $`R`-linear maps from $`P` to $`M` for any
  commuting scalar action of $`K`.

## Main results

* {forward}`LinearMap.map_eq_zero_of_mem_ker_smul_top`: a map semilinear along $`\sigma` kills
  $`\ker \sigma \cdot P`.
* {forward}`LinearMap.CompatibleSMul.of_compHom`: $`S`-linear maps between modules on which $`R`
  acts through $`\sigma` commute with the action of $`R`.
* {forward}`LinearMap.map_smul_of_tower_of_map_algebraMap`: a $`\sigma`-semilinear map commutes with
  the scalars of $`F` when $`\sigma` is compatible with the $`F`-algebra structures.
* {forward}`DistribSMul.toLinearMap_compHom`: under the module structure
  {forward_lean}`Module.compHom M ρ` given by a representation
  $`\rho \colon R \to \operatorname{End}_S(M)`, whose action commutes with that of $`S`
  ({name}`SMul.comp.smulCommClass`), $`a \in R` acts as $`\rho a`.
-/

public section

namespace LinearMap

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  {P : Type*} [AddCommMonoid P] [Module R P]
  {M N : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]

/-- A map semilinear along {lean}`σ` kills $`\ker \sigma \cdot P`. -/
theorem map_eq_zero_of_mem_ker_smul_top (h : P →ₛₗ[σ] M) {x : P}
    (hx : x ∈ RingHom.ker σ • (⊤ : Submodule R P)) : h x = 0 :=
  Submodule.smul_induction_on hx (fun r hr n _ ↦ by rw [h.map_smulₛₗ, hr, zero_smul])
    fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]

variable [Module R M] [Module R N]

/-- A map semilinear along {lean}`σ` into a module on which {lean}`R` acts through {lean}`σ`, as an
{lean}`R`-linear map. -/
def toLinearMapOfCompHom (g : P →ₛₗ[σ] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    P →ₗ[R] M where
  toFun := g
  map_add' := g.map_add
  map_smul' a x := by rw [g.map_smulₛₗ, hM, RingHom.id_apply]

@[simp]
theorem coe_toLinearMapOfCompHom (g : P →ₛₗ[σ] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    ⇑(g.toLinearMapOfCompHom hM) = g :=
  (rfl)

/-- An {lean}`R`-linear map into a module on which {lean}`R` acts through {lean}`σ`, as a
{lean}`σ`-semilinear map. -/
def toSemilinearMapOfCompHom (g : P →ₗ[R] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    P →ₛₗ[σ] M where
  toFun := g
  map_add' := g.map_add
  map_smul' a x := by rw [g.map_smul, hM]

@[simp]
theorem coe_toSemilinearMapOfCompHom (g : P →ₗ[R] M) (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    ⇑(g.toSemilinearMapOfCompHom hM) = g :=
  (rfl)

@[simp]
theorem toSemilinearMapOfCompHom_toLinearMapOfCompHom (g : P →ₛₗ[σ] M)
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (g.toLinearMapOfCompHom hM).toSemilinearMapOfCompHom hM = g :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem toLinearMapOfCompHom_toSemilinearMapOfCompHom (g : P →ₗ[R] M)
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (g.toSemilinearMapOfCompHom hM).toLinearMapOfCompHom hM = g :=
  LinearMap.ext fun _ ↦ rfl

/-- When {lean}`R` acts on {lean}`M` through {lean}`σ` and {lean}`K` acts on {lean}`M` commuting
with both {lean}`S` and {lean}`R`, {name}`LinearMap.toLinearMapOfCompHom` and
{name}`LinearMap.toSemilinearMapOfCompHom` form a {lean}`K`-linear equivalence
{lean}`(P →ₛₗ[σ] M) ≃ₗ[K] (P →ₗ[R] M)`. -/
def semilinearEquivLinearOfCompHom (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) :
    (P →ₛₗ[σ] M) ≃ₗ[K] (P →ₗ[R] M) where
  toFun g := g.toLinearMapOfCompHom hM
  invFun g := g.toSemilinearMapOfCompHom hM
  left_inv g := toSemilinearMapOfCompHom_toLinearMapOfCompHom g hM
  right_inv g := toLinearMapOfCompHom_toSemilinearMapOfCompHom g hM
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [coe_toLinearMapOfCompHom]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [coe_toLinearMapOfCompHom]

@[simp]
theorem semilinearEquivLinearOfCompHom_apply (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) (g : P →ₛₗ[σ] M) (x : P) :
    semilinearEquivLinearOfCompHom K hM g x = g x :=
  (rfl)

@[simp]
theorem semilinearEquivLinearOfCompHom_symm_apply (K : Type*) [Semiring K] [Module K M]
    [SMulCommClass S K M] [SMulCommClass R K M]
    (hM : ∀ (a : R) (m : M), a • m = σ a • m) (g : P →ₗ[R] M) (x : P) :
    (semilinearEquivLinearOfCompHom K hM).symm g x = g x :=
  (rfl)

/-- An {lean}`S`-linear map between modules on which {lean}`R` acts through {lean}`σ` commutes with
the action of {lean}`R`, so it restricts to an {lean}`R`-linear map
({name}`LinearMap.restrictScalars`). -/
theorem CompatibleSMul.of_compHom (hM : ∀ (a : R) (m : M), a • m = σ a • m)
    (hN : ∀ (a : R) (n : N), a • n = σ a • n) : CompatibleSMul M N R S :=
  ⟨fun g a m ↦ by rw [hM, hN, g.map_smul]⟩

end LinearMap

namespace LinearMap

variable {F E E₂ M N : Type*} [CommSemiring F] [Semiring E] [Semiring E₂] [Algebra F E]
  [Algebra F E₂] [AddCommMonoid M] [Module E M] [Module F M] [IsScalarTower F E M]
  [AddCommMonoid N] [Module E₂ N] [Module F N] [IsScalarTower F E₂ N] {σ : E →+* E₂}

/-- A {lean}`σ`-semilinear map commutes with the scalars of {lean}`F` when {lean}`σ` is compatible
with the {lean}`F`-algebra structures, for instance when {lean}`σ` is an {lean}`F`-algebra
homomorphism. -/
theorem map_smul_of_tower_of_map_algebraMap (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E₂ a) (a : F) (x : M) :
    f (a • x) = a • f x := by
  rw [← algebraMap_smul E a x, f.map_smulₛₗ, hσ, algebraMap_smul]

end LinearMap

namespace DistribSMul

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module S M]

/-- Under the {lean}`R`-module structure {lean}`Module.compHom M ρ` given by a representation
$`\rho \colon R \to \operatorname{End}_S(M)`, $`a \in R` acts on {lean}`M` as {lean}`ρ a`. -/
theorem toLinearMap_compHom (ρ : R →+* Module.End S M) (a : R) :
    letI := Module.compHom M ρ
    haveI := SMul.comp.smulCommClass (α := M) (β := S) ρ
    DistribSMul.toLinearMap S M a = ρ a :=
  -- `Module.compHom` defines `a • m` as `ρ a m`.
  rfl

end DistribSMul
