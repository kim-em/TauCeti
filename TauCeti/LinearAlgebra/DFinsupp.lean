/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear sums of dependent finitely supported functions

Mathlib's {name}`DFinsupp.lsum` sums a family of $`R`-linear maps $`M(i) \to_{R} N` into an
$`R`-linear map $`(\Pi_{0}\, i, M(i)) \to_{R} N`. This file provides the semilinear version
{forward}`DFinsupp.lsumₛₗ`, the {name}`DFinsupp` analogue of the semilinear {name}`Finsupp.lsum`: a
family of $`\sigma`-semilinear maps from $`M(i)` to $`N` sums to a $`\sigma`-semilinear map from
$`\Pi_{0}\, i, M(i)` to $`N`.

## Main definitions

* {forward}`DFinsupp.lsumₛₗ`: the semilinear sum, an $`S`-linear equivalence
  $`(\forall i,\ M(i) \to_{\sigma} N) \simeq_{S} ((\Pi_{0}\, i, M(i)) \to_{\sigma} N)` between
  families of $`\sigma`-semilinear maps and $`\sigma`-semilinear maps.

## Main results

* {forward}`DFinsupp.lsumₛₗ_single`: on {name}`DFinsupp.single` of $`i` and $`x`, the sum is
  $`F(i, x)`.
* {forward}`DFinsupp.lsumₛₗ_comp_lsingle`: precomposed with {name}`DFinsupp.lsingle` at $`i`, the
  sum is $`F(i)`.
-/

public section

namespace DFinsupp

variable {ι R R₂ S N : Type*} {M : ι → Type*} [DecidableEq ι] [Semiring R] [Semiring R₂]
  {σ : R →+* R₂} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N]
  [Module R₂ N]

/-- The semilinear version of {name}`DFinsupp.lsum`: a family of {lean}`σ`-semilinear maps from
$`M(i)` to $`N` sums to the {lean}`σ`-semilinear map {lean}`(Π₀ i, M i) →ₛₗ[σ] N` sending $`f` to
$`\sum_i F(i, f(i))`. This is the {name}`DFinsupp` version of the semilinear {name}`Finsupp.lsum`.

See note \[bundled maps over different rings\] for why separate {lean}`R₂` and {lean}`S` semirings
are used. -/
def lsumₛₗ (S : Type*) [Semiring S] [Module S N] [SMulCommClass R₂ S N] :
    (∀ i, M i →ₛₗ[σ] N) ≃ₗ[S] (Π₀ i, M i) →ₛₗ[σ] N where
  toFun F :=
    { toFun := sumAddHom fun i => (F i).toAddMonoidHom
      map_add' := map_add _
      map_smul' := fun c f => by
        induction f using DFinsupp.induction with
        | h0 => simp
        | ha i y f _ _ ih =>
          rw [smul_add, map_add, map_add, smul_add, ih, ← single_smul, sumAddHom_single,
            sumAddHom_single]
          exact congrArg (· + _) ((F i).map_smulₛₗ c y) }
  invFun F i := F.comp (lsingle i)
  left_inv F := by
    ext
    simp
  right_inv F := by
    refine LinearMap.toAddMonoidHom_injective (DFinsupp.addHom_ext fun i x => ?_)
    simp
  map_add' F G := by
    refine LinearMap.toAddMonoidHom_injective (DFinsupp.addHom_ext fun i x => ?_)
    simp
  map_smul' c F := by
    refine LinearMap.toAddMonoidHom_injective (DFinsupp.addHom_ext fun i x => ?_)
    simp

variable (S : Type*) [Semiring S] [Module S N] [SMulCommClass R₂ S N]

theorem lsumₛₗ_apply (F : ∀ i, M i →ₛₗ[σ] N) (f : Π₀ i, M i) :
    lsumₛₗ S F f = sumAddHom (fun i => (F i).toAddMonoidHom) f :=
  (rfl)

/-- On {lean}`DFinsupp.single i x`, the semilinear sum {lean}`DFinsupp.lsumₛₗ S F` is {lean}`F i x`.
-/
@[simp]
theorem lsumₛₗ_single (F : ∀ i, M i →ₛₗ[σ] N) (i : ι) (x : M i) :
    lsumₛₗ S F (single i x) = F i x :=
  sumAddHom_single (fun i => (F i).toAddMonoidHom) i x

/-- Precomposed with {name}`DFinsupp.lsingle` at $`i`, the semilinear sum
{lean}`DFinsupp.lsumₛₗ S F` is {lean}`F i`. -/
@[simp]
theorem lsumₛₗ_comp_lsingle (F : ∀ i, M i →ₛₗ[σ] N) (i : ι) :
    lsumₛₗ S F ∘ₛₗ lsingle (R := R) i = F i :=
  LinearMap.ext (lsumₛₗ_single S F i)

/-- The inverse of {name}`DFinsupp.lsumₛₗ` applied to $`S` restricts a semilinear map to each
summand. -/
@[simp]
theorem lsumₛₗ_symm_apply (F : (Π₀ i, M i) →ₛₗ[σ] N) (i : ι) :
    (lsumₛₗ S).symm F i = F ∘ₛₗ lsingle i :=
  (rfl)

end DFinsupp
