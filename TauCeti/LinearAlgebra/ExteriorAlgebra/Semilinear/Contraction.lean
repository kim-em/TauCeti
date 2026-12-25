/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear contraction on exterior algebras

For a ring homomorphism $`a` from $`R` to $`R'` between commutative rings and an $`a`-semilinear map
$`\varphi` from $`M` to $`R' \times M'` with scalar component $`\varphi_0` and module component
$`\varphi_1`, the $`a`-semilinear map {forward}`ExteriorAlgebra.semilinearContraction` of
$`\varphi`, from $`\bigwedge_{R} M` to $`\bigwedge_{R'} M'`, maps $`\bigwedge_{R} M` into
$`\bigwedge_{R'} (R' \times M')` via {name}`ExteriorAlgebra.semilinearMap` of $`\varphi`,
contracts from the left with the first projection {name}`LinearMap.fst`, and projects along
{name}`LinearMap.snd` to $`\bigwedge_{R'} M'`. It satisfies the graded Leibniz rule
$`\operatorname{semilinearContraction}(\varphi)(x y) = \operatorname{involute}(\operatorname{semilinearMap}(\operatorname{snd} \circ \varphi)(x)) \cdot \operatorname{semilinearContraction}(\varphi)(y) + \operatorname{semilinearContraction}(\varphi)(x) \cdot \operatorname{semilinearMap}(\operatorname{snd} \circ \varphi)(y)`.

## Main definitions and results

* {forward}`ExteriorAlgebra.semilinearContraction`,
  {forward}`ExteriorAlgebra.semilinearContraction_apply`,
  {forward}`ExteriorAlgebra.semilinearContraction_one`,
  {forward}`ExteriorAlgebra.semilinearContraction_algebraMap`,
  {forward}`ExteriorAlgebra.semilinearContraction_ι`,
  {forward}`ExteriorAlgebra.semilinearContraction_ι_mul`,
  {forward}`ExteriorAlgebra.semilinearContraction_mul`,
  {forward}`ExteriorAlgebra.semilinearContraction_eq_zero_of_fst_eq_zero`,
  {forward}`ExteriorAlgebra.semilinearContraction_inr_comp`,
  {forward}`ExteriorAlgebra.semilinearContraction_inr`,
  {forward}`ExteriorAlgebra.semilinearContraction_map`,
  {forward}`ExteriorAlgebra.semilinearContraction_map_smul`: semilinear contraction on exterior
  algebras, its graded Leibniz rule, vanishing when the scalar component is zero, precomposition
  with {name}`ExteriorAlgebra.map`, and weight-1 scaling equivariance.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), files src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean (the source's
contraction definition, its lemma on the contraction of one, its lemma on the contraction of a
product with a generator, its Leibniz rule for the contraction of a product) and
src/Lib/PadicComparison/HodgeTate/Map.lean (the source's lemma on composing module scaling with
powers of the contraction).
-/

public section

open CliffordAlgebra

universe u₁ u₂ v₁ v₂ v₃

namespace ExteriorAlgebra

section Contraction

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- Contraction attached to a semilinear map {lean}`φ : M →ₛₗ[a] R' × M'`: apply
{lean}`semilinearMap φ` into $`\bigwedge_{R'} (R' \times M')`, contract on the left with
{name}`LinearMap.fst`, and project via {name}`LinearMap.snd` to $`\bigwedge_{R'} M'`. -/
noncomputable def semilinearContraction (φ : M →ₛₗ[a] R' × M') :
    ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M' where
  toFun x :=
    ExteriorAlgebra.map (LinearMap.snd R' R' M')
      (contractLeft (LinearMap.fst R' R' M') (semilinearMap φ x))
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Defining formula for {lean}`semilinearContraction φ`. -/
theorem semilinearContraction_apply (φ : M →ₛₗ[a] R' × M') (x : ExteriorAlgebra R M) :
    semilinearContraction φ x =
      ExteriorAlgebra.map (LinearMap.snd R' R' M')
        (contractLeft (LinearMap.fst R' R' M') (semilinearMap φ x)) := by
  simp [semilinearContraction]

/-- Contraction vanishes on $`1`. -/
@[simp]
theorem semilinearContraction_one (φ : M →ₛₗ[a] R' × M') :
    semilinearContraction φ 1 = 0 := by
  simp [semilinearContraction_apply]

/-- Contraction vanishes on scalars $`\operatorname{algebraMap}(r)`. -/
@[simp]
theorem semilinearContraction_algebraMap (φ : M →ₛₗ[a] R' × M') (r : R) :
    semilinearContraction φ (algebraMap R _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, semilinearContraction_one, smul_zero]

/-- Contraction on a product {lean}`ι R m * x` extracts the scalar component {lean}`(φ m).fst` and
shifts the contraction past {lean}`ι R' (φ m).snd` with a minus sign. -/
@[simp]
theorem semilinearContraction_ι_mul (φ : M →ₛₗ[a] R' × M') (m : M)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.ι R m * x) =
      (φ m).fst • semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x -
        ExteriorAlgebra.ι R' (φ m).snd * semilinearContraction φ x := by
  simp [semilinearContraction_apply, contractLeft_ι_mul]

/-- Contraction on a single generator {lean}`ι R m` extracts the scalar component {lean}`(φ m).fst`.
-/
@[simp]
theorem semilinearContraction_ι (φ : M →ₛₗ[a] R' × M') (m : M) :
    semilinearContraction φ (ExteriorAlgebra.ι R m) = algebraMap R' _ (φ m).fst := by
  simpa [Algebra.algebraMap_eq_smul_one] using semilinearContraction_ι_mul φ m 1

/-- The graded Leibniz rule for {lean}`semilinearContraction φ` along the ring homomorphism
{lean}`semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)`. -/
theorem semilinearContraction_mul (φ : M →ₛₗ[a] R' × M') (x y : ExteriorAlgebra R M) :
    semilinearContraction φ (x * y) =
      involute (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) * semilinearContraction φ y +
        semilinearContraction φ x * semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) y := by
  simp only [semilinearContraction_apply, map_mul, contractLeft_mul, map_add,
    ExteriorAlgebra.map_involute, map_semilinearMap]
  rw [add_comm]

/-- Semilinear contraction vanishes whenever the scalar component {lean}`fun m => (φ m).fst`
vanishes for all $`m`. -/
theorem semilinearContraction_eq_zero_of_fst_eq_zero (φ : M →ₛₗ[a] R' × M')
    (hφ : ∀ m, (φ m).fst = 0) (x : ExteriorAlgebra R M) :
    semilinearContraction φ x = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [hφ m]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [semilinearContraction_mul, hx, hy]

/-- Semilinear contraction along {lean}`LinearMap.inr R' R' M' ∘ₛₗ f` vanishes identically. -/
@[simp]
theorem semilinearContraction_inr_comp (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearContraction (LinearMap.inr R' R' M' ∘ₛₗ f) x = 0 :=
  semilinearContraction_eq_zero_of_fst_eq_zero _ (fun _ ↦ rfl) x

/-- Semilinear contraction along {lean}`LinearMap.inr R R M` ($`m \mapsto (0, m)`) vanishes
identically. -/
@[simp]
theorem semilinearContraction_inr (x : ExteriorAlgebra R M) :
    semilinearContraction (LinearMap.inr R R M) x = 0 :=
  semilinearContraction_eq_zero_of_fst_eq_zero _ (fun _ ↦ rfl) x

/-- Precomposing {lean}`semilinearContraction φ` with {lean}`ExteriorAlgebra.map g` gives
{lean}`semilinearContraction (φ ∘ₛₗ g)`. -/
@[simp]
theorem semilinearContraction_map {M₁ : Type v₃} [AddCommGroup M₁] [Module R M₁]
    (φ : M₁ →ₛₗ[a] R' × M') (g : M →ₗ[R] M₁) (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map g x) =
      semilinearContraction (φ ∘ₛₗ g) x := by
  simp [semilinearContraction_apply]

/-- *Weight-1 scaling equivariance for semilinear exterior contraction.* Precomposing
{lean}`semilinearContraction φ` with the exterior algebra endomorphism induced by
$`m \mapsto r \cdot m` equals postcomposing with
{lean}`a r • (ExteriorAlgebra.map (a r • LinearMap.id : M' →ₗ[R'] M')).toLinearMap`.
-/
theorem semilinearContraction_map_smul (φ : M →ₛₗ[a] R' × M') (r : R)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map (r • LinearMap.id) x) =
      a r • ExteriorAlgebra.map (a r • LinearMap.id) (semilinearContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂, smul_add]
  | mul x y hx hy =>
    simp only [map_mul, semilinearContraction_mul, semilinearMap_map_smul, hx, hy, map_add,
      ExteriorAlgebra.map_involute, smul_add, mul_smul_comm, smul_mul_assoc]

end Contraction

end ExteriorAlgebra
