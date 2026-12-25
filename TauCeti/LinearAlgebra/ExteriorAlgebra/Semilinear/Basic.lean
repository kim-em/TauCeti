/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear functoriality of exterior algebras

For a ring homomorphism $`a : R \to R'` between commutative rings and an $`a`-semilinear map
$`f : M \to M'` between modules, {forward}`ExteriorAlgebra.semilinearMap` $`f` is the induced ring
homomorphism from $`\bigwedge_{R} M` to $`\bigwedge_{R'} M'` extending $`a` on scalars and $`f` on
degree-one generators.

## Main definitions and results

* {forward}`ExteriorAlgebra.ringHom_ext`: specialization of {name}`CliffordAlgebra.ringHom_ext` to
  {name}`ExteriorAlgebra` of $`M` over $`R` in terms of {name}`ExteriorAlgebra.ι`.
* {forward}`ExteriorAlgebra.semilinearMap`, {forward}`ExteriorAlgebra.semilinearMap_algebraMap`,
  {forward}`ExteriorAlgebra.semilinearMap_ι`, {forward}`ExteriorAlgebra.semilinearMap_ιMulti`,
  {forward}`ExteriorAlgebra.semilinearMap_smul`, {forward}`ExteriorAlgebra.semilinearMapLinear`,
  {forward}`ExteriorAlgebra.semilinearMapLinear_apply`,
  {forward}`ExteriorAlgebra.semilinearMap_linearMap`, {forward}`ExteriorAlgebra.semilinearMap_id`,
  {forward}`ExteriorAlgebra.semilinearMap_comp`,
  {forward}`ExteriorAlgebra.semilinearMap_comp_apply`, {forward}`ExteriorAlgebra.map_semilinearMap`,
  {forward}`ExteriorAlgebra.semilinearMap_map`, {forward}`ExteriorAlgebra.semilinearMap_map_smul`,
  {forward}`ExteriorAlgebra.semilinearMap_involute`,
  {forward}`ExteriorAlgebra.algebraMapInv_semilinearMap`: semilinear functoriality of
  {name}`ExteriorAlgebra` and its compatibility with {name}`ExteriorAlgebra.map`, identity,
  composition, grade involution, and {name}`ExteriorAlgebra.algebraMapInv`.
* {forward}`ExteriorAlgebra.semilinearMap_mem_exteriorPower`:
  {forward}`ExteriorAlgebra.semilinearMap` $`f` preserves the exterior degree.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), files src/Lib/Cohomology/Hodge/Site.lean (the source's extensionality lemma
for exterior ring homomorphisms, its induced exterior map, its lemma on generators, its lemma on
scalar multiplication) and src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean (the source's
compatibility lemma of the exterior map with the inverse of the algebra map).
-/

public section

open CliffordAlgebra

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace ExteriorAlgebra

section RingHomExt

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- A ring homomorphism out of an exterior algebra is determined by its values on scalars and on
the degree-one generators {name}`ExteriorAlgebra.ι` applied to $`R` and $`v`. -/
theorem ringHom_ext {S : Type u₃} [Semiring S] {f g : ExteriorAlgebra R M →+* S}
    (h_scalar : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h_gen : ∀ v : M, f (ExteriorAlgebra.ι R v) = g (ExteriorAlgebra.ι R v)) :
    f = g :=
  CliffordAlgebra.ringHom_ext h_scalar h_gen

end RingHomExt

section Semilinear

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- The ring homomorphism {lean}`ExteriorAlgebra R M →+* ExteriorAlgebra R' M'` induced by an
{lean}`a`-semilinear map {lean}`f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMap (f : M →ₛₗ[a] M') :
    ExteriorAlgebra R M →+* ExteriorAlgebra R' M' :=
  -- Under `Algebra.compHom _ a`, `r • y = a r • y` definitionally, so `ι R' ∘ₛₗ f` is `R`-linear.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  (ExteriorAlgebra.lift R
    ⟨⟨(ExteriorAlgebra.ι R' ∘ₛₗ f).toAddHom,
      (ExteriorAlgebra.ι R' ∘ₛₗ f).map_smul'⟩, by simp⟩).toRingHom

/-- {lean}`semilinearMap f` extends {lean}`a` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (f : M →ₛₗ[a] M') (r : R) :
    semilinearMap f (algebraMap R _ r) = algebraMap R' _ (a r) := by
  -- Under `Algebra.compHom _ a`, `algebraMap R _ r` is `a r` embedded into the target.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  exact (ExteriorAlgebra.lift R _).commutes r

/-- {lean}`semilinearMap f` sends a generator {lean}`ι R v` to {lean}`ι R' (f v)`. -/
@[simp]
theorem semilinearMap_ι (f : M →ₛₗ[a] M') (v : M) :
    semilinearMap f (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R' (f v) := by
  simp [semilinearMap]

/-- {lean}`ExteriorAlgebra.semilinearMap f` commutes with {name}`ExteriorAlgebra.ιMulti`. -/
@[simp]
theorem semilinearMap_ιMulti (f : M →ₛₗ[a] M') (n : ℕ) (v : Fin n → M) :
    semilinearMap f (ιMulti R n v) = ιMulti R' n (f ∘ v) := by
  simp only [ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, semilinearMap_ι]

/-- {lean}`semilinearMap f` is {lean}`a`-semilinear on scalar multiplication. -/
@[simp]
theorem semilinearMap_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (r • x) = a r • semilinearMap f x := by
  rw [Algebra.smul_def, map_mul, semilinearMap_algebraMap, ← Algebra.smul_def]

/-- {lean}`semilinearMap f` bundled as an {lean}`a`-semilinear map
{lean}`ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M'`. -/
noncomputable def semilinearMapLinear (f : M →ₛₗ[a] M') :
    ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M' where
  toFun := semilinearMap f
  map_add' := map_add (semilinearMap f)
  map_smul' := semilinearMap_smul f

/-- {lean}`semilinearMapLinear f` acts as {lean}`semilinearMap f`. -/
@[simp]
theorem semilinearMapLinear_apply (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMapLinear f x = semilinearMap f x := by rfl

/-- Composition law for {name}`semilinearMap` on two composable semilinear maps. -/
theorem semilinearMap_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMap (g ∘ₛₗ f) = (semilinearMap g).comp (semilinearMap f) :=
  ringHom_ext
    (fun r ↦ by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b) (σ₁₃ := c)])
    (fun v ↦ by simp)

/-- Applied composition law for {name}`semilinearMap`. -/
theorem semilinearMap_comp_apply {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap (g ∘ₛₗ f) x = semilinearMap g (semilinearMap f x) :=
  DFunLike.congr_fun (semilinearMap_comp g f) x

/-- {lean}`semilinearMap f` commutes with the grade involution {name}`CliffordAlgebra.involute`. -/
@[simp]
theorem semilinearMap_involute (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap f (involute x) = involute (semilinearMap f x) := by
  have h : (semilinearMap f).comp involute.toRingHom =
      involute.toRingHom.comp (semilinearMap f) :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact DFunLike.congr_fun h x

/-- {lean}`semilinearMap f` acts on the scalar (degree-zero) component via {lean}`a`. -/
@[simp]
theorem algebraMapInv_semilinearMap (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (semilinearMap f x) =
      a (ExteriorAlgebra.algebraMapInv x) := by
  have h : (ExteriorAlgebra.algebraMapInv (R := R') (M := M')).toRingHom.comp
        (semilinearMap f) =
      a.comp (ExteriorAlgebra.algebraMapInv (R := R) (M := M)).toRingHom :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [ExteriorAlgebra.algebraMapInv_ι])
  exact DFunLike.congr_fun h x

/-- {lean}`semilinearMap f` preserves the exterior degree: it carries {lean}`⋀[R]^n M` into
{lean}`⋀[R']^n M'`. -/
theorem semilinearMap_mem_exteriorPower (f : M →ₛₗ[a] M') {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : semilinearMap f x ∈ ⋀[R']^n M' := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [semilinearMap_algebraMap, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, semilinearMap_ι, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

end Semilinear

section Linear

variable {R : Type u₁} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- On an {lean}`R`-linear map, {name}`semilinearMap` agrees with Mathlib's
{name}`ExteriorAlgebra.map`. -/
@[simp]
theorem semilinearMap_linearMap (f : M →ₗ[R] M') :
    semilinearMap f = (ExteriorAlgebra.map f).toRingHom :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

end Linear

section LinearComp

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂} {M'' : Type v₃}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R' M''] {a : R →+* R'}

/-- Postcomposing {lean}`semilinearMap f` with {lean}`ExteriorAlgebra.map g` gives
{lean}`semilinearMap (g ∘ₛₗ f)`. -/
@[simp]
theorem map_semilinearMap (g : M' →ₗ[R'] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (semilinearMap f x) = semilinearMap (g ∘ₛₗ f) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply g f x).symm

/-- Precomposing {lean}`semilinearMap f` with {lean}`ExteriorAlgebra.map g` gives
{lean}`semilinearMap (f ∘ₛₗ g)`. -/
@[simp]
theorem semilinearMap_map {M₁ : Type v₃} [AddCommGroup M₁] [Module R M₁]
    (f : M₁ →ₛₗ[a] M') (g : M →ₗ[R] M₁) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map g x) = semilinearMap (f ∘ₛₗ g) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply f g x).symm

/-- For any semilinear map {lean}`f : M →ₛₗ[a] M'`, {lean}`semilinearMap f` intertwines module
scaling {lean}`ExteriorAlgebra.map (r • LinearMap.id : M →ₗ[R] M)` with
{lean}`ExteriorAlgebra.map (a r • LinearMap.id : M' →ₗ[R'] M')`. -/
theorem semilinearMap_map_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map (r • LinearMap.id) x) =
      ExteriorAlgebra.map (a r • LinearMap.id) (semilinearMap f x) := by
  rw [semilinearMap_map, map_semilinearMap]
  congr 2
  ext m
  simp

end LinearComp

section Id

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- The identity linear map induces the identity ring homomorphism on {lean}`ExteriorAlgebra R M`.
-/
theorem semilinearMap_id :
    semilinearMap (LinearMap.id : M →ₗ[R] M) = RingHom.id (ExteriorAlgebra R M) := by
  simp

end Id

end ExteriorAlgebra
