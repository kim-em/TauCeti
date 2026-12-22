/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Basic

set_option doc.verso true

/-!
# Modules over a skew polynomial ring from semilinear endomorphisms

Let $`\sigma` be an endomorphism of a ring $`R` and let $`R[X; \sigma]` be the skew polynomial ring,
the Ore extension {name}`TauCeti.OreExtension` of $`\sigma` with zero derivation, in which
$`X \cdot a = \sigma(a) \cdot X`. A left $`R[X; \sigma]`-module is the same thing as an
$`R`-module $`N` with a $`\sigma`-semilinear endomorphism $`F`, through which $`X` acts.
This file builds the $`R[X; \sigma]`-module structure from $`F`, on the type synonym
{forward}`TauCeti.OreExtension.SkewModule` of $`F`.

## Main definitions

* {forward}`TauCeti.OreExtension.semilinearEndHom`, applied to $`\sigma` and $`F`: the action of
  $`R[X; \sigma]` on $`N` in which $`X` acts by $`F`, as a ring homomorphism to the additive
  endomorphisms of $`N`.
* {forward}`TauCeti.OreExtension.SkewModule`, applied to $`F`: an $`R`-module $`N`, as an
  $`R[X; \sigma]`-module in which $`X` acts by a $`\sigma`-semilinear map $`F`.
-/

public section

noncomputable section

namespace TauCeti.OreExtension

universe u v

variable {k : Type u} {R : Type v} [CommSemiring k] [Ring R] [Algebra k R] (σ : R →ₐ[k] R)
  {N : Type*} [AddCommGroup N] [Module R N] (F : N →ₛₗ[(σ : R →+* R)] N)

/-- The action of the skew polynomial ring $`R[X; \sigma]` on an {lean}`R`-module {lean}`N` in which
{name}`X` acts by the {lean}`σ`-semilinear map {lean}`F`, as a ring homomorphism to the additive
endomorphisms of {lean}`N`. -/
def semilinearEndHom : OreExtension σ 0 →+* Module.End ℤ N :=
  lift (Module.toModuleEnd ℤ N) F.toAddMonoidHom.toIntLinearMap fun a ↦ LinearMap.ext fun n ↦ by
    simp [SigmaDerivation.coe_zero]

/-- The constants act through the {lean}`R`-module structure. -/
@[simp]
theorem semilinearEndHom_C (a : R) (n : N) : semilinearEndHom σ F (C a) n = a • n := by
  simp [semilinearEndHom]

/-- The variable acts by {lean}`F`. -/
@[simp]
theorem semilinearEndHom_X (n : N) : semilinearEndHom σ F X n = F n := by
  simp [semilinearEndHom]

variable {σ}

/-- A type synonym for an {lean}`R`-module {lean}`N` with a {lean}`σ`-semilinear endomorphism $`F`,
regarded as a left module over the skew polynomial ring $`R[X; \sigma]` in which {name}`X` acts by
$`F` and the constants act through {lean}`R`. -/
@[expose]
def SkewModule (_F : N →ₛₗ[(σ : R →+* R)] N) : Type _ :=
  N

namespace SkewModule

instance : AddCommGroup (SkewModule F) :=
  inferInstanceAs (AddCommGroup N)

instance : Module (OreExtension σ 0) (SkewModule F) :=
  Module.compHom N (semilinearEndHom σ F)

/-- The identification of {lean}`N` with the skew module {lean}`SkewModule F`. -/
def of : N ≃+ SkewModule F :=
  AddEquiv.refl N

/-- $`R[X; \sigma]` acts on {lean}`SkewModule F` through {lean}`semilinearEndHom σ F`. -/
theorem smul_of (p : OreExtension σ 0) (n : N) : p • of F n = of F (semilinearEndHom σ F p n) :=
  (rfl)

/-- The constants act on {lean}`SkewModule F` through the {lean}`R`-module structure of {lean}`N`.
-/
@[simp]
theorem C_smul_of (a : R) (n : N) : (C a : OreExtension σ 0) • of F n = of F (a • n) :=
  congrArg (of F) (semilinearEndHom_C σ F a n)

/-- The variable acts on {lean}`SkewModule F` by {lean}`F`. -/
@[simp]
theorem X_smul_of (n : N) : (X : OreExtension σ 0) • of F n = of F (F n) :=
  congrArg (of F) (semilinearEndHom_X σ F n)

/-- $`X - 1` acts on {lean}`SkewModule F` by $`F - 1`. -/
@[simp]
theorem X_sub_one_smul_of (n : N) : (X - 1 : OreExtension σ 0) • of F n = of F (F n - n) := by
  rw [sub_smul, one_smul, X_smul_of, map_sub]

end SkewModule

end TauCeti.OreExtension
