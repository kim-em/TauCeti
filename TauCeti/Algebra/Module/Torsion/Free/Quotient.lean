/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The free quotient of a module

Let $`R` be a principal ideal domain and $`M` an $`R`-module. Suppose that a free module
$`R^{\iota}` of finite rank embeds into $`M` with cokernel of finite exponent: some nonzero
$`r \in R` carries all of $`M` into the image. Then $`M` modulo its torsion is free of rank
$`\#\iota`, that is $`M / \operatorname{torsion}(R, M) \simeq R^{\iota}`. No finiteness of $`M` is
assumed: multiplication by $`r` embeds $`M / \operatorname{torsion}(R, M)` into $`R^{\iota}`, which
already makes it finitely generated.

This is how the rank of a module is computed from an explicit lattice of finite index, for instance
the rank $`[L : \mathbb{Q}_p] + 1` of the $`p`-adic completion of the multiplicative group of a
$`p`-adic field from the logarithm on its deep units.

For a finitely generated module $`M` over a principal ideal domain,
$`M / \operatorname{torsion}(R, M)` is free of finite rank, and two facts let it stand in for $`M`.
Linear maps into a torsion-free module do not see the torsion of $`M`, so they are the linear maps
out of $`M / \operatorname{torsion}(R, M)`; and multiplication by a suitable nonzero divisor $`a` on
$`M` factors through $`M / \operatorname{torsion}(R, M)`, so that over a principal ideal domain $`a`
annihilates the $`\operatorname{Ext}` groups of positive degree out of $`M`. Together with Mathlib's
{name}`dualTensorHom_bijective` for finite free modules, the first gives
$`\operatorname{Hom}(M, R) \otimes N = \operatorname{Hom}(M, N)` for a torsion-free $`N`, even
though $`M` may have torsion.

## Main results

* {forward}`TauCeti.nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range`: if
  $`f : R^{\iota} \to M` is injective and $`r \cdot M \subseteq \operatorname{range}(f)` for some
  $`r \ne 0`, then $`M / \operatorname{torsion}(R, M) \simeq R^{\iota}`.
* {forward}`TauCeti.bijective_lcomp_mkQ_torsion`: linear maps into a torsion-free module are the
  linear maps out of $`M / \operatorname{torsion}(R, M)`.
* {forward}`TauCeti.exists_comp_mkQ_torsion_eq_smul`: for finitely generated $`M` over a Noetherian
  ring, multiplication by some nonzero divisor factors through $`M / \operatorname{torsion}(R, M)`.
* {forward}`TauCeti.dualTensorHom_bijective_of_isTorsionFree`: for finitely generated $`M` over a
  principal ideal domain and torsion-free $`N`, the map
  {name}`dualTensorHom`$`\colon \operatorname{Dual}(R, M) \otimes_R N \to
  \operatorname{Hom}_R(M, N)` is bijective.
-/

public section

namespace TauCeti

open _root_.Submodule

variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Finite ι]

/-- Over a principal ideal domain {lean}`R`, if an injective linear map $`f : R^{\iota} \to M` has
cokernel killed by some nonzero $`r \in R`, then {lean}`M` modulo its torsion is free on {lean}`ι`.
-/
theorem nonempty_quotient_torsion_linearEquiv_of_injective_of_smul_mem_range
    {f : (ι → R) →ₗ[R] M} (hf : Function.Injective f) {r : R} (hr : r ≠ 0)
    (hrf : ∀ x, r • x ∈ LinearMap.range f) :
    Nonempty ((M ⧸ torsion R M) ≃ₗ[R] (ι → R)) := by
  -- `φ x = f⁻¹ (r • x)`; it kills the torsion of `M`, and `φ ∘ f = r • id`.
  let φ : M →ₗ[R] (ι → R) := (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
    (r • LinearMap.id).codRestrict (LinearMap.range f) hrf
  have hφ (x : M) : f (φ x) = r • x := by
    simp [φ]
  have hφf (y : ι → R) : φ (f y) = r • y := hf (by rw [hφ, map_smul])
  have hr0 : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr
  -- `φ` descends to an injection `M ⧸ torsion R M → R^ι`, so that quotient is finite free of
  -- rank at most `#ι`; `f` descends to an injection the other way.
  let h := (torsion R M).liftQ φ φ.torsion_le_ker
  have hh : Function.Injective h := by
    refine (injective_iff_map_eq_zero h).mpr fun q hq ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [liftQ_apply] at hq
      rw [Quotient.mk_eq_zero]
      exact ⟨⟨r, hr0⟩, by rw [Submonoid.smul_def, ← hφ, hq, map_zero]⟩
  have hg : Function.Injective ((torsion R M).mkQ ∘ₗ f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_mkQ, eq_bot_iff,
      ← isTorsionFree_iff_torsion_eq_bot.mp inferInstance]
    exact (Submodule.comap_torsion_of_comp_eq_smul hr0 hφf).le
  have : Module.Finite R (M ⧸ torsion R M) := .of_injective h hh
  exact ⟨LinearEquiv.ofFinrankEq _ _ (le_antisymm (LinearMap.finrank_le_finrank_of_injective hh)
    (LinearMap.finrank_le_finrank_of_injective hg))⟩

section TorsionFreeQuotient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Precomposition with the quotient map {lean}`M → M ⧸ torsion R M` identifies the linear maps out
of {lean}`M ⧸ torsion R M` with the linear maps out of {lean}`M`, when the target {lean}`N` is
torsion-free: a linear map into {lean}`N` vanishes on the torsion of {lean}`M`. -/
theorem bijective_lcomp_mkQ_torsion [Module.IsTorsionFree R N] :
    Function.Bijective ((torsion R M).mkQ.lcomp R N) :=
  ⟨fun _ _ h ↦ linearMap_qext _ h, fun f ↦ ⟨(torsion R M).liftQ f f.torsion_le_ker, by ext; simp⟩⟩

open scoped nonZeroDivisors in
/-- *Multiplication by a nonzero divisor factors through the torsion-free quotient.* For a finitely
generated module {lean}`M` over a Noetherian ring {lean}`R`, some $`a \in R^0` annihilates the
torsion of {lean}`M`, so multiplication by $`a` on {lean}`M` factors through
{lean}`M ⧸ torsion R M`. Over a principal ideal domain that quotient is free
({name}`Module.free_of_finite_type_torsion_free'`), so $`a \cdot id` factors through a free module;
for a finitely generated abelian group, $`a` can be the exponent of its torsion subgroup. -/
theorem exists_comp_mkQ_torsion_eq_smul [IsNoetherianRing R] [Module.Finite R M] :
    ∃ a ∈ R⁰, ∃ g : (M ⧸ torsion R M) →ₗ[R] M, g ∘ₗ (torsion R M).mkQ = a • LinearMap.id := by
  obtain ⟨a, ha, hT⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite (R := R)
    (M := torsion R M) (S := R⁰) torsion_isTorsion
  exact ⟨a, ha, (torsion R M).liftQ (a • LinearMap.id) fun x hx ↦ by simpa using @hT ⟨x, hx⟩,
    by ext; simp⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R N]

open Module in
/-- *{name}`dualTensorHom` for a finitely generated module over a principal ideal domain*: if
{lean}`M` is finitely generated and {lean}`N` is torsion-free,
{lean}`(dualTensorHom R M N : TensorProduct R (Dual R M) N →ₗ[R] M →ₗ[R] N)` is bijective,
although {lean}`M` may have torsion. Neither side sees the torsion of {lean}`M`
({name}`TauCeti.bijective_lcomp_mkQ_torsion`), and
{lean}`M ⧸ torsion R M` is finite free, where Mathlib's {name}`dualTensorHom_bijective` applies. For
instance $`\operatorname{Hom}(A, \mathbb{Z}) \otimes \mathbb{Q} = \operatorname{Hom}(A, \mathbb{Q})`
for a finitely generated abelian group $`A`. -/
theorem dualTensorHom_bijective_of_isTorsionFree : Function.Bijective (dualTensorHom R M N) := by
  have he : Function.Bijective ((torsion R M).mkQ.dualMap.rTensor N) :=
    ((LinearEquiv.ofBijective _ (bijective_lcomp_mkQ_torsion (N := R))).rTensor N).bijective
  refine (Function.Bijective.of_comp_iff _ he).mp ?_
  rw [← LinearMap.coe_comp, dualTensorHom_comp_rTensor_dualMap, LinearMap.coe_comp]
  exact bijective_lcomp_mkQ_torsion.comp dualTensorHom_bijective

end TorsionFreeQuotient

end TauCeti
