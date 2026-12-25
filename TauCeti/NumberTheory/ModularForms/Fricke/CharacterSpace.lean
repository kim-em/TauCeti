/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.Involution
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke operator on nebentypus character spaces

The Fricke operator $`W_N` of {module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator` shifts the
diamond label by an inverse, $`W_N \circ \langle d\rangle = \langle d^{-1}\rangle \circ W_N`
({name (full := TauCeti.frickeOperator_diamondOp)}`frickeOperator_diamondOp`). Read on the
nebentypus relation itself, where $`W_N` moves $`g \in \Gamma_0(N)` across it as a matrix with the
inverse label, this is a statement about nebentypus that needs no holomorphy: the slash by $`W_N`
carries the $`\chi`-invariant functions into the $`\chi^{-1}`-invariant ones, so $`W_N` carries
$`M_k(\Gamma_1(N), \chi)` into $`M_k(\Gamma_1(N), \chi^{-1})`. Since $`W_N \circ W_N` is the nonzero
scalar {forward_lean (ns := TauCeti)}`frickeScalar N k`
({name (full := TauCeti.frickeOperator_frickeOperator_apply)}`frickeOperator_frickeOperator_apply`),
that transport is an isomorphism.

## Main definitions

* {forward}`TauCeti.frickeCharRestrict`, {forward}`TauCeti.frickeCharCuspRestrict`: $`W_N`
  restricted to the $`\chi`-nebentypus space, landing in the $`\chi^{-1}`-nebentypus space, on
  modular and on cusp forms.
* {forward}`TauCeti.frickeCharEquiv`, {forward}`TauCeti.frickeCharCuspEquiv`: those restrictions
  bundled as linear isomorphisms
  $`M_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} M_k(\Gamma_1(N), \chi^{-1})` and
  $`S_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} S_k(\Gamma_1(N), \chi^{-1})`, with inverse
  $`(\operatorname{frickeScalar}(N, k))^{-1} \cdot W_N`.

## Main results

* {forward}`TauCeti.slash_frickeGL_mem_functionCharSpace`: the transport for a bare function, the
  slash by $`W_N` maps the $`\chi`-invariant functions of weight $`k` for $`\Gamma_0(N)` into the
  $`\chi^{-1}`-invariant ones. It needs no holomorphy.
* {forward}`TauCeti.frickeOperator_mem_modFormCharSpace`,
  {forward}`TauCeti.frickeOperatorCusp_mem_cuspFormCharSpace`: the transport on forms, $`W_N` maps
  the $`\chi`-nebentypus space into the $`\chi^{-1}`-nebentypus space; these read the function
  statement on the underlying function.

## The inverse character

The target character is mathlib's $`\chi^{-1}`, the inverse in the commutative group
{forward_lean}`(ZMod N)ˣ →* ℂˣ` ({name}`MonoidHom.instCommGroup`), for which
{name}`MonoidHom.inv_apply` gives $`\chi^{-1} d = (\chi d)^{-1}`. The source introduces a named
$`\operatorname{chiConj}(\chi)`, defined as $`\chi` composed with {name}`invMonoidHom` for this;
that is the same monoid hom — $`\chi d^{-1} = (\chi d)^{-1}` is {name}`map_inv` — so no definition
is made here, matching the $`\chi^{-1}` spelling already used in the module docstring of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`.

The round trip $`\chi^{-1-1} = \chi` that a two-sided inverse needs is
{forward}`TauCeti.inv_inv_monoidHom` below. That is mathlib's {name}`inv_inv` mathematically, but
{name}`inv_inv` is stated for {name}`InvolutiveInv` and does not match the
{name}`MonoidHom.instInv` instance path syntactically, so it is proved pointwise instead, where the
inversion happens in $`\mathbb{C}^x`.

## Provenance

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Fricke.lean](https://github.com/CBirkbeck/AINTLIB),
commit [340875adfb2][AINTLIB-340875a], Apache-2.0, Chris Birkbeck).

Three changes from the source. Its named conjugate character is dropped in favour of mathlib's
$`\chi^{-1}`, as above. Its private lemma on the square of the Fricke operator is dropped:
{name (full := TauCeti.frickeOperator_frickeOperator_apply)}`frickeOperator_frickeOperator_apply` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Involution` is that statement, already public. And
the cusp-form halves, which the source does not carry, are included here, since
{forward_lean (ns := TauCeti)}`cuspFormCharSpace` and
{name (full := TauCeti.frickeOperatorCusp_diamondOpCusp)}`frickeOperatorCusp_diamondOpCusp` are both
available and every other result in this Fricke development is stated on modular and on cusp forms
alike.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.

[AINTLIB-340875a]: https://github.com/CBirkbeck/AINTLIB/tree/340875adfb298c189bc2c86e514981c264d7bbbd
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

/-- The character round trip $`\chi^{-1-1} = \chi`, proved pointwise.

This is mathlib's {name}`inv_inv` mathematically, but that lemma is stated for {name}`InvolutiveInv`
and does not match the {name}`MonoidHom.instInv` instance path syntactically, so neither
{tactic}`rw` nor {tactic}`simp` closes the goal with it. Proving it pointwise reduces to
{name}`inv_inv` in $`\mathbb{C}^x`, which is a genuine group. -/
private theorem inv_inv_monoidHom {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) : χ⁻¹⁻¹ = χ := by
  ext d
  simp

variable {N : ℕ} [NeZero N]

/-- *The Fricke slash shifts the nebentypus to its inverse, on functions*: the slash by $`W` carries
a {lean}`χ`-invariant function of weight {lean}`k` for $`\Gamma_0(N)` to a $`\chi^{-1}`-invariant
one.

$`W` moves $`g \in \Gamma_0(N)` across it as {lean}`frickeConjSL g` ({name}`frickeGL_mul_mapGL`),
whose diamond label is the inverse of that of {lean}`g`
({name}`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`). No analytic condition on {lean}`f` is
involved. -/
public theorem slash_frickeGL_mem_functionCharSpace {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) : f ∣[k] frickeGL ℝ N ∈ functionCharSpace k χ⁻¹ := by
  refine (mem_functionCharSpace_iff _ _ _).mpr fun g ↦ ?_
  rw [← SlashAction.slash_mul, frickeGL_mul_mapGL, SlashAction.slash_mul, ← coe_frickeConjGamma0,
    slash_mapGL_eq_smul_of_mem_functionCharSpace hf,
    ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos,
    toHomUnits_gamma0Map_frickeConjGamma0_eq_inv, map_inv, MonoidHom.inv_apply]

/-- *The Fricke operator shifts the nebentypus to its inverse*: it carries $`M_k(\Gamma_1(N), \chi)`
into $`M_k(\Gamma_1(N), \chi^{-1})`. This is {name}`slash_frickeGL_mem_functionCharSpace` read on
the underlying function. -/
public theorem frickeOperator_mem_modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    frickeOperator k f ∈ modFormCharSpace k χ⁻¹ := by
  rw [← coe_mem_functionCharSpace_iff, coe_frickeOperator]
  exact slash_frickeGL_mem_functionCharSpace ((coe_mem_functionCharSpace_iff k χ f).mpr hf)

/-- *The Fricke operator shifts the nebentypus to its inverse, on cusp forms*: it carries
$`S_k(\Gamma_1(N), \chi)` into $`S_k(\Gamma_1(N), \chi^{-1})`. The cusp-form counterpart of
{name}`frickeOperator_mem_modFormCharSpace`. -/
public theorem frickeOperatorCusp_mem_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    frickeOperatorCusp k f ∈ cuspFormCharSpace k χ⁻¹ := by
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, coe_frickeOperatorCusp]
  exact slash_frickeGL_mem_functionCharSpace
    ((coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace k χ f).mpr hf)

/-- *The Fricke operator restricted to a nebentypus space*, as a $`\mathbb{C}`-linear map
from $`M_k(\Gamma_1(N), \chi)` to $`M_k(\Gamma_1(N), \chi^{-1})`.

This is {name}`frickeOperator` cut down by {name}`LinearMap.restrict`. -/
public noncomputable def frickeCharRestrict (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ →ₗ[ℂ] modFormCharSpace k χ⁻¹ :=
  (frickeOperator k).restrict fun _ hf ↦ frickeOperator_mem_modFormCharSpace k χ hf

/-- On underlying modular forms, {name}`frickeCharRestrict` is {name}`frickeOperator`. -/
@[simp]
public theorem coe_frickeCharRestrict_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : modFormCharSpace k χ) :
    ((frickeCharRestrict k χ f : modFormCharSpace k χ⁻¹) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      frickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  -- Naming the restriction as a `def` destroys the `LinearMap.restrict` head symbol, so
  -- `LinearMap.coe_restrict_apply` does not fire as a `simp` lemma; it still applies by name.
  LinearMap.coe_restrict_apply _ _

/-- *The Fricke operator restricted to a nebentypus space of cusp forms*, as a $`\mathbb{C}`-linear
map from $`S_k(\Gamma_1(N), \chi)` to $`S_k(\Gamma_1(N), \chi^{-1})`. The cusp-form counterpart of
{name}`frickeCharRestrict`.
-/
public noncomputable def frickeCharCuspRestrict (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ →ₗ[ℂ] cuspFormCharSpace k χ⁻¹ :=
  (frickeOperatorCusp k).restrict fun _ hf ↦ frickeOperatorCusp_mem_cuspFormCharSpace k χ hf

/-- On underlying cusp forms, {name}`frickeCharCuspRestrict` is {name}`frickeOperatorCusp`. The
cusp-form counterpart of {name}`coe_frickeCharRestrict_apply`, stated for the same reason. -/
@[simp]
public theorem coe_frickeCharCuspRestrict_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : cuspFormCharSpace k χ) :
    ((frickeCharCuspRestrict k χ f : cuspFormCharSpace k χ⁻¹) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      frickeOperatorCusp k (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  LinearMap.coe_restrict_apply _ _

/-- *The Fricke automorphism carries the {lean}`χ`-space onto the $`\chi^{-1}`-space.* The
surjective refinement of {name}`frickeOperator_mem_modFormCharSpace`, which gives only the forward
inclusion. -/
@[simp]
public theorem map_frickeOperatorEquiv_modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    (modFormCharSpace k χ).map (frickeOperatorEquiv (N := N) k : _ →ₗ[ℂ] _) =
      modFormCharSpace k χ⁻¹ := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨f, hf, rfl⟩
    simpa using frickeOperator_mem_modFormCharSpace k χ hf
  -- The reverse inclusion is the same statement read at `χ⁻¹`, via `χ⁻¹⁻¹ = χ` and closure
  -- of the space under the scalar.
  · refine ⟨(frickeOperatorEquiv (N := N) k).symm g, ?_,
      by simp [smul_smul, inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k)]⟩
    have h := frickeOperator_mem_modFormCharSpace k χ⁻¹ hg
    rw [inv_inv_monoidHom] at h
    simpa using Submodule.smul_mem _ ((frickeScalar N k)⁻¹) h

/-- *The Fricke isomorphism between nebentypus spaces*
$`M_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} M_k(\Gamma_1(N), \chi^{-1})`.

The ambient automorphism {name}`frickeOperatorEquiv` restricted to the pair of character spaces it
matches up. -/
public noncomputable def frickeCharEquiv (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ ≃ₗ[ℂ] modFormCharSpace k χ⁻¹ :=
  (frickeOperatorEquiv (N := N) k).ofSubmodules _ _
    (map_frickeOperatorEquiv_modFormCharSpace k χ)

/-- On underlying modular forms, {name}`frickeCharEquiv` is {name}`frickeOperator`. -/
@[simp]
public theorem coe_frickeCharEquiv_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : modFormCharSpace k χ) :
    ((frickeCharEquiv k χ f : modFormCharSpace k χ⁻¹) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      frickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [frickeCharEquiv]

/-- On underlying modular forms, the inverse of {name}`frickeCharEquiv` is
{lean}`(frickeScalar N k)⁻¹ • frickeOperator (N := N) k`. -/
@[simp]
public theorem coe_frickeCharEquiv_symm_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (g : modFormCharSpace k χ⁻¹) :
    (((frickeCharEquiv k χ).symm g : modFormCharSpace k χ) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (frickeScalar N k)⁻¹ • frickeOperator k (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [frickeCharEquiv]

/-- *The Fricke automorphism carries the {lean}`χ`-space of cusp forms onto the $`\chi^{-1}`-space.*
The cusp-form counterpart of {name}`map_frickeOperatorEquiv_modFormCharSpace`. -/
@[simp]
public theorem map_frickeOperatorCuspEquiv_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    (cuspFormCharSpace k χ).map (frickeOperatorCuspEquiv (N := N) k : _ →ₗ[ℂ] _) =
      cuspFormCharSpace k χ⁻¹ := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨f, hf, rfl⟩
    simpa using frickeOperatorCusp_mem_cuspFormCharSpace k χ hf
  · refine ⟨(frickeOperatorCuspEquiv (N := N) k).symm g, ?_,
      by simp [smul_smul, inv_mul_cancel₀ (frickeScalar_ne_zero (N := N) k)]⟩
    have h := frickeOperatorCusp_mem_cuspFormCharSpace k χ⁻¹ hg
    rw [inv_inv_monoidHom] at h
    simpa using Submodule.smul_mem _ ((frickeScalar N k)⁻¹) h

/-- *The Fricke isomorphism between nebentypus spaces of cusp forms*
$`S_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} S_k(\Gamma_1(N), \chi^{-1})`. The cusp-form counterpart
of {name}`frickeCharEquiv`. -/
public noncomputable def frickeCharCuspEquiv (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ ≃ₗ[ℂ] cuspFormCharSpace k χ⁻¹ :=
  (frickeOperatorCuspEquiv (N := N) k).ofSubmodules _ _
    (map_frickeOperatorCuspEquiv_cuspFormCharSpace k χ)

/-- On underlying cusp forms, {name}`frickeCharCuspEquiv` is {name}`frickeOperatorCusp`. -/
@[simp]
public theorem coe_frickeCharCuspEquiv_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : cuspFormCharSpace k χ) :
    ((frickeCharCuspEquiv k χ f : cuspFormCharSpace k χ⁻¹) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      frickeOperatorCusp k (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [frickeCharCuspEquiv]

/-- On underlying cusp forms, the inverse of {name}`frickeCharCuspEquiv` is
{lean}`(frickeScalar N k)⁻¹ • frickeOperatorCusp (N := N) k`. -/
@[simp]
public theorem coe_frickeCharCuspEquiv_symm_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (g : cuspFormCharSpace k χ⁻¹) :
    (((frickeCharCuspEquiv k χ).symm g : cuspFormCharSpace k χ) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (frickeScalar N k)⁻¹ • frickeOperatorCusp k (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [frickeCharCuspEquiv]

end TauCeti
