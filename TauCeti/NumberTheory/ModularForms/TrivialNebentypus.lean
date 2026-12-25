/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import scripts.DocRoles

set_option doc.verso true

/-!
# The two spellings of $`M_k(\Gamma_0(N))`

There are two ways to say "modular form of level $`N` with trivial nebentypus": as a modular form
for the bare congruence subgroup $`\Gamma_0(N)`, and as an element of the character space
$`M_k(\Gamma_1(N), \chi)` of {module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` for the
trivial character $`\chi = 1`. This file proves the two isomorphic, so that $`M_k(\Gamma_0(N))` can
serve as the default spelling and the character space can be converted to it, for modular forms
({forward}`TauCeti.modFormCharSpaceOneEquiv`) and for cusp forms
({forward}`TauCeti.cuspFormCharSpaceOneEquiv`), both stated for $`N \ne 0`.

Both directions are instances of generic subgroup-change constructions. Restricting a
$`\Gamma_0(N)`-form to $`\Gamma_1(N)` is Mathlib's {name}`ModularForm.restrict` (resp.
{name}`CuspForm.restrict`) and is unconditional, and the resulting form has trivial nebentypus
because the diamond operators are slashes by elements of $`\Gamma_0(N)`. Conversely, a
$`\Gamma_1(N)`-form with trivial nebentypus is $`\Gamma_0(N)`-slash invariant by the nebentypus
criterion
{name (full := TauCeti.mem_modFormCharSpace_iff_nebentypus)}`mem_modFormCharSpace_iff_nebentypus`,
and it is bounded (resp. zero) at every cusp of $`\Gamma_0(N)` because for $`N \ne 0` the groups
$`\Gamma_0(N)` and $`\Gamma_1(N)` are arithmetic, hence share the cusps of
$`\operatorname{SL}(2, \mathbb{Z})` ({name}`Subgroup.IsArithmetic.isCusp_of_isCusp`); this is
{name}`ModularForm.ofSlashInvariant` from {module}`TauCeti.NumberTheory.ModularForms.Basic`. Both
constructions preserve the underlying function $`\mathbb{H} \to \mathbb{C}`, so the resulting
bijections are $`\mathbb{C}`-linear and conversion in either direction costs nothing: see
{forward}`TauCeti.coe_modFormCharSpaceOneEquiv_apply`,
{forward}`TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply`,
{forward}`TauCeti.coe_cuspFormCharSpaceOneEquiv_apply` and
{forward}`TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply` below.

The hypothesis $`N \ne 0` is therefore needed only for that converse direction: the
characterisations of trivial nebentypus and the results about restricting a $`\Gamma_0(N)`-form hold
at every level, while the range equalities and the two equivalences assume an instance
{name}`NeZero` for $`N`.

Note what the isomorphism is _not_: $`M_k(\Gamma_1(N), 1)` is a {name}`Submodule` of
$`M_k(\Gamma_1(N))`, so the statement is that a submodule of the level-$`\Gamma_1(N)` space is
linearly equivalent to another space of forms, not an equality of types.

## Main definitions

* {forward}`TauCeti.modFormCharSpaceOneEquiv`, {forward}`TauCeti.cuspFormCharSpaceOneEquiv`: for
  $`N \ne 0`, the $`\mathbb{C}`-linear equivalences
  $`M_k(\Gamma_1(N), 1) \simeq_{\mathbb{C}} M_k(\Gamma_0(N))` and
  $`S_k(\Gamma_1(N), 1) \simeq_{\mathbb{C}} S_k(\Gamma_0(N))`.
* {forward}`TauCeti.cuspFormTraceGamma0`: for $`N \ne 0`, Mathlib's trace {name}`CuspForm.trace`
  from $`\Gamma_1(N)` to $`\Gamma_0(N)`, as a $`\mathbb{C}`-linear map from $`S_k(\Gamma_1(N))` to
  $`S_k(\Gamma_0(N))`.

## Main results

* {forward}`TauCeti.mem_modFormCharSpace_one_iff`, {forward}`TauCeti.mem_cuspFormCharSpace_one_iff`:
  trivial nebentypus means $`\Gamma_0(N)`-slash invariance.
* {forward}`TauCeti.mem_modFormCharSpace_one_iff_diamondOp`,
  {forward}`TauCeti.mem_cuspFormCharSpace_one_iff_diamondOpCusp`: equivalently, being fixed by every
  diamond operator.
* {forward}`TauCeti.modFormCharSpace_one_eq_range`,
  {forward}`TauCeti.cuspFormCharSpace_one_eq_range`: for $`N \ne 0`, the trivial-nebentypus space is
  the image of the restriction map from level $`\Gamma_0(N)`.
* {forward}`TauCeti.coe_trace_eq_sum_diamondOpCusp`: the trace from $`\Gamma_1(N)` to $`\Gamma_0(N)`
  is the sum of the diamond operators $`\sum_u \langle u \rangle`.
* {forward}`TauCeti.sum_diamondOpCusp_mem_cuspFormCharSpace_one`: a diamond sum along a surjection
  has trivial nebentypus.
* {forward}`TauCeti.cuspFormTraceGamma0_restrict`: tracing a restricted $`\Gamma_0(N)` form
  multiplies it by $`\#(\operatorname{ZMod}(N))^\times`.
* {forward}`TauCeti.cuspFormTraceGamma0_levelRaise`: trace commutes with level raising when the
  lower-level diamond sum comes from a $`\Gamma_0` cusp form.

## References

* Diamond–Shurman, _A first course in modular forms_, §5.1
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ}

/-! ### Trivial nebentypus is $`\Gamma_0(N)`-invariance -/

/-- A modular form for $`\Gamma_1(N)` has trivial nebentypus exactly when it is $`\Gamma_0(N)`-slash
invariant. -/
theorem mem_modFormCharSpace_one_iff (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    f ∈ modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) ↔
      ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), ⇑f ∣[k] γ = ⇑f := by
  rw [mem_modFormCharSpace_iff_nebentypus]
  refine ⟨?_, fun h g ↦ ?_⟩
  · rintro h - ⟨g, hg, rfl⟩
    simpa using h ⟨g, hg⟩
  · simpa using h _ (Subgroup.mem_map_of_mem _ g.property)

/-- A cusp form for $`\Gamma_1(N)` has trivial nebentypus exactly when it is $`\Gamma_0(N)`-slash
invariant. -/
theorem mem_cuspFormCharSpace_one_iff (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    f ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) ↔
      ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), ⇑f ∣[k] γ = ⇑f := by
  rw [mem_cuspFormCharSpace_iff_nebentypus]
  refine ⟨?_, fun h g ↦ ?_⟩
  · rintro h - ⟨g, hg, rfl⟩
    simpa using h ⟨g, hg⟩
  · simpa using h _ (Subgroup.mem_map_of_mem _ g.property)

/-- Trivial nebentypus means being fixed by every diamond operator. -/
theorem mem_modFormCharSpace_one_iff_diamondOp (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    f ∈ modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) ↔ ∀ d : (ZMod N)ˣ, diamondOp k d f = f := by
  simp

/-- Trivial nebentypus means being fixed by every diamond operator. -/
theorem mem_cuspFormCharSpace_one_iff_diamondOpCusp (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    f ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) ↔
      ∀ d : (ZMod N)ˣ, diamondOpCusp k d f = f := by
  simp

/-- Summing the diamond operators of level {lean}`M` along a surjection
{lean}`(ZMod N)ˣ → (ZMod M)ˣ` gives a form of trivial nebentypus. -/
theorem sum_diamondOpCusp_mem_cuspFormCharSpace_one {M : ℕ} [NeZero N]
    {φ : (ZMod N)ˣ →* (ZMod M)ˣ} (hφ : Function.Surjective φ)
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    ∑ u, diamondOpCusp k (φ u) g ∈ cuspFormCharSpace k (1 : (ZMod M)ˣ →* ℂˣ) := by
  rw [mem_cuspFormCharSpace_one_iff_diamondOpCusp]
  intro v
  obtain ⟨w, rfl⟩ := hφ v
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun u ↦ by
    rw [Equiv.coe_mulLeft, map_mul, diamondOpCusp_mul, LinearMap.comp_apply]

/-! ### Restricting a $`\Gamma_0(N)`-form to $`\Gamma_1(N)` -/

/-- Restricted to $`\Gamma_1(N)`, a modular form for $`\Gamma_0(N)` has trivial nebentypus. -/
theorem restrict_mem_modFormCharSpace_one (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    ModularForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈
      modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) :=
  (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
    simpa using f.slash_action_eq' γ hγ

/-- Restricted to $`\Gamma_1(N)`, a cusp form for $`\Gamma_0(N)` has trivial nebentypus. -/
theorem restrict_mem_cuspFormCharSpace_one (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) :=
  (mem_cuspFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
    simpa using f.slash_action_eq' γ hγ

/-- The diamond operators fix the restriction of a $`\Gamma_0(N)`-form: they are slashes by elements
of $`\Gamma_0(N)`, under which such a form is already invariant. -/
theorem diamondOp_restrict (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (d : (ZMod N)ˣ) :
    diamondOp k d (ModularForm.restrict (Gamma1_map_le_Gamma0_map N) f) =
      ModularForm.restrict (Gamma1_map_le_Gamma0_map N) f :=
  (mem_modFormCharSpace_one_iff_diamondOp _).mp (restrict_mem_modFormCharSpace_one f) d

/-- The diamond operators fix the restriction of a $`\Gamma_0(N)`-cusp form. -/
theorem diamondOpCusp_restrict (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (d : (ZMod N)ˣ) :
    diamondOpCusp k d (CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f) =
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f :=
  (mem_cuspFormCharSpace_one_iff_diamondOpCusp _).mp (restrict_mem_cuspFormCharSpace_one f) d

/-- The trivial-nebentypus space is exactly the image of $`M_k(\Gamma_0(N))` under restriction. -/
theorem modFormCharSpace_one_eq_range [NeZero N] :
    modFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) =
      LinearMap.range (ModularForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)) :=
  Submodule.ext fun f ↦
    (mem_modFormCharSpace_one_iff f).trans
      (ModularForm.mem_range_restrictₗ_iff _ Subgroup.IsArithmetic.isCusp_of_isCusp f).symm

/-- The trivial-nebentypus space is exactly the image of $`S_k(\Gamma_0(N))` under restriction. -/
theorem cuspFormCharSpace_one_eq_range [NeZero N] :
    cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) =
      LinearMap.range (CuspForm.restrictₗ k ℂ (Gamma1_map_le_Gamma0_map N)) :=
  Submodule.ext fun f ↦
    (mem_cuspFormCharSpace_one_iff f).trans
      (CuspForm.mem_range_restrictₗ_iff _ Subgroup.IsArithmetic.isCusp_of_isCusp f).symm

/-! ### The isomorphisms

The two equivalences are deliberately not {attr}`@[expose]`, so the lemmas recording that they
preserve the underlying function ({forward}`TauCeti.coe_modFormCharSpaceOneEquiv_apply`,
{forward}`TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply`,
{forward}`TauCeti.coe_cuspFormCharSpaceOneEquiv_apply` and
{forward}`TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply`) are written {lean}`(rfl)` rather than
{name}`rfl`: the
parentheses opt out of exporting the definitional equality, which those lemmas themselves replace
downstream.
-/

/-- *The two spellings of $`M_k(\Gamma_0(N))` agree*: the trivial-nebentypus character space
$`M_k(\Gamma_1(N), 1)` is $`\mathbb{C}`-linearly isomorphic to the space $`M_k(\Gamma_0(N))` of
modular forms for the bare congruence subgroup $`\Gamma_0(N)`, by an isomorphism preserving the
underlying function on $`\mathbb{H}` ({forward}`coe_modFormCharSpaceOneEquiv_apply`). -/
noncomputable def modFormCharSpaceOneEquiv (N : ℕ) [NeZero N] (k : ℤ) :
    modFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) ≃ₗ[ℂ]
      ModularForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun f := ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ((mem_modFormCharSpace_one_iff _).mp f.property)
  map_add' _ _ := ModularForm.ext fun _ ↦ by simp
  map_smul' _ _ := ModularForm.ext fun _ ↦ by simp
  invFun f := ⟨ModularForm.restrict (Gamma1_map_le_Gamma0_map N) f,
    restrict_mem_modFormCharSpace_one f⟩
  left_inv _ := Subtype.ext (ModularForm.ext fun _ ↦ by simp)
  right_inv _ := ModularForm.ext fun _ ↦ by simp

/-- {name}`modFormCharSpaceOneEquiv` does not change the underlying function on $`\mathbb{H}`: a
trivial-nebentypus form is converted to a $`\Gamma_0(N)`-form by re-reading it, not by transporting
it. -/
@[simp]
theorem coe_modFormCharSpaceOneEquiv_apply [NeZero N]
    (f : modFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)) :
    ⇑(modFormCharSpaceOneEquiv N k f) = ⇑(f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ModularForm.coe_ofSlashInvariant _ _ _

/-- The inverse of {name}`modFormCharSpaceOneEquiv` is the restriction {name}`ModularForm.restrict`
of a $`\Gamma_0(N)`-form to $`\Gamma_1(N)`; in particular it too preserves the underlying function
on $`\mathbb{H}`. -/
@[simp]
theorem coe_modFormCharSpaceOneEquiv_symm_apply [NeZero N]
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (((modFormCharSpaceOneEquiv N k).symm f : modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :
      ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      ModularForm.restrict (Gamma1_map_le_Gamma0_map N) f :=
  (rfl)

/-- *The two spellings of $`S_k(\Gamma_0(N))` agree*: the cusp-form analogue of
{name}`modFormCharSpaceOneEquiv`. -/
noncomputable def cuspFormCharSpaceOneEquiv (N : ℕ) [NeZero N] (k : ℤ) :
    cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) ≃ₗ[ℂ]
      CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun f := CuspForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ((mem_cuspFormCharSpace_one_iff _).mp f.property)
  map_add' _ _ := CuspForm.ext fun _ ↦ by simp
  map_smul' _ _ := CuspForm.ext fun _ ↦ by simp
  invFun f :=
    ⟨CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f, restrict_mem_cuspFormCharSpace_one f⟩
  left_inv _ := Subtype.ext (CuspForm.ext fun _ ↦ by simp)
  right_inv _ := CuspForm.ext fun _ ↦ by simp

/-- {name}`cuspFormCharSpaceOneEquiv` does not change the underlying function on $`\mathbb{H}`: a
trivial-nebentypus cusp form is converted to a $`\Gamma_0(N)`-cusp form by re-reading it, not by
transporting it. -/
@[simp]
theorem coe_cuspFormCharSpaceOneEquiv_apply [NeZero N]
    (f : cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)) :
    ⇑(cuspFormCharSpaceOneEquiv N k f) = ⇑(f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  CuspForm.coe_ofSlashInvariant _ _ _

/-- The inverse of {name}`cuspFormCharSpaceOneEquiv` is the restriction {name}`CuspForm.restrict` of
a $`\Gamma_0(N)`-cusp form to $`\Gamma_1(N)`; in particular it too preserves the underlying function
on $`\mathbb{H}`. -/
@[simp]
theorem coe_cuspFormCharSpaceOneEquiv_symm_apply [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (((cuspFormCharSpaceOneEquiv N k).symm f : cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f :=
  (rfl)

/-! ### The trace from $`\Gamma_1(N)` to $`\Gamma_0(N)` is the diamond sum -/

section Trace

/-- A representative in {lean}`(Gamma0 N).map (mapGL ℝ)`, pulled back to $`\Gamma_0(N)` and mapped
forward again, is itself. -/
private lemma mapGL_equivMapOfInjective_symm (y : (Gamma0 N).map (mapGL ℝ)) :
    mapGL ℝ (((Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ) mapGL_injective).symm y :
      Gamma0 N) : SL(2, ℤ)) = y := by
  rw [← Subgroup.coe_equivMapOfInjective_apply (Gamma0 N) (mapGL ℝ) mapGL_injective,
    MulEquiv.apply_symm_apply]

/-- The cosets of $`\Gamma_1(N)` in $`\Gamma_0(N)` are indexed by {name}`Gamma0Map` and hence by the
diamond operators. -/
private noncomputable def cosetDiamondEquiv (N : ℕ) :
    (Gamma0 N).map (mapGL ℝ) ⧸
      ((Gamma1 N).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ)) ≃ (ZMod N)ˣ := by
  let e := Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ) mapGL_injective
  let G := (Gamma1 N).map (mapGL ℝ)
  let H := (Gamma0 N).map (mapGL ℝ)
  have key (y : H) : (y : GL (Fin 2) ℝ) ∈ G ↔
      (e.symm y) ∈ (Gamma0Map N).toHomUnits.ker := by
    rw [← mapGL_equivMapOfInjective_symm y, Subgroup.mem_map_iff_mem mapGL_injective,
      MonoidHom.mem_ker, mem_Gamma1_iff]
    simp [Gamma0Map_apply, MonoidHom.coe_toHomUnits, Units.ext_iff, e]
  let E : H ⧸ G.subgroupOf H ≃ (Gamma0 N) ⧸ (Gamma0Map N).toHomUnits.ker :=
    Quotient.congr e.symm.toEquiv (by
      intro x y
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
        Subgroup.mem_subgroupOf, key]
      simp)
  exact E.trans (QuotientGroup.quotientKerEquivOfSurjective
    (Gamma0Map N).toHomUnits Gamma0Map_toHomUnits_surjective).toEquiv

private lemma cosetDiamondEquiv_mk (N : ℕ) (g : Gamma0 N) :
    cosetDiamondEquiv N
      (QuotientGroup.mk (Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ)
        mapGL_injective g)) = (Gamma0Map N).toHomUnits g := by
  unfold cosetDiamondEquiv
  dsimp only [Equiv.trans_apply]
  rw [Quotient.congr_mk]
  simp [QuotientGroup.quotientKerEquivOfSurjective]

/-- {name}`cosetDiamondEquiv` sends a coset to the diamond index of its chosen representative. -/
private lemma cosetDiamondEquiv_apply (N : ℕ)
    (q : (Gamma0 N).map (mapGL ℝ) ⧸
      ((Gamma1 N).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ))) :
    cosetDiamondEquiv N q = (Gamma0Map N).toHomUnits
      ((Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ) mapGL_injective).symm q.out) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q,
    ← (Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ) mapGL_injective).apply_symm_apply q.out]
  exact cosetDiamondEquiv_mk N _

/-- *Mathlib's cusp-form trace from $`\Gamma_1(N)` to $`\Gamma_0(N)` is the diamond sum*
$`\sum_u \langle u \rangle F`.
-/
theorem coe_trace_eq_sum_diamondOpCusp [NeZero N] (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.trace ((Gamma0 N).map (mapGL ℝ)) F) =
      ⇑(∑ u : (ZMod N)ˣ, diamondOpCusp k u F) := by
  let qFintype : Fintype (((Gamma0 N).map (mapGL ℝ)) ⧸
      ((Gamma1 N).map (mapGL ℝ)).subgroupOf ((Gamma0 N).map (mapGL ℝ))) :=
    Fintype.ofFinite _
  -- the trace slashes by the inverse of each representative, hence the `Equiv.inv`
  let E := (cosetDiamondEquiv N).trans (Equiv.inv (ZMod N)ˣ)
  funext τ
  rw [CuspForm.coe_trace]
  simp only [Finset.sum_apply]
  have hsum : (∑ u : (ZMod N)ˣ, diamondOpCusp k u F) τ =
      ∑ u : (ZMod N)ˣ, (diamondOpCusp k u F) τ := by simp
  rw [hsum]
  apply @Fintype.sum_equiv _ _ _ qFintype inferInstance _ E
  intro q
  let g : Gamma0 N := (Subgroup.equivMapOfInjective (Gamma0 N) (mapGL ℝ) mapGL_injective).symm q.out
  have hg : (Gamma0Map N).toHomUnits g⁻¹ = E q := by
    rw [Equiv.trans_apply, Equiv.inv_apply, cosetDiamondEquiv_apply, map_inv]
  conv_lhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk, coe_diamondOpCusp k (E q) g⁻¹ hg F]
  simpa only [Subgroup.coe_inv, map_inv] using
    congrArg (fun x : GL (Fin 2) ℝ ↦ (⇑F ∣[k] x⁻¹) τ) (mapGL_equivMapOfInjective_symm q.out).symm

variable (N k) in
/-- *The trace from $`\Gamma_1(N)` to $`\Gamma_0(N)`*, Mathlib's {name}`CuspForm.trace`, as a
$`\mathbb{C}`-linear map. By {name}`coe_trace_eq_sum_diamondOpCusp` it is the diamond sum
$`F \mapsto \sum_u \langle u \rangle F`. -/
noncomputable def cuspFormTraceGamma0 [NeZero N] :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun F := CuspForm.trace ((Gamma0 N).map (mapGL ℝ)) F
  map_add' F G := by
    apply DFunLike.coe_injective
    simp only [FunLike.coe_add]
    rw [coe_trace_eq_sum_diamondOpCusp (F + G), coe_trace_eq_sum_diamondOpCusp F,
      coe_trace_eq_sum_diamondOpCusp G]
    simp only [map_add]
    rw [Finset.sum_add_distrib]
    rfl
  map_smul' c F := by
    apply DFunLike.coe_injective
    simp only [FunLike.coe_smul]
    rw [coe_trace_eq_sum_diamondOpCusp (c • F), coe_trace_eq_sum_diamondOpCusp F]
    simp only [map_smul]
    rw [← Finset.smul_sum]
    rfl

/-- {name}`cuspFormTraceGamma0` is Mathlib's {name}`CuspForm.trace`. -/
theorem cuspFormTraceGamma0_apply [NeZero N] (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    cuspFormTraceGamma0 N k F = CuspForm.trace ((Gamma0 N).map (mapGL ℝ)) F :=
  (rfl)

/-- Tracing the restriction of a $`\Gamma_0(N)` cusp form multiplies it by the index
$`\#(\operatorname{ZMod}(N))^\times`. -/
@[simp]
theorem cuspFormTraceGamma0_restrict [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    cuspFormTraceGamma0 N k (CuspForm.restrict (Gamma1_map_le_Gamma0_map N) f) =
      (Fintype.card (ZMod N)ˣ : ℂ) • f := by
  apply DFunLike.coe_injective
  ext τ
  rw [cuspFormTraceGamma0_apply, coe_trace_eq_sum_diamondOpCusp]
  simp [diamondOpCusp_restrict]

/-- Tracing a level-raised cusp form commutes with level raising when the diamond sum at the
lower level is the restriction of a $`\Gamma_0(M)` cusp form. -/
theorem cuspFormTraceGamma0_levelRaise {M d : ℕ} [NeZero N] [NeZero d]
    (hMN : M ∣ N) (hdvd : d * M ∣ N)
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)
    (g₀ : CuspForm ((Gamma0 M).map (mapGL ℝ)) k)
    (hsum : CuspForm.restrict (Gamma1_map_le_Gamma0_map M) g₀ =
      ∑ u : (ZMod N)ˣ, diamondOpCusp k (ZMod.unitsMap hMN u) g) :
    cuspFormTraceGamma0 N k
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g) =
      CuspForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd hdvd) g₀ := by
  apply DFunLike.coe_injective
  rw [cuspFormTraceGamma0_apply, coe_trace_eq_sum_diamondOpCusp]
  simp_rw [CuspForm.diamondOpCusp_levelRaise hdvd, ← CuspForm.levelRaiseₗ_apply, ← map_sum,
    CuspForm.levelRaiseₗ_apply, ← hsum]
  ext τ
  simp

end Trace

end TauCeti
