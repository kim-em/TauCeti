/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Int.Finite
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar
import TauCeti.RepresentationTheory.GaloisDescent.Coordinatewise
import scripts.DocRoles

set_option doc.verso true


/-!
# Cusp forms whose diamond translates have integral expansions at $`\infty`

For a subring $`R \subseteq \mathbb{C}`, the cusp forms $`f` on $`\Gamma_1(N)` such that every
diamond translate $`\langle d\rangle f` has its $`q`-expansion at $`\infty` in $`R` form a
$`\mathbb{Z}`-submodule {forward_lean}`TauCeti.CuspForm.diamondIntegral R N k` of
$`S_k(\Gamma_1(N))`. For $`R = \mathbb{Z}` these are the forms of Deligne–Serre's Proposition 2.7:
once they span $`S_k(\Gamma_1(N))` over $`\mathbb{C}` they form a Hecke-stable lattice, the integral
structure that makes the Hecke eigenvalues of a weight-one newform algebraic integers. The condition
involves only expansions at $`\infty`, so it applies to cusp forms with rational $`q`-expansion
without any knowledge of their expansions at the other cusps.

For {forward_lean (ns := TauCeti.CuspForm)}`f ∈ diamondIntegral R N k`, a multiple $`c \cdot f` lies
in {forward_lean (ns := TauCeti.CuspForm)}`diamondIntegral R N k` exactly when $`c \in R`, provided
the coefficients of all diamond translates of $`f` span $`1` over $`R`.

The submodule is stable under the diamond operators by construction, and under $`T_p` at every prime
$`p` in weight $`k \ge 1`. The recurrence
$`a_m(T_p f) = a_{pm}(f) + p^{k-1} a_{m/p}(\langle p\rangle f)`
({name}`HeckeRing.GL2.qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime`) reads
the expansion of $`T_p f` off those of $`f` and $`\langle p\rangle f`, and $`T_p` commutes with the
diamond operators. When $`p \mid N` the diamond term is absent, so this includes the operator
$`U_p`.

When $`R` is a finitely generated abelian group, the submodule is finite and free over
$`\mathbb{Z}`: by the Sturm bound, a cusp form is determined by finitely many coefficients at
$`\infty`. It contains the cusp forms integral at every cusp
({name}`TauCeti.ModularForm.integralAtCusps`).

Its complex span is governed by the rational forms: the $`\mathbb{C}`-span of the forms with
integral diamond translates equals the $`\mathbb{C}`-span of the forms with rational diamond
translates ({forward}`TauCeti.CuspForm.span_diamondIntegral_int_eq_span_diamondIntegral_rat`). This
is the bounded-denominator step of Deligne–Serre, Remarque 2.8: by
{name}`CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast`, each of the finitely many diamond
translates of a rational form has its denominators cleared by one integer. The rational forms span
$`S_k(\Gamma_1(N))` ({forward}`TauCeti.CuspForm.span_diamondIntegral_rat_eq_top`): every
automorphism of $`\mathbb{C}`, applied to the coefficients of all diamond translates of a cusp form,
gives those of another cusp form ({name}`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`), and a
finite-dimensional space of functions stable under all automorphisms of $`\mathbb{C}` is spanned by
its rational-valued members ({name}`LinearMap.span_setOf_apply_mem_range_algebraMap_eq_top`). So
{name}`TauCeti.CuspForm.diamondIntegral` for ℤ (the range of {name}`Int.castRingHom` in
$`\mathbb{C}`), level $`N` and weight $`k` spans $`S_k(\Gamma_1(N))` over $`\mathbb{C}`
({forward}`TauCeti.CuspForm.span_diamondIntegral_int_eq_top`): it is a finite free lattice in
$`S_k(\Gamma_1(N))`, stable under the diamond operators and, in weight $`k \ge 1`, under the Hecke
operators $`T_p`.

## Main definitions

* {forward_lean}`TauCeti.CuspForm.diamondIntegral R N k`: the cusp forms on $`\Gamma_1(N)` all of
  whose diamond translates have $`q`-expansion coefficients at $`\infty` in $`R`.

## Main results

* {forward}`TauCeti.CuspForm.mem_diamondIntegral_iff_of_mem_cuspFormCharSpace`: for a form whose
  ordinary coefficients span one, test those coefficients and the values of the character.
* {forward}`TauCeti.CuspForm.diamondOpCusp_mem_diamondIntegral`,
  {forward}`TauCeti.CuspForm.diamondOpCuspNat_mem_diamondIntegral`: stability under the diamond
  operators.
* {forward}`TauCeti.CuspForm.heckeTCuspNat_mem_diamondIntegral`: stability under $`T_p` at every
  prime, in weight $`k \ge 1`.
* {forward}`TauCeti.CuspForm.instFiniteDiamondIntegral`,
  {forward}`TauCeti.CuspForm.instFreeDiamondIntegral`: when $`R` is a finitely generated abelian
  group, a finite free $`\mathbb{Z}`-module.
* {forward}`TauCeti.CuspForm.mem_diamondIntegral_of_mem_integralAtCusps`: forms integral at every
  cusp lie in it.
* {forward}`TauCeti.CuspForm.span_diamondIntegral_int_eq_span_diamondIntegral_rat`: the forms with
  integral diamond translates and those with rational diamond translates have the same
  $`\mathbb{C}`-span.
* {forward}`TauCeti.CuspForm.span_diamondIntegral_rat_eq_top`,
  {forward}`TauCeti.CuspForm.span_diamondIntegral_int_eq_top`: the forms with rational, respectively
  integral, diamond translates span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`.

## References

* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Proposition 2.7 and Remarque 2.8.
* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press, 1971, §6.2, for the action of $`\operatorname{Aut}(\mathbb{C})` on modular forms
  through their $`q`-expansions.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm HeckeRing.GL2 UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.CuspForm

variable (R : Subring ℂ) (N : ℕ) (k : ℤ)

/-- The cusp forms on $`\Gamma_1(N)` of weight {lean}`k` all of whose diamond translates
$`\langle d\rangle f` have their $`q`-expansion coefficients at $`\infty` in the subring {lean}`R`
of $`\mathbb{C}`, as a $`\mathbb{Z}`-submodule of $`S_k(\Gamma_1(N))`. -/
noncomputable def diamondIntegral : Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  carrier := {f | ∀ (d : (ZMod N)ˣ) (n : ℕ), (qExpansion 1 (diamondOpCusp k d f)).coeff n ∈ R}
  add_mem' {f g} hf hg d n := by
    have h := CuspForm.qExpansionCoeffₗ_apply (k := k) one_pos
      (one_mem_strictPeriods_Gamma1_map N) n
    rw [← h, map_add, map_add, h, h]
    exact R.add_mem (hf d n) (hg d n)
  zero_mem' d n := by
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_zero,
      map_zero]
    exact R.zero_mem
  smul_mem' c f hf d n := by
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_zsmul,
      map_zsmul, CuspForm.qExpansionCoeffₗ_apply]
    exact R.zsmul_mem (hf d n) c

variable {R N k}

/-- Membership in {name}`diamondIntegral`: every coefficient at $`\infty` of every diamond translate
lies in {lean}`R`. -/
@[simp]
theorem mem_diamondIntegral_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ diamondIntegral R N k ↔
      ∀ (d : (ZMod N)ˣ) (n : ℕ), (qExpansion 1 (diamondOpCusp k d f)).coeff n ∈ R :=
  Iff.rfl

/-- The coefficients at $`\infty` of a form in {lean}`diamondIntegral R N k` lie in {lean}`R`. -/
theorem qExpansion_coeff_mem_of_mem_diamondIntegral {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ diamondIntegral R N k) (n : ℕ) : (qExpansion 1 f).coeff n ∈ R := by
  simpa using hf 1 n

/-- Coefficients and character values in {lean}`R` suffice for diamond integrality, without
any normalization of the form. -/
theorem mem_diamondIntegral_of_mem_cuspFormCharSpace
    {χ : (ZMod N)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) (hχ : ∀ d, (χ d : ℂ) ∈ R)
    (h : ∀ n, (qExpansion 1 f).coeff n ∈ R) : f ∈ diamondIntegral R N k := by
  refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
  rw [qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace hf d one_pos
    (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_smul, smul_eq_mul]
  exact R.mul_mem (hχ d) (h n)

/-- {name}`diamondIntegral` is monotone in the coefficient ring. -/
theorem diamondIntegral_mono {S : Subring ℂ} (h : R ≤ S) :
    diamondIntegral R N k ≤ diamondIntegral S N k :=
  fun _ hf d n ↦ h (hf d n)

/-- {lean}`diamondIntegral R N k` is stable under scaling by elements of {lean}`R`. -/
theorem smul_mem_diamondIntegral {r : ℂ} (hr : r ∈ R) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ diamondIntegral R N k) : r • f ∈ diamondIntegral R N k := by
  refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
  rw [map_smul, FunLike.coe_smul,
    CuspForm.qExpansion_one_coeff_smul_Gamma1_map]
  exact R.mul_mem hr (mem_diamondIntegral_iff.mp hf d n)

/-- Suppose {lean}`f ∈ diamondIntegral R N k` and the coefficients of all its diamond translates
span $`1` over {lean}`R`. Then {lean}`c • f ∈ diamondIntegral R N k` exactly when $`c \in R`. -/
@[simp high]
theorem smul_mem_diamondIntegral_iff_of_one_mem_span {c : ℂ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ diamondIntegral R N k)
    (h₁ : (1 : ℂ) ∈ Submodule.span R (Set.range fun p : (ZMod N)ˣ × ℕ ↦
      (qExpansion 1 (diamondOpCusp k p.1 f)).coeff p.2)) :
    c • f ∈ diamondIntegral R N k ↔ c ∈ R := by
  refine ⟨fun h ↦ ?_, fun hc ↦ smul_mem_diamondIntegral hc hf⟩
  let S := Set.range fun p : (ZMod N)ˣ × ℕ ↦ (qExpansion 1 (diamondOpCusp k p.1 f)).coeff p.2
  have H := (Submodule.map_span_le (LinearMap.mulLeft R c) S
    (⊥ : Subalgebra R ℂ).toSubmodule).mpr (by
      rintro _ ⟨⟨d, n⟩, rfl⟩
      have hcn := mem_diamondIntegral_iff.mp h d n
      rw [map_smul, FunLike.coe_smul,
        CuspForm.qExpansion_one_coeff_smul_Gamma1_map]
        at hcn
      simpa only [Subalgebra.mem_toSubmodule, Subalgebra.mem_bot_subring,
        LinearMap.mulLeft_apply] using hcn)
  have hc := H (Submodule.mem_map_of_mem h₁)
  simpa only [Subalgebra.mem_toSubmodule, Subalgebra.mem_bot_subring, LinearMap.mulLeft_apply,
    mul_one] using hc

/-- *Diamond stability.* {lean}`diamondIntegral R N k` is stable under every diamond operator. -/
theorem diamondOpCusp_mem_diamondIntegral (e : (ZMod N)ˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ diamondIntegral R N k) :
    diamondOpCusp k e f ∈ diamondIntegral R N k := fun d n ↦ by
  simpa only [diamondOpCusp_mul, LinearMap.comp_apply] using hf (d * e) n

/-- When the ordinary coefficients span one over {lean}`R`, a form of character {lean}`χ` is diamond
integral over {lean}`R` exactly when its ordinary coefficients and the values of {lean}`χ` lie in
{lean}`R`. In particular this applies if any one coefficient equals one. -/
theorem mem_diamondIntegral_iff_of_mem_cuspFormCharSpace
    {χ : (ZMod N)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ)
    (h₁ : (1 : ℂ) ∈ Submodule.span R (Set.range fun n ↦ (qExpansion 1 f).coeff n)) :
    f ∈ diamondIntegral R N k ↔ (∀ d, (χ d : ℂ) ∈ R) ∧ ∀ n, (qExpansion 1 f).coeff n ∈ R := by
  refine ⟨fun h ↦ ⟨fun d ↦ ?_, qExpansion_coeff_mem_of_mem_diamondIntegral h⟩,
    fun ⟨hχ, h⟩ ↦ mem_diamondIntegral_of_mem_cuspFormCharSpace hf hχ h⟩
  -- The coefficients of `f` are among those of its diamond translates, by `⟨1⟩ f = f`.
  have hspan : (1 : ℂ) ∈ Submodule.span R (Set.range fun p : (ZMod N)ˣ × ℕ ↦
      (qExpansion 1 (diamondOpCusp k p.1 f)).coeff p.2) :=
    Submodule.span_mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨(1, n), by simp only [diamondOpCusp_one, LinearMap.id_apply]⟩) h₁
  have hd := diamondOpCusp_mem_diamondIntegral d h
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf] at hd
  exact (smul_mem_diamondIntegral_iff_of_one_mem_span h hspan).mp hd

/-- The zero-extended diamond operator $`\langle n\rangle` preserves {lean}`diamondIntegral R N k`.
-/
theorem diamondOpCuspNat_mem_diamondIntegral (m : ℕ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ diamondIntegral R N k) :
    diamondOpCuspNat k m f ∈ diamondIntegral R N k := by
  by_cases h : m.Coprime N
  · rw [diamondOpCuspNat_of_coprime k h]
    exact diamondOpCusp_mem_diamondIntegral _ hf
  · rw [diamondOpCuspNat_of_not_coprime k h, LinearMap.zero_apply]
    exact (diamondIntegral R N k).zero_mem

variable [NeZero N]

/-- *Hecke stability.* For a prime {lean}`p` and a weight $`k \ge 1`, the Hecke operator $`T_p` maps
{lean}`diamondIntegral R N k` into itself. There is no condition on {lean}`p`: when $`p \mid N` the
operator is $`U_p`. -/
theorem heckeTCuspNat_mem_diamondIntegral {p : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ diamondIntegral R N k) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f ∈ diamondIntegral R N k := fun d n ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd := diamondOpCusp_mem_diamondIntegral d hf
  have hc : diamondOpCusp k d (heckeTCuspNat k p f) = heckeTCuspNat k p (diamondOpCusp k d f) := by
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp k p d).eq.symm f
  rw [hc, heckeTCuspNat_def,
    qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp]
  refine R.add_mem (qExpansion_coeff_mem_of_mem_diamondIntegral hd _) ?_
  split_ifs
  · -- `p ^ (k - 1)` is a natural number since `k ≥ 1`
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
    rw [hj, zpow_natCast]
    exact R.mul_mem (R.pow_mem (natCast_mem R p) j) (qExpansion_coeff_mem_of_mem_diamondIntegral
      (diamondOpCuspNat_mem_diamondIntegral p hd) _)
  · exact R.zero_mem

/-- Forms on $`\Gamma_1(N)` whose expansions at every cusp have coefficients in {lean}`R` lie in
{lean}`diamondIntegral R N k`: a diamond translate is a slash by an element of
$`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem mem_diamondIntegral_of_mem_integralAtCusps {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈
      ModularForm.integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k) :
    f ∈ diamondIntegral R N k := fun d n ↦ by
  have h := ModularForm.qExpansion_coeff_mem_of_mem_integralAtCusps
    (ModularForm.diamondOp_mem_integralAtCusps d hf) n
  rwa [diamondOp_coe_cuspForm, strictWidthInfty_Gamma1, ModularFormClass.coe_modularForm] at h

section Finite

variable (R N k)

/-- The first {name}`sturmLength` coefficients at $`\infty` of a form in
{lean}`diamondIntegral R N k`, as elements of {lean}`R`. -/
private noncomputable def truncCoeffs :
    diamondIntegral R N k →ₗ[ℤ] Fin (sturmLength ((Gamma1 N).map (mapGL ℝ)) k) → R where
  toFun f i := ⟨CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k i f,
    by simpa using qExpansion_coeff_mem_of_mem_diamondIntegral f.property i⟩
  map_add' f g := by
    ext i
    simp only [Submodule.coe_add, map_add, Pi.add_apply, Subring.coe_add]
  map_smul' c f := by
    ext i
    simp

private theorem truncCoeffs_injective : Function.Injective (truncCoeffs R N k) := fun f g h ↦ by
  refine Subtype.ext <| CuspForm.toModularFormₗ_injective <| sturmCoeffsₗ_injective <|
    funext fun i ↦ ?_
  have hi := congrArg (fun F ↦ (F i : ℂ)) h
  simpa [truncCoeffs, strictWidthInfty_Gamma1, CuspForm.toModularFormₗ_eq_coe] using hi

/-- When {lean}`R` is a finitely generated abelian group, as is the ring of integers of a number
field, {lean}`diamondIntegral R N k` is a finitely generated $`\mathbb{Z}`-module: by the Sturm
bound it embeds into finitely many copies of {lean}`R`. -/
instance instFiniteDiamondIntegral [Module.Finite ℤ R] : Module.Finite ℤ (diamondIntegral R N k) :=
  Module.Finite.of_injective (truncCoeffs R N k) (truncCoeffs_injective R N k)

/-- When {lean}`R` is a finitely generated abelian group, {lean}`diamondIntegral R N k` is a free
$`\mathbb{Z}`-module of finite rank. -/
instance instFreeDiamondIntegral [Module.Finite ℤ R] : Module.Free ℤ (diamondIntegral R N k) :=
  haveI : Module.IsTorsionFree ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    Module.IsTorsionFree.trans ℂ
  inferInstance

end Finite

/-- *Bounded denominators for the diamond translates.* The $`\mathbb{C}`-span of the forms on
$`\Gamma_1(N)` whose diamond translates have integer coefficients at $`\infty` equals the
$`\mathbb{C}`-span of those whose diamond translates have rational coefficients there. A rational
form has finitely many diamond translates, each with bounded denominators, so one integer multiple
of it is integral. -/
theorem span_diamondIntegral_int_eq_span_diamondIntegral_rat :
    Submodule.span ℂ (diamondIntegral (Int.castRingHom ℂ).range N k :
      Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      Submodule.span ℂ (diamondIntegral (Rat.castHom ℂ).range N k :
        Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  refine le_antisymm (Submodule.span_mono (diamondIntegral_mono ?_)) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp⟩
  intro f hf
  -- a denominator for each diamond translate, and their product for all of them
  choose D hD hint using fun d : (ZMod N)ˣ ↦
    CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast (diamondOpCusp k d f) fun n ↦ by
      obtain ⟨r, hr⟩ := hf d n
      exact ⟨r, by simpa using hr.symm⟩
  set E := ∏ d, D d
  have hE : (E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun d _ ↦ hD d)
  have hEf : (E : ℂ) • f ∈ diamondIntegral (Int.castRingHom ℂ).range N k := fun d n ↦ by
    obtain ⟨z, hz⟩ := hint d n
    refine ⟨(∏ e ∈ Finset.univ.erase d, D e : ℕ) * z, ?_⟩
    have hEd : E = D d * ∏ e ∈ Finset.univ.erase d, D e :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ d)).symm
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_smul,
      map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul, hEd]
    rw [nsmul_eq_mul] at hz
    rw [eq_intCast, Int.cast_mul, ← hz]
    push_cast
    ring
  have hf' : f = (E : ℂ)⁻¹ • ((E : ℂ) • f) := by rw [inv_smul_smul₀ hE]
  rw [SetLike.mem_coe, hf']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hEf)

/-- *Rational spanning.* The cusp forms on $`\Gamma_1(N)` all of whose diamond translates have
rational $`q`-expansion coefficients at $`\infty` span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`. The
coefficients of the diamond translates are coordinates on the finite-dimensional space
$`S_k(\Gamma_1(N))`, and every automorphism of $`\mathbb{C}`, applied to all of them at once,
carries the coordinates of a cusp form to those of another
({name}`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`); such a space is spanned by its vectors
with rational coordinates. -/
theorem span_diamondIntegral_rat_eq_top :
    Submodule.span ℂ (diamondIntegral (Rat.castHom ℂ).range N k :
      Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ := by
  -- the coefficients of all diamond translates, as a linear map to functions
  let φ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] (ZMod N)ˣ × ℕ → ℂ :=
    LinearMap.pi fun i ↦ (CuspForm.qExpansionCoeffₗ one_pos
      (one_mem_strictPeriods_Gamma1_map N) k i.2).comp (diamondOpCusp k i.1)
  have hφ (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (i : (ZMod N)ˣ × ℕ) :
      φ f i = (qExpansion 1 (diamondOpCusp k i.1 f)).coeff i.2 := by
    rw [LinearMap.pi_apply, LinearMap.comp_apply, CuspForm.qExpansionCoeffₗ_apply]
  have h := φ.span_setOf_apply_mem_range_algebraMap_eq_top (K := ℚ) fun τ f ↦ by
    obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f τ.toRingEquiv
    exact ⟨g, funext fun i ↦ by
      rw [hφ, hφ, hg, PowerSeries.coeff_map, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]⟩
  convert h using 2
  ext f
  simp [hφ, Prod.forall]

/-- *Spanning.* The cusp forms on $`\Gamma_1(N)` all of whose diamond translates have integral
$`q`-expansion coefficients at $`\infty` span $`S_k(\Gamma_1(N))` over $`\mathbb{C}`. With
{name}`TauCeti.CuspForm.instFreeDiamondIntegral`,
{name}`TauCeti.CuspForm.diamondOpCusp_mem_diamondIntegral` and, in weight $`k \ge 1`,
{name}`TauCeti.CuspForm.heckeTCuspNat_mem_diamondIntegral`, this makes
{name}`TauCeti.CuspForm.diamondIntegral` for ℤ (the range of {name}`Int.castRingHom` in
$`\mathbb{C}`), level $`N` and weight $`k` a finite free lattice in $`S_k(\Gamma_1(N))` stable under
the diamond and Hecke operators. -/
theorem span_diamondIntegral_int_eq_top :
    Submodule.span ℂ (diamondIntegral (Int.castRingHom ℂ).range N k :
      Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ := by
  rw [span_diamondIntegral_int_eq_span_diamondIntegral_rat, span_diamondIntegral_rat_eq_top]

end TauCeti.CuspForm
