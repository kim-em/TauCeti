/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import TauCeti.NumberTheory.ModularForms.Norm.Valence
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import scripts.DocRoles

set_option doc.verso true

/-!
# The cusp term of the general-level valence formula

For $`\mathcal{G} \le \operatorname{GL}(2, \mathbb{R})` of finite relative index in $`\mathcal{SL}`,
the norm {name}`ModularForm.norm`
$`\operatorname{Nm} f = \prod_{q \in \mathcal{SL} / (\mathcal{G} \cap \mathcal{SL})} f \mid[k] q^{-1}`
of a weight-$`k` form on $`\mathcal{G}` is a level-one form, and
{module}`TauCeti.NumberTheory.ModularForms.Norm.Valence` reads the level-one valence formula
back along it as

$`\sum_{P \in \mathcal{G} \backslash \mathbb{H}} \frac{2}{|\operatorname{Stab}_{\mathcal{G}} P|} \cdot \operatorname{ord}_P f + \operatorname{ord}_\infty(\operatorname{Nm} f) = k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \mathcal{G}] / 12`,

whose cusp term is still one order at $`\infty`, taken on the norm. This file distributes that term
over the cusps of $`\mathcal{G}`, each read in its own width parameter, and so closes the
general-level valence formula
({forward (full := TauCeti.ModularForm.valence_formula_finiteIndex)}`valence_formula_finiteIndex`).

## Indexing the cusp translation orbits

The coset of $`x` contributes the factor $`f \mid[k] x^{-1}`, which is $`f` read at the cusp
$`x^{-1} \infty`, and two cosets contribute at the same cusp exactly when they differ by left
multiplication by an element of the stabiliser $`\langle T, -I\rangle` of $`\infty` in
$`\operatorname{SL}(2, \mathbb{Z})`. Here the cusp term is indexed by the orbits of
$`\langle T\rangle` alone
({forward (full := TauCeti.ModularForm.CuspTranslationOrbit)}`CuspTranslationOrbit`), so a classical
cusp of $`\mathcal{G}` corresponds to one cusp translation orbit or two, according as its
$`\langle T\rangle`-orbit is stable under $`-I` or not. That is the *full*-coset convention that
{module}`TauCeti.NumberTheory.ModularForms.Norm.Valence` already makes on the interior term — the
weight there is read on the matrix stabiliser, and the norm's weight is
$`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \mathcal{G}]` for the full index — so both halves of
the identity are read for the full coset space, which is what makes them match.

The *width* of an orbit is the period of that action: the least $`m > 0` with
$`x^{-1} T^m x \in \mathcal{G}`
({forward (full := TauCeti.ModularForm.minimalPeriod_TSL_dvd_iff)}`minimalPeriod_TSL_dvd_iff`,
{forward (full := TauCeti.ModularForm.cuspTranslationOrbitWidth_mk)}`cuspTranslationOrbitWidth_mk`).
It is the classical width of the cusp $`x^{-1} \infty` when $`-I \in \mathcal{G}`, and otherwise
that width or twice it, in step with the same convention. For
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` it is read on integral representatives by
{forward (full := TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff)}`cuspTranslationOrbitWidth_mk_dvd_iff`,
and the width for an intersection $`\mathcal{G}_1 \sqcap \mathcal{G}_2` is the least common multiple
of the two widths
({forward (full := TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_inf)}`cuspTranslationOrbitWidth_mk_inf`).
The widths sum to the index
({forward (full := TauCeti.ModularForm.sum_cuspTranslationOrbitWidth)}`sum_cuspTranslationOrbitWidth`),
and the orbit of the base coset — the cusp $`\infty` — has width
{forward_lean (ns := TauCeti.ModularForm.CuspTranslationOrbit)}`Subgroup.integerCuspWidth 𝒢`
({forward (full := TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one)}`cuspTranslationOrbitWidth_mk_one`).

## The mechanism

Over one orbit the coset factors are the integer translates of a single factor, so they multiply to
the Galois product {name (full := TauCeti.ModularForm.galoisProd)}`galoisProd` of it; and the
width-$`1` expansion of a Galois product has the same order as the width-$`m` expansion of the
function it is built from
({name (full := TauCeti.ModularForm.qExpansion_one_galoisProd_order_eq)}`qExpansion_one_galoisProd_order_eq`).
The norm is the product of these Galois products over the orbits, so its order at $`\infty` is the
sum of the orders of $`f` at the cusp translation orbits. Nothing here divides by an order that
could be $`\top`: each factor of a nonzero form is nonzero
({name (full := TauCeti.SlashInvariantForm.quotientFunc_eq_zero_iff)}`SlashInvariantForm.quotientFunc_eq_zero_iff`),
which is what the additivity of
{forward_lean (ns := TauCeti.ModularForm.CuspTranslationOrbit)}`qExpansionOrderAtCusp` over products
asks for.

## Main definitions

* {forward}`TauCeti.ModularForm.CuspTranslationOrbit`: the $`T`-orbits on
  $`\mathcal{SL} / (\mathcal{G} \sqcap \mathcal{SL})` that index the cusp term under the full-coset
  convention.
* {forward}`TauCeti.ModularForm.cuspTranslationOrbitWidth`: the width of a cusp translation orbit.
* {forward}`TauCeti.ModularForm.orderAtCuspTranslationOrbit`: the vanishing order of a form at a
  cusp translation orbit, read in that orbit's width.

## Main results

* {forward}`TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk`: the order at an orbit may be read
  at any representative coset, so the {name}`Quotient.out` of the definition is only a spelling.
* {forward}`TauCeti.ModularForm.qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit`:
  the cusp distribution —
  $`\operatorname{ord}_{\infty}(\operatorname{Nm} f) = \Sigma_c \operatorname{ord}_c f`.
* {forward}`TauCeti.ModularForm.valence_formula_finiteIndex`: *the valence formula at general
  level*, with both halves distributed.
* {forward}`TauCeti.ModularForm.twelve_mul_orderAtCuspTranslationOrbit_le_weight_mul_index`: the
  mass at one cusp translation orbit is bounded by the total mass.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §3.
-/

public section

open UpperHalfPlane Complex Function SlashInvariantForm MulAction Filter

open scoped ModularForm Topology Filter Manifold MatrixGroups

namespace TauCeti

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

/-- The translation $`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`, viewed as an element of
{lean}`𝒮ℒ`. Its powers generate the translations of $`\mathbb{H}` by integers, and left
multiplication by them is the action whose orbits on
$`\mathcal{SL} / (\mathcal{G} \sqcap \mathcal{SL})` are the cusp translation orbits. -/
def TSL : 𝒮ℒ := (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict ModularGroup.T

/-- The image of {lean}`TSL ^ j` in $`\operatorname{GL}(2, \mathbb{R})` is the image of $`T^j`. -/
lemma coe_TSL_zpow (j : ℤ) :
    ((TSL ^ j : 𝒮ℒ) : GL (Fin 2) ℝ) = ((ModularGroup.T ^ j : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  rw [TSL, ← map_zpow, MonoidHom.coe_rangeRestrict,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- *$`x^{-1} T^n x` in $`\operatorname{GL}(2, \mathbb{R})`*: the image of {lean}`TSL ^ n` is the
translation $`\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}`, so the image of its conjugate by
{lean}`x` is $`x^{-1} \begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix} x`. -/
lemma coe_inv_mul_TSL_pow_mul (x : 𝒮ℒ) (n : ℕ) :
    ((x⁻¹ * TSL ^ n * x : 𝒮ℒ) : GL (Fin 2) ℝ) =
      (x : GL (Fin 2) ℝ)⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) * x := by
  have hT : ((TSL ^ n : 𝒮ℒ) : GL (Fin 2) ℝ) =
      Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) := by
    simpa [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, -map_pow] using coe_TSL_zpow n
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hT]

/-- The *cusp translation orbits* of {lean}`𝒢`: the orbits of left translation by $`T` on the coset
space $`\mathcal{SL} / (\mathcal{G} \sqcap \mathcal{SL})`. The orbit of the coset of $`x` represents
the cusp $`x^{-1} \infty` of {lean}`𝒢`, indexed for the full coset space rather than its projective
quotient; see the module docstring. -/
abbrev CuspTranslationOrbit (𝒢 : Subgroup (GL (Fin 2) ℝ)) : Type :=
  orbitRel.Quotient (Subgroup.zpowers TSL) (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)

/-- To prove a property of cusp translation orbits, it suffices to consider the orbits of
cosets represented by integral matrices. -/
@[elab_as_elim]
theorem CuspTranslationOrbit.induction_on {P : CuspTranslationOrbit 𝒢 → Prop}
    (c : CuspTranslationOrbit 𝒢)
    (h : ∀ γ : SL(2, ℤ), P
      (⟦(QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢)) : P c := by
  induction c using Quotient.inductionOn with
  | h q =>
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨γ, hγ⟩ := x.property
      have hx : x = (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ :=
        Subtype.ext hγ.symm
      rw [hx]
      exact h γ

section Translate

variable [SlashInvariantFormClass F 𝒢 k]

/-- Translating a coset by a power of $`T` shifts its factor of the norm. -/
lemma quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) (τ : ℍ) :
    quotientFunc f (TSL ^ j • q) τ = quotientFunc f q ((-j : ℝ) +ᵥ τ) := by
  have hmem : ((TSL ^ (-j) : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := (TSL ^ (-j) : 𝒮ℒ).property
  have hsubtype : (⟨((TSL ^ (-j) : 𝒮ℒ) : GL (Fin 2) ℝ), hmem⟩ : 𝒮ℒ) = TSL ^ (-j) :=
    Subtype.ext rfl
  have hinv : (⟨((TSL ^ (-j) : 𝒮ℒ) : GL (Fin 2) ℝ), hmem⟩ : 𝒮ℒ)⁻¹ = TSL ^ j := by
    rw [hsubtype, ← zpow_neg, neg_neg]
  rw [← hinv, ← quotientFunc_smul f hmem q, coe_TSL_zpow, ← _root_.ModularForm.SL_slash,
    slash_T_zpow_apply]
  norm_num

/-- Integer translation of a coset does not change its constant term. -/
lemma valueAtInfty_quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    valueAtInfty (quotientFunc f (TSL ^ j • q)) = valueAtInfty (quotientFunc f q) := by
  have hshift (r : ℝ) : Tendsto (fun τ : ℍ ↦ r +ᵥ τ) atImInfty atImInfty := by
    simpa only [_root_.UpperHalfPlane.upperRightHom_smul] using
      (tendsto_smul_atImInfty (g := Matrix.GeneralLinearGroup.upperRightHom r)
        (by simp [Matrix.GeneralLinearGroup.upperRightHom_apply]))
  have hmap : map (fun τ : ℍ ↦ (-j : ℝ) +ᵥ τ) atImInfty = atImInfty := by
    have hid : (fun τ : ℍ ↦ (-j : ℝ) +ᵥ τ) ∘ (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ) = id := by
      ext τ
      simp [vadd_vadd]
    exact Filter.map_eq_of_inverse (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ) hid (hshift _) (hshift _)
  have hfun : quotientFunc f (TSL ^ j • q) = quotientFunc f q ∘ fun τ ↦ (-j : ℝ) +ᵥ τ :=
    funext (quotientFunc_TSL_zpow_smul f q j)
  rw [valueAtInfty, valueAtInfty, hfun, limUnder, limUnder, ← map_map, hmap]

end Translate


section Width

/-- The *width* of a cusp translation orbit of {lean}`𝒢`: the period of the $`T`-action. Under
{lean}`[𝒢.IsFiniteRelIndex 𝒮ℒ]`, {forward}`minimalPeriod_TSL_dvd_iff` and
{forward}`cuspTranslationOrbitWidth_mk` identify it with the least $`m > 0` such that
$`x^{-1} T^m x \in \mathcal{G}` for any representative $`x` of the orbit. -/
noncomputable def cuspTranslationOrbitWidth (c : CuspTranslationOrbit 𝒢) : ℕ :=
  minimalPeriod (TSL • ·) c.out

private lemma exists_zpow_smul_eq_out (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    ∃ j : ℤ, TSL ^ j • q = (⟦q⟧ : CuspTranslationOrbit 𝒢).out := by
  obtain ⟨h, hh⟩ := (orbitRel_apply (G := Subgroup.zpowers TSL)).mp
    (Quotient.eq.mp (Quotient.out_eq (⟦q⟧ : CuspTranslationOrbit 𝒢)))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h.property
  refine ⟨j, ?_⟩
  rw [hj]
  exact hh

/-- The width of a cusp translation orbit is the period of the $`T`-action at any representative
coset. -/
@[simp] lemma cuspTranslationOrbitWidth_mk (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      minimalPeriod (TSL • ·) q := by
  obtain ⟨j, hj⟩ := exists_zpow_smul_eq_out (𝒢 := 𝒢) q
  rw [cuspTranslationOrbitWidth, ← hj, minimalPeriod_zpow_smul]

/-- *What the period of a coset says about the group*: $`T^n` fixes the coset of {lean}`x` exactly
when $`x^{-1} T^n x \in \mathcal{G}`. Thus the action period is characterized by divisibility of
exactly these exponents. When the period is positive — in particular under
{lean}`[𝒢.IsFiniteRelIndex 𝒮ℒ]` — it is the least positive such {lean}`n`, the classical width of
the cusp $`x^{-1} \infty`, read for the full coset space rather than its projective quotient. -/
lemma minimalPeriod_TSL_dvd_iff (x : 𝒮ℒ) (n : ℕ) :
    minimalPeriod (TSL • ·) (QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) ∣ n ↔
      ((x⁻¹ * TSL ^ n * x : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ 𝒢 := by
  have hconj : ((TSL ^ n * x : 𝒮ℒ)⁻¹ * x : 𝒮ℒ) =
      (x⁻¹ * TSL ^ n * x : 𝒮ℒ)⁻¹ := by
    group
  rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, MulAction.Quotient.smul_mk, smul_eq_mul,
    QuotientGroup.eq, Subgroup.mem_subgroupOf, hconj, InvMemClass.coe_inv, Subgroup.inv_mem_iff]

/-- For $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, the width of the cusp translation orbit of
the coset of {lean}`γ` (the cusp $`\gamma^{-1} \infty`) divides {lean}`m` exactly when
$`\gamma^{-1} T^m \gamma \in \Gamma`. -/
lemma cuspTranslationOrbitWidth_mk_dvd_iff {Γ : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (m : ℕ) :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) ∣ m ↔
      γ⁻¹ * ModularGroup.T ^ m * γ ∈ Γ := by
  have hconj : (((((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ)⁻¹ * TSL ^ m *
      (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict γ) : 𝒮ℒ) : GL (Fin 2) ℝ) =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ⁻¹ * ModularGroup.T ^ m * γ) := by
    have hT : ((TSL ^ m : 𝒮ℒ) : GL (Fin 2) ℝ) =
        Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m) := by
      rw [← zpow_natCast, coe_TSL_zpow, zpow_natCast,
        Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    simp only [InvMemClass.coe_inv, Subgroup.coe_mul, MonoidHom.coe_rangeRestrict, map_inv, hT,
      map_mul]
  rw [cuspTranslationOrbitWidth_mk, minimalPeriod_TSL_dvd_iff, hconj,
    Subgroup.mem_map_iff_mem Matrix.SpecialLinearGroup.mapGL_injective]

/-- *Widths of an intersection*: at every coset, the width of the cusp translation orbit for
$`\mathcal{G}_1 \sqcap \mathcal{G}_2` is the least common multiple of the widths for {lean}`𝒢₁` and
for {lean}`𝒢₂`. -/
lemma cuspTranslationOrbitWidth_mk_inf (𝒢₁ 𝒢₂ : Subgroup (GL (Fin 2) ℝ)) (x : 𝒮ℒ) :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (𝒢₁ ⊓ 𝒢₂).subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit (𝒢₁ ⊓ 𝒢₂)) =
      (cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₁.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢₁)).lcm
      (cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ 𝒢₂.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢₂)) :=
  Nat.dvd_right_iff_eq.mp fun n ↦ by
    simp only [cuspTranslationOrbitWidth_mk, Nat.lcm_dvd_iff, minimalPeriod_TSL_dvd_iff,
      Subgroup.mem_inf]

instance [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    NeZero (cuspTranslationOrbitWidth c) :=
  inferInstanceAs (NeZero (minimalPeriod (TSL • ·) c.out))

lemma cuspTranslationOrbitWidth_pos [𝒢.IsFiniteRelIndex 𝒮ℒ] (c : CuspTranslationOrbit 𝒢) :
    0 < cuspTranslationOrbitWidth c :=
  Nat.pos_of_neZero _

end Width

section Product

variable [SlashInvariantFormClass F 𝒢 k]

/-- Each factor of the norm is periodic with the period of its coset as a period. -/
lemma periodic_quotientFunc (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    Periodic (quotientFunc f q ∘ ofComplex) ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) := by
  refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
  have h := quotientFunc_TSL_zpow_smul f q (-(minimalPeriod (TSL • ·) q : ℤ)) τ
  rw [MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mpr (dvd_neg.mpr dvd_rfl)] at h
  rw [h]
  norm_num

/-- Each factor of the norm is periodic with the width of its cusp translation orbit as a
period. -/
lemma periodic_quotientFunc_out (f : F) (c : CuspTranslationOrbit 𝒢) :
    Periodic (quotientFunc f c.out ∘ ofComplex) (cuspTranslationOrbitWidth c : ℝ) :=
  periodic_quotientFunc f c.out

/-- The product of the norm factors over one cusp translation orbit is the Galois product of that
orbit's factor at its own width. -/
lemma prod_cuspTranslationOrbit_quotientFunc [𝒢.IsFiniteRelIndex 𝒮ℒ] (f : F)
    (c : CuspTranslationOrbit 𝒢) (τ : ℍ) :
    ∏ x : ZMod (cuspTranslationOrbitWidth c),
        quotientFunc f (TSL ^ (ZMod.cast x : ℤ) • c.out) τ =
      galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) τ := by
  rw [galoisProd_apply]
  refine Finset.prod_nbij' ZMod.val (fun j ↦ (j : ZMod (cuspTranslationOrbitWidth c)))
    (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ (ZMod.natCast_zmod_val x)) (fun j hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hj))
    fun x _ ↦ ?_
  rw [quotientFunc_TSL_zpow_smul]
  congr 1
  have him : 0 < ((τ : ℂ) - ((x.val : ℕ) : ℂ)).im := by
    rw [Complex.sub_im, Complex.natCast_im, sub_zero]; exact τ.im_pos
  refine UpperHalfPlane.ext ?_
  rw [coe_vadd, ofComplex_apply_of_im_pos him, ← ZMod.natCast_val (R := ℤ)]
  push_cast
  ring

end Product



section Representative

section SlashInvariant

variable [SlashInvariantFormClass F 𝒢 k]

/-- *The Galois product over a full period does not see the choice of representative.*
Translating the coset by a power of $`T` translates the product's argument by an integer,
and the Galois product is $`1`-periodic. -/
lemma galoisProd_quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f (TSL ^ j • q)) =
      galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f q) := by
  funext τ
  have him : 0 < ((τ : ℂ) - (j : ℤ) * 1).im := by
    rw [mul_one, Complex.sub_im, Complex.intCast_im, sub_zero]; exact τ.im_pos
  have hτ : ((-j : ℝ) +ᵥ τ : ℍ) = ofComplex ((τ : ℂ) - (j : ℤ) * 1) := by
    refine UpperHalfPlane.ext ?_
    rw [coe_vadd, ofComplex_apply_of_im_pos him]
    push_cast
    ring
  have hshift : galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f (TSL ^ j • q)) τ =
      galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f q) ((-j : ℝ) +ᵥ τ) := by
    simp only [galoisProd_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [quotientFunc_TSL_zpow_smul]
    congr 1
    have harg : ((((-j : ℝ) +ᵥ τ : ℍ) : ℂ) - (i : ℕ)) = ((τ : ℂ) - (i : ℕ)) + ((-j : ℝ) : ℂ) := by
      rw [coe_vadd]; ring
    have hi : 0 < ((τ : ℂ) - (i : ℕ)).im := by
      rw [Complex.sub_im, Complex.natCast_im, sub_zero]; exact τ.im_pos
    have hi' : 0 < (((τ : ℂ) - (i : ℕ)) + ((-j : ℝ) : ℂ)).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hi
    refine UpperHalfPlane.ext ?_
    rw [harg, coe_vadd, ofComplex_apply_of_im_pos hi, ofComplex_apply_of_im_pos hi']
    ring
  have hP := (galoisProd_periodic_one (periodic_quotientFunc f q)).sub_int_mul_eq (x := (τ : ℂ)) j
  simp only [Function.comp_apply] at hP
  rw [hshift, hτ, hP, ofComplex_apply]

end SlashInvariant

variable [𝒢.IsFiniteRelIndex 𝒮ℒ] [ModularFormClass F 𝒢 k]

/-- *The order at a coset does not see the choice of representative* inside its $`T`-orbit. -/
lemma qExpansionOrderAtCusp_quotientFunc_TSL_zpow_smul (f : F)
    (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ)
        (quotientFunc f (TSL ^ j • q)) =
      qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (quotientFunc f q) := by
  have hw : 0 < minimalPeriod (TSL • ·) q := Nat.pos_of_neZero _
  have hper : Periodic (quotientFunc f (TSL ^ j • q) ∘ ofComplex)
      ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) :=
    minimalPeriod_zpow_smul TSL j q ▸ periodic_quotientFunc f (TSL ^ j • q)
  rw [qExpansionOrderAtCusp_def, qExpansionOrderAtCusp_def,
    ← qExpansion_one_galoisProd_order_eq hw hper
      (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
      (SlashInvariantForm.mdifferentiable_quotientFunc f _),
    ← qExpansion_one_galoisProd_order_eq hw (periodic_quotientFunc f q)
      (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
      (SlashInvariantForm.mdifferentiable_quotientFunc f _),
    galoisProd_quotientFunc_TSL_zpow_smul]

end Representative

section Decomposition

variable [𝒢.IsFiniteRelIndex 𝒮ℒ]

/-- A subgroup of finite relative index has finitely many cusp translation orbits: they are the
orbits of an action on the finite coset space. -/
noncomputable instance fintypeCuspTranslationOrbit : Fintype (CuspTranslationOrbit 𝒢) :=
  Fintype.ofFinite _

variable [SlashInvariantFormClass F 𝒢 k]

/-- *The norm, decomposed over the cusp translation orbits*: the coset factors of one orbit
multiply to the Galois product of that orbit's factor, taken over a full period. -/
lemma slashInvariantForm_norm_apply_eq_prod_galoisProd (f : F) (τ : ℍ) :
    _root_.SlashInvariantForm.norm 𝒮ℒ f τ =
      ∏ c : CuspTranslationOrbit 𝒢,
        galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) τ := by
  classical
  let _ : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  rw [_root_.SlashInvariantForm.coe_norm, Finset.prod_apply,
    ← Equiv.prod_comp (Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm
      (fun q ↦ quotientFunc f q τ), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← prod_cuspTranslationOrbit_quotientFunc f c τ]
  exact Finset.prod_congr rfl fun x _ ↦ by
    rw [Subgroup.quotientEquivSigmaZMod_symm_apply]
    rfl

end Decomposition


section Order

variable [𝒢.IsFiniteRelIndex 𝒮ℒ]

/-- The *vanishing order of {lean}`f` at a cusp translation orbit*: the order of the width-$`m`
$`q`-expansion of the coset factor $`f \mid[k] x^{-1}`, where $`m` is the width of the orbit and
$`x` a representative. It does not depend on the representative —
{forward}`orderAtCuspTranslationOrbit_mk`. -/
noncomputable def orderAtCuspTranslationOrbit [SlashInvariantFormClass F 𝒢 k] (f : F)
    (c : CuspTranslationOrbit 𝒢) : ℤ :=
  qExpansionOrderAtCusp (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out)

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The order at a cusp translation orbit is nonnegative: a modular form is holomorphic at every
cusp. -/
lemma orderAtCuspTranslationOrbit_nonneg [SlashInvariantFormClass F 𝒢 k] (f : F)
    (c : CuspTranslationOrbit 𝒢) : 0 ≤ orderAtCuspTranslationOrbit f c :=
  qExpansionOrderAtCusp_nonneg _ _

variable [ModularFormClass F 𝒢 k]

/-- *The order at a cusp translation orbit may be read at any representative coset*, in that coset's
own period; the {name}`Quotient.out` in the definition is therefore only a choice of spelling. -/
@[simp] lemma orderAtCuspTranslationOrbit_mk (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    orderAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (quotientFunc f q) := by
  obtain ⟨j, hj⟩ := exists_zpow_smul_eq_out (𝒢 := 𝒢) q
  rw [orderAtCuspTranslationOrbit, cuspTranslationOrbitWidth_mk, ← hj,
    qExpansionOrderAtCusp_quotientFunc_TSL_zpow_smul]

/-- Each translated coset factor tends to its constant term at infinity. -/
lemma tendsto_quotientFunc_valueAtInfty (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    Tendsto (quotientFunc (k := k) f q) atImInfty
      (𝓝 (valueAtInfty (quotientFunc (k := k) f q))) := by
  have hw : 0 < minimalPeriod (TSL • ·) q := Nat.pos_of_neZero _
  have hw' : (0 : ℝ) < minimalPeriod (TSL • ·) q := by exact_mod_cast hw
  have hper := periodic_quotientFunc (k := k) f q
  have hhol := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc
    (𝒢 := 𝒢) (ℋ := 𝒮ℒ) (k := k) f q
  have hbdd := TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc
    (𝒢 := 𝒢) (ℋ := 𝒮ℒ) (k := k) f q
  have hana := analyticAt_cuspFunction_zero hw' hper hhol hbdd
  exact TauCeti.UpperHalfPlane.tendsto_valueAtInfty
    (h := (minimalPeriod (TSL • ·) q : ℝ))
    (f := quotientFunc (𝒢 := 𝒢) (ℋ := 𝒮ℒ) (k := k) f q) hw' hper hana

private lemma analyticAt_cuspFunction_one_galoisProd (f : F) (c : CuspTranslationOrbit 𝒢) :
    AnalyticAt ℂ
      (cuspFunction 1 (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))) 0 :=
  analyticAt_cuspFunction_zero one_pos (galoisProd_periodic_one (periodic_quotientFunc_out f c))
    (mdifferentiable_galoisProd (SlashInvariantForm.mdifferentiable_quotientFunc f _))
    (isBoundedAtImInfty_galoisProd (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _))

/-- The width-$`1` order of the Galois product over a cusp translation orbit is the order of that
orbit's factor at its own width. -/
private lemma qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq (f : F)
    (c : CuspTranslationOrbit 𝒢) :
    (qExpansion 1 (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))).order =
      (qExpansion (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out)).order :=
  qExpansion_one_galoisProd_order_eq (cuspTranslationOrbitWidth_pos c)
    (periodic_quotientFunc_out f c)
    (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
    (SlashInvariantForm.mdifferentiable_quotientFunc f _)

private lemma qExpansion_cuspTranslationOrbit_ne_zero {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (c : CuspTranslationOrbit 𝒢) :
    qExpansion (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out) ≠ 0 :=
  mt (qExpansion_eq_zero_iff (mod_cast cuspTranslationOrbitWidth_pos c)
    (periodic_quotientFunc_out f c)
    (SlashInvariantForm.mdifferentiable_quotientFunc f _)
    (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)).mp
    ((SlashInvariantForm.quotientFunc_eq_zero_iff _).not.2 hf)

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The period of the base coset is the integer cusp width of {lean}`𝒢`: both are characterised by
divisibility of the exponents $`n` with $`T^n \in \mathcal{G}`. -/
private lemma minimalPeriod_TSL_mk_one :
    minimalPeriod (TSL • ·) (QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) =
      Subgroup.integerCuspWidth 𝒢 := by
  have hsmul : ∀ n : ℕ, (TSL ^ n • (QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)) =
      QuotientGroup.mk (TSL ^ n) := fun n ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have key : ∀ n : ℕ,
      minimalPeriod (TSL • ·) (QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) ∣ n ↔
      Subgroup.integerCuspWidth 𝒢 ∣ n := fun n ↦ by
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, hsmul n,
      ← Subgroup.natCast_mem_strictPeriods_iff]
    exact ⟨fun h ↦ Subgroup.mk_T_pow_eq_iff.mp h, fun h ↦ Subgroup.mk_T_pow_eq_iff.mpr h⟩
  exact Nat.dvd_antisymm ((key _).mpr dvd_rfl) ((key _).mp dvd_rfl)

omit [𝒢.IsFiniteRelIndex 𝒮ℒ] in
/-- The orbit of the base coset represents the cusp $`\infty`, whose width is the integer cusp
width. -/
@[simp 1100] lemma cuspTranslationOrbitWidth_mk_one :
    cuspTranslationOrbitWidth
        (⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) =
      Subgroup.integerCuspWidth 𝒢 := by
  rw [cuspTranslationOrbitWidth_mk, minimalPeriod_TSL_mk_one]

/-- *At the cusp $`\infty` the order is the one the $`\infty`-decomposition reads*: the order of
{lean}`f` itself at the integer cusp width. -/
@[simp 1100] lemma orderAtCuspTranslationOrbit_mk_one (f : F) :
    orderAtCuspTranslationOrbit f
        (⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) =
      qExpansionOrderAtCusp ((Subgroup.integerCuspWidth 𝒢 : ℕ) : ℝ) (⇑f) := by
  rw [orderAtCuspTranslationOrbit_mk, minimalPeriod_TSL_mk_one,
    _root_.SlashInvariantForm.quotientFunc_mk, Subgroup.coe_one, inv_one, SlashAction.slash_one]

/-- *The order of the norm at $`\infty` is the sum of the orders of {lean}`f` at the cusp
translation orbits.* -/
theorem qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit (f : F) :
    qExpansionOrderAtCusp 1 ⇑(_root_.ModularForm.norm 𝒮ℒ f) =
      ∑ c : CuspTranslationOrbit 𝒢, orderAtCuspTranslationOrbit f c := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · -- the zero form: its norm and every coset factor are zero, with junk order `0`
    have hq (c : CuspTranslationOrbit 𝒢) : quotientFunc f c.out = 0 :=
      (SlashInvariantForm.quotientFunc_eq_zero_iff _).2 hf
    simp [orderAtCuspTranslationOrbit, hq, (_root_.ModularForm.norm_eq_zero_iff 𝒮ℒ f).mpr hf]
  have hne : ∀ c : CuspTranslationOrbit 𝒢,
      analyticOrderAt (cuspFunction 1
        (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))) 0 ≠ ⊤ := fun c ↦ by
    rw [← qExpansion_order_eq_analyticOrderAt_cuspFunction
      (analyticAt_cuspFunction_one_galoisProd f c),
      qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq, Ne, PowerSeries.order_eq_top]
    exact qExpansion_cuspTranslationOrbit_ne_zero hf c
  have hfun : (⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℍ → ℂ) =
      ∏ c : CuspTranslationOrbit 𝒢,
        galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) := by
    ext τ
    rw [_root_.ModularForm.coe_norm, ← _root_.SlashInvariantForm.coe_norm, Finset.prod_apply]
    exact slashInvariantForm_norm_apply_eq_prod_galoisProd f τ
  rw [hfun, qExpansionOrderAtCusp_prod _ (fun c _ ↦ analyticAt_cuspFunction_one_galoisProd f c)
    fun c _ ↦ hne c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [orderAtCuspTranslationOrbit, qExpansionOrderAtCusp_def, qExpansionOrderAtCusp_def,
    qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq]

end Order


section ValenceFormula

/-- *The widths of the cusp translation orbits sum to the index*
$`[\operatorname{SL}(2, \mathbb{Z}) : \mathcal{G} \sqcap \operatorname{SL}(2, \mathbb{Z})]`. -/
lemma sum_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ] :
    ∑ c : CuspTranslationOrbit 𝒢, cuspTranslationOrbitWidth c =
      Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :=
  ((𝒢.subgroupOf 𝒮ℒ).index_eq_card ▸
    Subgroup.index_eq_sum_minimalPeriod (𝒢.subgroupOf 𝒮ℒ) TSL).symm

/-- *A cusp translation orbit of width $`m` contains $`m` cosets*, in the form of a sum: weighting
each coset by the reciprocal width of its orbit, a sum over the cosets is the sum over the
orbits. -/
lemma sum_div_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ]
    [Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)] (G : CuspTranslationOrbit 𝒢 → ℚ) :
    ∑ q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ,
        G ⟦q⟧ / cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      ∑ c, G c := by
  rw [← (Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm.sum_comp,
    Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  have hc (x : ZMod (minimalPeriod (TSL • ·) c.out)) :
      (⟦(Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm ⟨c, x⟩⟧ :
        CuspTranslationOrbit 𝒢) = c := by
    rw [Subgroup.quotientEquivSigmaZMod_symm_apply]
    exact (Quotient.sound (orbitRel_apply.mpr (mem_orbit _
      (⟨TSL ^ (ZMod.cast x : ℤ), Subgroup.zpow_mem_zpowers _ _⟩ : Subgroup.zpowers TSL)))).trans
      (Quotient.out_eq c)
  have hw : (cuspTranslationOrbitWidth c : ℚ) ≠ 0 := by
    exact_mod_cast (cuspTranslationOrbitWidth_pos c).ne'
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← cuspTranslationOrbitWidth, mul_div_cancel₀ _ hw]

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
  [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- *The valence formula at general level*: for a nonzero weight-{lean}`k` form on a finite-index
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, the interior orders — weighted by
$`2 / |\operatorname{Stab}_{\Gamma} P|` — together with the orders indexed by the cusp translation
orbits add up to $`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma] / 12`.

This is {name}`valence_formula_finiteIndex_norm` with its cusp term, an order at $`\infty` on the
norm, distributed over the cusps of {lean}`Γ`. -/
theorem valence_formula_finiteIndex (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          weightedOrderOfVanishingOnSubgroupOrbit f o) +
        ∑ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
          (orderAtCuspTranslationOrbit f c : ℚ) =
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) / 12 := by
  rw [← valence_formula_finiteIndex_norm f hf,
    qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit f]
  push_cast
  ring

/-- *The mass at one cusp is bounded by the total mass.* Every other term of the general-level
valence formula is nonnegative, so
$`12 \cdot \operatorname{ord}_c f \le k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma]` for a
nonzero form — the cusp counterpart of the interior bound
{name}`twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer`, with
$`12` in place of $`24` because a cusp carries no stabiliser weight. -/
theorem twelve_mul_orderAtCuspTranslationOrbit_le_weight_mul_index (f : F)
    (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) :
    12 * orderAtCuspTranslationOrbit f c ≤
      k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
  have hinterior : (0 : ℚ) ≤ ∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
      weightedOrderOfVanishingOnSubgroupOrbit f o :=
    finsum_nonneg (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have hsingle : (orderAtCuspTranslationOrbit f c : ℚ) ≤
      ∑ c' : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        (orderAtCuspTranslationOrbit f c' : ℚ) :=
    Finset.single_le_sum (f := fun c' ↦ (orderAtCuspTranslationOrbit f c' : ℚ))
      (fun c' _ ↦ by exact_mod_cast orderAtCuspTranslationOrbit_nonneg f c')
      (Finset.mem_univ c)
  have htotal := valence_formula_finiteIndex f hf
  have hq : (12 : ℚ) * (orderAtCuspTranslationOrbit f c : ℚ) ≤
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by linarith
  exact_mod_cast hq

end ValenceFormula

end ModularForm

end TauCeti

end
