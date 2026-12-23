/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Finite
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Isogeny
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.ProductFormula
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import scripts.DocRoles

set_option doc.verso true

/-!
# The Birch–Swinnerton-Dyer quotient along an isogeny

Let $`K` be a field with a theory of heights, and $`E_1`, $`E_2` elliptic curves over $`K` whose
groups of rational points are finitely generated modulo torsion. Let $`\psi : E_1 \to E_2` be a
separable isogeny with separable dual $`\hat{\psi}`, and fix a family of field extensions of $`K`
along which Shafarevich–Tate groups and Selmer groups are cut out. The descent sequences of $`\psi`
and $`\hat{\psi}` read

  $`\#\operatorname{Sel}_\psi = [E_2(K) : \psi E_1(K)] \cdot \#\operatorname{Sha}(E_1)[\psi]`,
  $`\#\operatorname{Sel}_{\hat{\psi}} = [E_1(K) : \hat{\psi} E_2(K)] \cdot \#\operatorname{Sha}(E_2)[\hat{\psi}]`,

and combined with the transformation of $`\operatorname{Reg} / \#\operatorname{tors}^2` under
$`\psi` ({name}`TauCeti.Isogeny.Hom.regulator_div_card_torsion_sq_mul_index_dual_div_card_ker_eq`)
they give

  $`\operatorname{Reg}(E_1) \cdot \#\operatorname{Sha}(E_1)[\psi] / \#E_1(K)_{\mathrm{tors}}^2 \cdot (\#\operatorname{Sel}_{\hat{\psi}} / \#E_2(K)[\hat{\psi}]) = (\#\operatorname{Sel}_\psi / \#E_1(K)[\psi]) \cdot \operatorname{Reg}(E_2) \cdot \#\operatorname{Sha}(E_2)[\hat{\psi}] / \#E_2(K)_{\mathrm{tors}}^2`.

If moreover $`\psi` and $`\hat{\psi}` induce the zero map on Shafarevich–Tate groups, then
$`\operatorname{Sha}(E_1)[\psi]` and $`\operatorname{Sha}(E_2)[\hat{\psi}]` are the whole groups
$`\operatorname{Sha}(E_1)` and $`\operatorname{Sha}(E_2)`. When $`\operatorname{Sha}(E_2)` is
finite, every nonzero morphism $`f : E_1 \to E_2` has a multiple that is an isogeny killing Sha in
both directions, namely $`\psi = \#\operatorname{Sha}(E_2) \bullet f`
({name}`TauCeti.Isogeny.Hom.exists_isogeny_shafarevichTateMap_eq_zero`); over a number field (and in
particular over $`\mathbb{Q}`), {name}`TauCeti.Isogeny.Hom.exists_isogeny_shaMap_eq_zero` states
this in terms of {name}`TauCeti.Isogeny.Hom.shaMap`, which does not depend on $`\tau`. Accordingly,
{forward}`TauCeti.Isogeny.bsdQuotient_div_bsdQuotient` takes its vanishing hypotheses on
{name}`TauCeti.Isogeny.Hom.shaMap`, while
{forward}`TauCeti.Isogeny.Hom.exists_isogeny_bsdQuotient_div_bsdQuotient` obtains both vanishing
conditions internally from
{name (full := TauCeti.Isogeny.Hom.exists_isogeny_shaMap_eq_zero)}`exists_isogeny_shaMap_eq_zero`.

Over $`\mathbb{Q}`, for an arbitrary isogeny $`\varphi : E_1 \to E_2` with $`\operatorname{Sha}`
finite, combining Cassels' global period–Tamagawa–Kummer product formula
({name}`TauCeti.Isogeny.minimalRealPeriod_mul_tamagawaProduct_mul_kummerRatioProduct`),

  $`\Omega(E_1) \cdot \left(\prod_p c_p(E_1)\right) \cdot \operatorname{kummerRatioProduct}(\varphi) = \Omega(E_2) \cdot \left(\prod_p c_p(E_2)\right)`,

with the regulator transformation gives the master algebraic identity

  $`\operatorname{bsdQuotient}(E_1) \cdot \#\operatorname{Sha}(E_2) \cdot \operatorname{kummerRatioProduct}(\varphi) \cdot \operatorname{kummerRatio}(\hat{\varphi}) =`
  $`\operatorname{bsdQuotient}(E_2) \cdot \#\operatorname{Sha}(E_1) \cdot \operatorname{kummerRatio}(\varphi)`,

and its Selmer-and-$`\operatorname{Sha}`-image form, reducing the isogeny invariance of
{name}`WeierstrassCurve.bsdQuotient` and {name}`WeierstrassCurve.BirchSwinnertonDyer` to the global
Selmer ratio formula and
$`\#\varphi(\operatorname{Sha}(E_1)) = \#\hat{\varphi}(\operatorname{Sha}(E_2))`. For degree-one
isogenies, and in particular changes of Weierstrass variables, {name}`WeierstrassCurve.bsdQuotient`
is preserved whenever $`\operatorname{Sha}` is finite, while the full Birch–Swinnerton-Dyer
conjecture is unconditionally preserved.

## Main results

* {forward (full := TauCeti.Isogeny.regulator_mul_card_shafarevichTateGroupKer_div_card_torsion_sq_mul_card_selmerGroup_dual_eq)}`regulator_mul_card_shafarevichTateGroupKer_div_card_torsion_sq_mul_card_selmerGroup_dual_eq`:
  the regulator, Sha-kernel and torsion factors along a separable isogeny.
* {forward (full := TauCeti.Isogeny.regulator_mul_card_shafarevichTateGroup_div_card_torsion_sq_mul_card_selmerGroup_dual_eq)}`regulator_mul_card_shafarevichTateGroup_div_card_torsion_sq_mul_card_selmerGroup_dual_eq`:
  the regulator, Sha and torsion factors along an isogeny that kills Sha in both directions.
* {forward}`TauCeti.Isogeny.bsdQuotient_div_bsdQuotient`: the ratio of Birch–Swinnerton-Dyer
  quotients over $`\mathbb{Q}` along such an isogeny.
* {forward}`TauCeti.Isogeny.Hom.exists_isogeny_bsdQuotient_div_bsdQuotient`: for every nonzero
  morphism over $`\mathbb{Q}`, the same ratio along the isogeny
  $`\#\operatorname{Sha}(E_2) \bullet f`.
* {forward}`TauCeti.Isogeny.bsdQuotient_mul_card_sha_mul_kummerRatioProduct_mul_kummerRatio_dual`:
  the master algebraic relation between $`\operatorname{bsdQuotient}(E_1)` and
  $`\operatorname{bsdQuotient}(E_2)` via $`\operatorname{Sha}` and the Kummer ratios.
* {forward}`TauCeti.Isogeny.bsdQuotient_mul_card_selmerGroup_dual`: the
  Selmer-and-$`\operatorname{Sha}`-image form of the relation for any family $`\tau` of embeddings
  of separable closures over the places of $`\mathbb{Q}`.
* {forward}`TauCeti.Isogeny.bsdQuotient_eq_of_card_selmerGroup_and_card_range_shaMap`: reduction of
  $`\operatorname{bsdQuotient}(E_1) = \operatorname{bsdQuotient}(E_2)` to the global Selmer ratio
  and equality of image orders on $`\operatorname{Sha}`.
* {forward}`TauCeti.Isogeny.weakBirchSwinnertonDyer_iff`: the weak Birch–Swinnerton-Dyer conjecture
  is an isogeny invariant.
* {forward}`TauCeti.Isogeny.birchSwinnertonDyer_iff_of_bsdQuotient_eq`: reduction of
  $`\operatorname{BirchSwinnertonDyer}(E_1) \iff \operatorname{BirchSwinnertonDyer}(E_2)` along an
  isogeny to equality of BSD quotients.
* {forward}`TauCeti.Isogeny.bsdQuotient_eq_of_degree_eq_one`: invariance of the BSD quotient under
  degree-one isogenies when $`\operatorname{Sha}` is finite.
* {forward}`TauCeti.Isogeny.birchSwinnertonDyer_iff_of_degree_eq_one`: unconditional invariance of
  the BSD conjecture under degree-one isogenies.
* {forward}`WeierstrassCurve.VariableChange.bsdQuotient_smul`: invariance of the BSD quotient under
  a change of Weierstrass variables when $`\operatorname{Sha}` is finite.
* {forward}`WeierstrassCurve.VariableChange.birchSwinnertonDyer_smul_iff`: unconditional invariance
  of the BSD conjecture under a change of Weierstrass variables.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open Height WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology
open Hom (ofIsogeny)

section BSDQuotient

private theorem kummerRatio_mul_card_ker_real {A B : WeierstrassCurve ℚ}
    [A.IsElliptic] [B.IsElliptic] (ψ : Isogeny A.toAffine B.toAffine) :
    (ψ.kummerRatio : ℝ) * Nat.card (Hom.ofIsogeny ψ).pointMapHom.ker =
      (Hom.ofIsogeny ψ).pointMapHom.range.index := by
  exact_mod_cast ψ.kummerRatio_mul_card_ker

variable {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]

/-- *Master algebraic relation for the Birch–Swinnerton-Dyer quotient under an isogeny*:
$`\operatorname{bsdQuotient}(E_1) \cdot \#\operatorname{Sha}(E_2) \cdot \operatorname{kummerRatioProduct}(\varphi) \cdot \operatorname{kummerRatio}(\hat{\varphi}) =`
$`\operatorname{bsdQuotient}(E_2) \cdot \#\operatorname{Sha}(E_1) \cdot \operatorname{kummerRatio}(\varphi)`.

This combines Cassels' global period–Tamagawa–Kummer product formula with the transformation of
the regulator and squared torsion order along {lean}`φ`. -/
theorem bsdQuotient_mul_card_sha_mul_kummerRatioProduct_mul_kummerRatio_dual
    [Finite E₁.sha] [Finite E₂.sha] (φ : Isogeny E₁.toAffine E₂.toAffine) :
    E₁.bsdQuotient * Nat.card E₂.sha * φ.kummerRatioProduct * φ.dual.kummerRatio =
      E₂.bsdQuotient * Nat.card E₁.sha * φ.kummerRatio := by
  have hpt := φ.minimalRealPeriod_mul_tamagawaProduct_mul_kummerRatioProduct
  have hreg := Hom.regulator_div_card_torsion_sq_mul_index_dual_div_card_ker_eq
    (f := Hom.ofIsogeny φ) (Hom.ofIsogeny_ne_zero φ)
  rw [Hom.dual_ofIsogeny] at hreg
  have := (Hom.ofIsogeny φ).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero φ)
  have := (Hom.ofIsogeny φ.dual).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero φ.dual)
  rw [← kummerRatio_mul_card_ker_real φ, ← kummerRatio_mul_card_ker_real φ.dual,
    mul_div_cancel_right₀ (φ.dual.kummerRatio : ℝ) (Nat.cast_ne_zero.2 Nat.card_pos.ne'),
    mul_div_cancel_right₀ (φ.kummerRatio : ℝ) (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at hreg
  rw [E₁.bsdQuotient_def, E₂.bsdQuotient_def]
  calc E₁.minimalRealPeriod * E₁.toAffine.regulator * Nat.card E₁.sha *
          E₁.tamagawaProduct (R := ℤ) /
          Nat.card (AddCommGroup.torsion E₁.toAffine.Point) ^ 2 *
        Nat.card E₂.sha * φ.kummerRatioProduct * φ.dual.kummerRatio
      = (E₁.minimalRealPeriod * E₁.tamagawaProduct (R := ℤ) * φ.kummerRatioProduct) *
          (E₁.toAffine.regulator / Nat.card (AddCommGroup.torsion E₁.toAffine.Point) ^ 2 *
            φ.dual.kummerRatio) *
          (Nat.card E₁.sha * Nat.card E₂.sha) := by ring
    _ = (E₂.minimalRealPeriod * E₂.tamagawaProduct (R := ℤ)) *
          (φ.kummerRatio *
            (E₂.toAffine.regulator / Nat.card (AddCommGroup.torsion E₂.toAffine.Point) ^ 2)) *
          (Nat.card E₁.sha * Nat.card E₂.sha) := by rw [hpt, hreg]
    _ = E₂.minimalRealPeriod * E₂.toAffine.regulator * Nat.card E₂.sha *
          E₂.tamagawaProduct (R := ℤ) /
          Nat.card (AddCommGroup.torsion E₂.toAffine.Point) ^ 2 *
        Nat.card E₁.sha * φ.kummerRatio := by ring

/-- *Selmer-and-$`\operatorname{Sha}`-image identity for the Birch–Swinnerton-Dyer quotient under an
isogeny*: for any family {lean}`τ` of embeddings of separable closures over the places of
$`\mathbb{Q}`,

  $`\operatorname{bsdQuotient}(E_1) \cdot (\#\operatorname{Sel}_{\hat{\varphi}} \cdot \#E_1(\mathbb{Q})[\varphi] \cdot \operatorname{kummerRatioProduct}(\varphi)) \cdot \#\hat{\varphi}(\operatorname{Sha}(E_2)) =`
  $`\operatorname{bsdQuotient}(E_2) \cdot (\#\operatorname{Sel}_\varphi \cdot \#E_2(\mathbb{Q})[\hat{\varphi}]) \cdot \#\varphi(\operatorname{Sha}(E_1))`.
-/
theorem bsdQuotient_mul_card_selmerGroup_dual [Finite E₁.sha] [Finite E₂.sha]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    E₁.bsdQuotient *
        (Nat.card (φ.dual.selmerGroup τ) * Nat.card (Hom.ofIsogeny φ).pointMapHom.ker *
          (φ.kummerRatioProduct : ℝ)) *
        Nat.card (Hom.ofIsogeny φ.dual).shaMap.range =
      E₂.bsdQuotient *
        (Nat.card (φ.selmerGroup τ) * Nat.card (Hom.ofIsogeny φ.dual).pointMapHom.ker) *
        Nat.card (Hom.ofIsogeny φ).shaMap.range := by
  have hbase := φ.bsdQuotient_mul_card_sha_mul_kummerRatioProduct_mul_kummerRatio_dual
  have hsha₁ : (Nat.card E₁.sha : ℝ) =
      Nat.card (φ.shafarevichTateGroupKer τ) * Nat.card (Hom.ofIsogeny φ).shaMap.range := by
    exact_mod_cast φ.card_sha_eq_card_shafarevichTateGroupKer_mul τ
  have hsha₂ : (Nat.card E₂.sha : ℝ) =
      Nat.card (φ.dual.shafarevichTateGroupKer τ) *
        Nat.card (Hom.ofIsogeny φ.dual).shaMap.range := by
    exact_mod_cast φ.dual.card_sha_eq_card_shafarevichTateGroupKer_mul τ
  have hsel₁ : (Nat.card (φ.selmerGroup τ) : ℝ) =
      (Hom.ofIsogeny φ).pointMapHom.range.index * Nat.card (φ.shafarevichTateGroupKer τ) := by
    exact_mod_cast φ.card_selmerGroup τ
  have hsel₂ : (Nat.card (φ.dual.selmerGroup τ) : ℝ) =
      (Hom.ofIsogeny φ.dual).pointMapHom.range.index *
        Nat.card (φ.dual.shafarevichTateGroupKer τ) := by
    exact_mod_cast φ.dual.card_selmerGroup τ
  rw [hsel₁, hsel₂, ← kummerRatio_mul_card_ker_real φ, ← kummerRatio_mul_card_ker_real φ.dual]
  rw [hsha₁, hsha₂] at hbase
  linear_combination
    (Nat.card (Hom.ofIsogeny φ).pointMapHom.ker *
      Nat.card (Hom.ofIsogeny φ.dual).pointMapHom.ker : ℝ) * hbase

/-- *Cassels' reduction of isogeny invariance of the BSD quotient*:
{lean}`E₁.bsdQuotient = E₂.bsdQuotient` follows from the global Selmer ratio formula and the
equality of image orders
$`\#\varphi(\operatorname{Sha}(E_1)) = \#\hat{\varphi}(\operatorname{Sha}(E_2))` for any family
{lean}`τ` of embeddings of separable closures over the places of $`\mathbb{Q}`. -/
theorem bsdQuotient_eq_of_card_selmerGroup_and_card_range_shaMap
    [Finite E₁.sha] [Finite E₂.sha] (φ : Isogeny E₁.toAffine E₂.toAffine)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel : (Nat.card (φ.selmerGroup τ) : ℚ) * Nat.card (Hom.ofIsogeny φ.dual).pointMapHom.ker =
      Nat.card (φ.dual.selmerGroup τ) * Nat.card (Hom.ofIsogeny φ).pointMapHom.ker *
        φ.kummerRatioProduct)
    (hsha : Nat.card (Hom.ofIsogeny φ).shaMap.range =
      Nat.card (Hom.ofIsogeny φ.dual).shaMap.range) :
    E₁.bsdQuotient = E₂.bsdQuotient := by
  have h := φ.bsdQuotient_mul_card_selmerGroup_dual τ
  have hselR :
      (Nat.card (φ.selmerGroup τ) : ℝ) * Nat.card (Hom.ofIsogeny φ.dual).pointMapHom.ker =
        Nat.card (φ.dual.selmerGroup τ) * Nat.card (Hom.ofIsogeny φ).pointMapHom.ker *
          (φ.kummerRatioProduct : ℝ) := by
    exact_mod_cast hsel
  have : Finite (φ.selmerGroup τ) := φ.finite_selmerGroup_place τ
  have : Finite (Hom.ofIsogeny φ.dual).pointMapHom.ker :=
    (Hom.ofIsogeny φ.dual).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero φ.dual)
  have hpos₁ :
      (0 : ℝ) < Nat.card (φ.selmerGroup τ) * Nat.card (Hom.ofIsogeny φ.dual).pointMapHom.ker :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
  have hpos₂ : (0 : ℝ) < Nat.card (Hom.ofIsogeny φ).shaMap.range :=
    Nat.cast_pos.2 Nat.card_pos
  rw [← hselR, ← hsha] at h
  exact mul_right_cancel₀ hpos₁.ne' (mul_right_cancel₀ hpos₂.ne' h)

/-- *The weak Birch–Swinnerton-Dyer conjecture is an isogeny invariant*: isogenous elliptic
curves over $`\mathbb{Q}` share their $`L`-function and their Mordell–Weil rank. -/
theorem weakBirchSwinnertonDyer_iff (φ : Isogeny E₁.toAffine E₂.toAffine) :
    E₁.WeakBirchSwinnertonDyer ↔ E₂.WeakBirchSwinnertonDyer := by
  have hL : E₁.LFunction = E₂.LFunction := φ.LFunction_eq
  have hrank : Module.finrank ℤ E₁.toAffine.Point = Module.finrank ℤ E₂.toAffine.Point := by
    rw [← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₁.toAffine.Point) le_rfl,
      ← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₂.toAffine.Point) le_rfl]
    exact Hom.finrank_pointModTorsion_eq (f := Hom.ofIsogeny φ) (Hom.ofIsogeny_ne_zero φ)
  have imp {A B : WeierstrassCurve ℚ} [A.IsElliptic] [B.IsElliptic]
      (hL' : A.LFunction = B.LFunction)
      (hrank' : Module.finrank ℤ A.toAffine.Point = Module.finrank ℤ B.toAffine.Point)
      (hA : A.WeakBirchSwinnertonDyer) : B.WeakBirchSwinnertonDyer := by
    refine ⟨?_, fun F U hF hU ↦ ?_⟩
    · rw [← hL']
      exact hA.exists_isContinuationOn
    · rw [← hrank']
      exact hA.analyticOrderAt_eq_finrank (by rwa [hL']) hU
  exact ⟨imp hL hrank, imp hL.symm hrank.symm⟩

/-- *Isogeny invariance of the full Birch–Swinnerton-Dyer conjecture reduces to equality of the BSD
quotients*: isogenous elliptic curves over $`\mathbb{Q}` already share their $`L`-function,
Mordell–Weil rank, and finiteness of $`\operatorname{Sha}`. -/
theorem birchSwinnertonDyer_iff_of_bsdQuotient_eq (φ : Isogeny E₁.toAffine E₂.toAffine)
    (h : ∀ [Finite E₁.sha] [Finite E₂.sha], E₁.bsdQuotient = E₂.bsdQuotient) :
    E₁.BirchSwinnertonDyer ↔ E₂.BirchSwinnertonDyer := by
  have hL : E₁.LFunction = E₂.LFunction := φ.LFunction_eq
  have hsha : Finite E₁.sha ↔ Finite E₂.sha :=
    (Hom.ofIsogeny φ).finite_sha_iff (Hom.ofIsogeny_ne_zero φ)
  have imp {A B : WeierstrassCurve ℚ} [A.IsElliptic] [B.IsElliptic]
      (hL' : A.LFunction = B.LFunction)
      (hweak : A.WeakBirchSwinnertonDyer → B.WeakBirchSwinnertonDyer)
      (hsha' : Finite A.sha → Finite B.sha)
      (hq : ∀ [Finite A.sha] [Finite B.sha], A.bsdQuotient = B.bsdQuotient)
      (hA : A.BirchSwinnertonDyer) : B.BirchSwinnertonDyer := by
    have := hA.finite_sha
    have : Finite B.sha := hsha' inferInstance
    refine { hweak hA.toWeakBirchSwinnertonDyer with leadingCoeff_eq_bsdQuotient := ?_ }
    intro F U hF hU
    rw [← hq]
    exact hA.leadingCoeff_eq_bsdQuotient (by rwa [hL']) hU
  exact ⟨imp hL φ.weakBirchSwinnertonDyer_iff.1 hsha.1 h,
    imp hL.symm φ.weakBirchSwinnertonDyer_iff.2 hsha.2 fun {_ _} ↦ h.symm⟩

/-- *Degree-one isogenies preserve the Birch–Swinnerton-Dyer quotient* when the Shafarevich–Tate
groups are finite. -/
theorem bsdQuotient_eq_of_degree_eq_one [Finite E₁.sha] [Finite E₂.sha]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hφ : φ.degree = 1) :
    E₁.bsdQuotient = E₂.bsdQuotient := by
  have h := φ.bsdQuotient_mul_card_sha_mul_kummerRatioProduct_mul_kummerRatio_dual
  have hsha : Nat.card E₁.sha = Nat.card E₂.sha :=
    (Hom.ofIsogeny φ).card_sha_eq_of_degree_eq_one (by rw [Hom.degree_ofIsogeny, hφ])
  have hk₁ : φ.kummerRatio = 1 := kummerRatio_eq_one_of_degree_eq_one φ hφ
  have hk₂ : φ.dual.kummerRatio = 1 :=
    kummerRatio_eq_one_of_degree_eq_one φ.dual (by rw [degree_dual, hφ])
  have hkp : φ.kummerRatioProduct = 1 := kummerRatioProduct_eq_one_of_degree_eq_one φ hφ
  rw [hk₁, hk₂, hkp, hsha] at h
  simp only [Rat.cast_one, mul_one] at h
  have hpos : (Nat.card E₂.sha : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_right_cancel₀ hpos h

/-- *Degree-one isogenies unconditionally preserve the Birch–Swinnerton-Dyer conjecture.* -/
theorem birchSwinnertonDyer_iff_of_degree_eq_one (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hφ : φ.degree = 1) : E₁.BirchSwinnertonDyer ↔ E₂.BirchSwinnertonDyer :=
  birchSwinnertonDyer_iff_of_bsdQuotient_eq φ fun {_ _} ↦ φ.bsdQuotient_eq_of_degree_eq_one hφ

end BSDQuotient

section Regulator

variable {F : Type*} [Field F] [DecidableEq F] [AdmissibleAbsValues F]
  {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
  [Module.Finite ℤ (PointModTorsion W₁.toAffine)] [Module.Finite ℤ (PointModTorsion W₂.toAffine)]
  {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
  (τ : ∀ i, SeparableClosure F →ₐ[F] SeparableClosure (L i))
  (ψ : Isogeny W₁.toAffine W₂.toAffine)
  [Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
  [Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W₂.toAffine.FunctionField]

/-- *The regulator, Sha-kernel and torsion factors along an isogeny*: for a separable isogeny
$`\psi : W_1 \to W_2` with separable dual $`\hat{\psi}`,

  $`\operatorname{Reg}(W_1) \cdot \#\operatorname{Sha}(W_1)[\psi] / \#W_1(F)_{\mathrm{tors}}^2 \cdot (\#\operatorname{Sel}_{\hat{\psi}} / \#W_2(F)[\hat{\psi}]) = (\#\operatorname{Sel}_\psi / \#W_1(F)[\psi]) \cdot \operatorname{Reg}(W_2) \cdot \#\operatorname{Sha}(W_2)[\hat{\psi}] / \#W_2(F)_{\mathrm{tors}}^2`,

where $`W_1(F)[\psi]` is the kernel of {lean}`ψ` on rational points and
$`\operatorname{Sha}(W_1)[\psi]` its kernel on Shafarevich–Tate groups. Orders are read as $`0` when
infinite. -/
theorem regulator_mul_card_shafarevichTateGroupKer_div_card_torsion_sq_mul_card_selmerGroup_dual_eq
    : regulator W₁.toAffine * Nat.card (ψ.shafarevichTateGroupKer τ) /
          Nat.card (AddCommGroup.torsion W₁.toAffine.Point) ^ 2 *
        (Nat.card (ψ.dual.selmerGroup τ) / Nat.card (ofIsogeny ψ.dual).pointMapHom.ker) =
      Nat.card (ψ.selmerGroup τ) / Nat.card (ofIsogeny ψ).pointMapHom.ker *
        (regulator W₂.toAffine * Nat.card (ψ.dual.shafarevichTateGroupKer τ) /
          Nat.card (AddCommGroup.torsion W₂.toAffine.Point) ^ 2) := by
  have h := Hom.regulator_div_card_torsion_sq_mul_index_dual_div_card_ker_eq
    (Hom.ofIsogeny_ne_zero ψ)
  rw [Hom.dual_ofIsogeny] at h
  rw [card_selmerGroup ψ τ, card_selmerGroup ψ.dual τ]
  push_cast
  linear_combination (Nat.card (ψ.shafarevichTateGroupKer τ) : ℝ) *
    Nat.card (ψ.dual.shafarevichTateGroupKer τ) * h

/-- *The regulator, Sha and torsion factors along an isogeny killing Sha*: if a separable isogeny
$`\psi : W_1 \to W_2` with separable dual $`\hat{\psi}` induces the zero map on Shafarevich–Tate
groups, as does $`\hat{\psi}`, then

  $`\operatorname{Reg}(W_1) \cdot \#\operatorname{Sha}(W_1) / \#W_1(F)_{\mathrm{tors}}^2 \cdot (\#\operatorname{Sel}_{\hat{\psi}} / \#W_2(F)[\hat{\psi}]) = (\#\operatorname{Sel}_\psi / \#W_1(F)[\psi]) \cdot \operatorname{Reg}(W_2) \cdot \#\operatorname{Sha}(W_2) / \#W_2(F)_{\mathrm{tors}}^2`,

where $`W_1(F)[\psi]` is the kernel of {lean}`ψ` on rational points. Orders are read as $`0` when
infinite. -/
theorem regulator_mul_card_shafarevichTateGroup_div_card_torsion_sq_mul_card_selmerGroup_dual_eq
    (h₁ : (ofIsogeny ψ).shafarevichTateMap τ = 0)
    (h₂ : (ofIsogeny ψ.dual).shafarevichTateMap τ = 0) :
    regulator W₁.toAffine * Nat.card (W₁.shafarevichTateGroup τ) /
          Nat.card (AddCommGroup.torsion W₁.toAffine.Point) ^ 2 *
        (Nat.card (ψ.dual.selmerGroup τ) / Nat.card (ofIsogeny ψ.dual).pointMapHom.ker) =
      Nat.card (ψ.selmerGroup τ) / Nat.card (ofIsogeny ψ).pointMapHom.ker *
        (regulator W₂.toAffine * Nat.card (W₂.shafarevichTateGroup τ) /
          Nat.card (AddCommGroup.torsion W₂.toAffine.Point) ^ 2) := by
  have h :=
    regulator_mul_card_shafarevichTateGroupKer_div_card_torsion_sq_mul_card_selmerGroup_dual_eq τ ψ
  rwa [shafarevichTateGroupKer_eq_ker_shafarevichTateMap,
    shafarevichTateGroupKer_eq_ker_shafarevichTateMap, AddMonoidHom.ker_eq_top_iff.2 h₁,
    AddMonoidHom.ker_eq_top_iff.2 h₂, AddSubgroup.card_top, AddSubgroup.card_top] at h

end Regulator

section Rat

variable {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic] [Finite E₁.sha]
  [Finite E₂.sha]
  (τ : ∀ v : GlobalNumberFields.Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- *The ratio of Birch–Swinnerton-Dyer quotients along an isogeny killing Sha*: let {lean}`E₁` and
{lean}`E₂` be elliptic curves over $`\mathbb{Q}` with finite Shafarevich–Tate groups. If an isogeny
$`\psi : E_1 \to E_2` and its dual $`\hat{\psi}` induce the zero map on Shafarevich–Tate groups,
then

  $`\operatorname{BSD}(E_1) / \operatorname{BSD}(E_2) = (\#\operatorname{Sel}_\psi / \#\operatorname{Sel}_{\hat{\psi}}) / (\#E_1(\mathbb{Q})[\psi] / \#E_2(\mathbb{Q})[\hat{\psi}]) \cdot (\Omega(E_1) \cdot \prod_p c_p(E_1)) / (\Omega(E_2) \cdot \prod_p c_p(E_2))`,

with $`\Omega` the real period of a global minimal equation and $`c_p` the local Tamagawa numbers.
The Selmer groups are cut out at every place of $`\mathbb{Q}`. -/
theorem bsdQuotient_div_bsdQuotient (ψ : Isogeny E₁.toAffine E₂.toAffine)
    (h₁ : (ofIsogeny ψ).shaMap = 0)
    (h₂ : (ofIsogeny ψ.dual).shaMap = 0) :
    E₁.bsdQuotient / E₂.bsdQuotient =
      (Nat.card (ψ.selmerGroup τ) / Nat.card (ψ.dual.selmerGroup τ)) /
          (Nat.card (ofIsogeny ψ).pointMapHom.ker / Nat.card (ofIsogeny ψ.dual).pointMapHom.ker) *
        (E₁.minimalRealPeriod * E₁.tamagawaProduct (R := ℤ) /
          (E₂.minimalRealPeriod * E₂.tamagawaProduct (R := ℤ))) := by
  have h := ψ.bsdQuotient_mul_card_selmerGroup_dual τ
  have hr₁ : Nat.card (ofIsogeny ψ).shaMap.range = 1 := by
    rw [h₁, AddMonoidHom.range_zero, AddSubgroup.card_bot]
  have hr₂ : Nat.card (ofIsogeny ψ.dual).shaMap.range = 1 := by
    rw [h₂, AddMonoidHom.range_zero, AddSubgroup.card_bot]
  rw [hr₁, hr₂, Nat.cast_one, mul_one, mul_one, kummerRatioProduct_eq_div] at h
  have := ψ.dual.finite_selmerGroup_place τ
  have := (ofIsogeny ψ).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero ψ)
  have := (ofIsogeny ψ.dual).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero ψ.dual)
  have := E₁.minimalRealPeriod_pos
  have := E₂.minimalRealPeriod_pos
  have := E₁.tamagawaProduct_pos (R := ℤ)
  have := E₂.tamagawaProduct_pos (R := ℤ)
  have := E₂.bsdQuotient_pos
  have : 0 < Nat.card (ψ.dual.selmerGroup τ) := Nat.card_pos
  have : 0 < Nat.card (ofIsogeny ψ).pointMapHom.ker := Nat.card_pos
  have : 0 < Nat.card (ofIsogeny ψ.dual).pointMapHom.ker := Nat.card_pos
  field_simp at h ⊢
  linear_combination h

/-- *The ratio of Birch–Swinnerton-Dyer quotients along an isogeny*: let {lean}`E₁` and {lean}`E₂`
be elliptic curves over $`\mathbb{Q}` with finite Shafarevich–Tate groups. For every nonzero
morphism $`f : E_1 \to E_2`, the multiple $`\psi = \#\operatorname{Sha}(E_2) \bullet f` is an
isogeny along which

  $`\operatorname{BSD}(E_1) / \operatorname{BSD}(E_2) = (\#\operatorname{Sel}_\psi / \#\operatorname{Sel}_{\hat{\psi}}) / (\#E_1(\mathbb{Q})[\psi] / \#E_2(\mathbb{Q})[\hat{\psi}]) \cdot (\Omega(E_1) \cdot \prod_p c_p(E_1)) / (\Omega(E_2) \cdot \prod_p c_p(E_2))`.

So $`\operatorname{BSD}(E_1) = \operatorname{BSD}(E_2)` holds exactly when

  $`\#\operatorname{Sel}_\psi / \#\operatorname{Sel}_{\hat{\psi}} = (\#E_1(\mathbb{Q})[\psi] / \#E_2(\mathbb{Q})[\hat{\psi}]) \cdot (\Omega(E_2) \cdot \prod_p c_p(E_2)) / (\Omega(E_1) \cdot \prod_p c_p(E_1))`.
-/
theorem Hom.exists_isogeny_bsdQuotient_div_bsdQuotient {f : Hom E₁.toAffine E₂.toAffine}
    (hf : f ≠ 0) :
    ∃ ψ : Isogeny E₁.toAffine E₂.toAffine, ofIsogeny ψ = Nat.card E₂.sha • f ∧
      E₁.bsdQuotient / E₂.bsdQuotient =
        (Nat.card (ψ.selmerGroup τ) / Nat.card (ψ.dual.selmerGroup τ)) /
            (Nat.card (ofIsogeny ψ).pointMapHom.ker /
              Nat.card (ofIsogeny ψ.dual).pointMapHom.ker) *
          (E₁.minimalRealPeriod * E₁.tamagawaProduct (R := ℤ) /
            (E₂.minimalRealPeriod * E₂.tamagawaProduct (R := ℤ))) := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := f.exists_isogeny_shaMap_eq_zero hf
  exact ⟨ψ, hψ, bsdQuotient_div_bsdQuotient τ ψ h₁ h₂⟩

end Rat

end TauCeti.Isogeny

namespace WeierstrassCurve.VariableChange

/-- *The Birch–Swinnerton-Dyer quotient is invariant under a change of Weierstrass variables*
when $`\operatorname{Sha}(E)` is finite. -/
@[simp]
theorem bsdQuotient_smul (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [Finite E.sha] :
    (C • E).bsdQuotient = E.bsdQuotient :=
  (TauCeti.Isogeny.bsdQuotient_eq_of_degree_eq_one
    (TauCeti.Isogeny.variableChangeIsogeny C rfl)
    (TauCeti.Isogeny.degree_variableChangeIsogeny C rfl)).symm

/-- *The Birch–Swinnerton-Dyer conjecture is invariant under a change of Weierstrass
variables.* -/
@[simp]
theorem birchSwinnertonDyer_smul_iff (C : VariableChange ℚ) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    (C • E).BirchSwinnertonDyer ↔ E.BirchSwinnertonDyer :=
  (TauCeti.Isogeny.birchSwinnertonDyer_iff_of_degree_eq_one
    (TauCeti.Isogeny.variableChangeIsogeny C rfl)
    (TauCeti.Isogeny.degree_variableChangeIsogeny C rfl)).symm

end WeierstrassCurve.VariableChange

end
