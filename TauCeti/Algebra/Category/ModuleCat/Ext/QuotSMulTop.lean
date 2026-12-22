/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.RingTheory.Regular.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}` out of the quotient by a regular element

Let $`f` be an element of a commutative ring $`R` that is regular on $`R`, that is, not a zero
divisor. Multiplication by $`f` gives the free resolution $`0 \to R \to R \to R / f R \to 0`
({name}`ModuleCat.smulShortComplex`), so for every $`R`-module $`X`,
$`\operatorname{Ext}(R / f R, X)` is computed by the two-term complex $`X \to X` of multiplication
by $`f`:

* $`\operatorname{Ext}^1(R / f R, X) \simeq X / f X` ({forward}`ModuleCat.extOneQuotSMulTopEquiv`),
  naturally in $`X` ({forward}`ModuleCat.extOneQuotSMulTopEquiv_comp_mk₀`);
* $`\operatorname{Ext}^n(R / f R, X) = 0` for $`n \ge 2`
  ({forward}`ModuleCat.ext_quotSMulTop_add_two_eq_zero`).

The class of $`x \in X` corresponds to the extension class of the resolution pushed forward along
$`R \to X`, $`r \mapsto r \cdot x` ({forward}`ModuleCat.extOneQuotSMulTopEquiv_symm_mk`). Over
$`\mathbb{Z}` and with $`f = n \ne 0`, this is
$`\operatorname{Ext}^1(\mathbb{Z} / n, \mathbb{Z}) \simeq \mathbb{Z} / n`, the computation behind
the $`\operatorname{Ext}` term of the universal coefficient theorem for groups with cyclic torsion.

## Main results

* {forward}`ModuleCat.extOneQuotSMulTopEquiv`: an $`R`-linear equivalence
  $`\operatorname{Ext}^1(R / f R, X) \simeq_{R} X / f X` for $`f` regular on $`R`.
* {forward}`ModuleCat.extOneQuotSMulTopEquiv_comp_mk₀`: its naturality in $`X`.
* {forward}`ModuleCat.ext_quotSMulTop_add_two_eq_zero`: $`\operatorname{Ext}^{n+2}(R / f R, X) = 0`
  for $`f` regular on $`R`.

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 3.3 ($`\operatorname{Ext}` from a
  projective presentation).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Pointwise

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {f : R}

/-- Under evaluation at $`1`, the maps $`R \to X` that factor through multiplication by {lean}`f`
are the elements of $`f X`. -/
private theorem map_homSelfLinearEquiv_range (X : ModuleCat.{u} R) (f : R) :
    (Linear.leftComp R X (smulShortComplex (of R R) f).f).range.map
        (homSelfLinearEquiv R X).toLinearMap = f • (⊤ : Submodule R X) := by
  have key (g : of R R ⟶ X) :
      homSelfLinearEquiv R X ((f • 𝟙 (of R R)) ≫ g) = f • homSelfLinearEquiv R X g := by
    rw [Linear.smul_comp, Category.id_comp, map_smul]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range, Linear.leftComp_apply,
    smulShortComplex_f_eq_smul_id, LinearEquiv.coe_toLinearMap,
    Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨homSelfLinearEquiv R X g, (key g).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨(homSelfLinearEquiv R X).symm y, rfl⟩, by rw [key, LinearEquiv.apply_symm_apply]⟩

/-- *$`\operatorname{Ext}^1` against $`R / f R`.* For an element {lean}`f` of {lean}`R` regular on
{lean}`R`, $`\operatorname{Ext}^1(R / f R, X)` is $`X / f X`. The class of $`x` is the extension
class of $`0 \to R \to R \to R / f R \to 0` pushed forward along $`r \mapsto r \cdot x`
({forward}`ModuleCat.extOneQuotSMulTopEquiv_symm_mk`). -/
def extOneQuotSMulTopEquiv (hf : IsSMulRegular R f) (X : ModuleCat.{u} R) :
    Ext.{u} (of R (QuotSMulTop f R)) X 1 ≃ₗ[R] QuotSMulTop f X :=
  (TauCeti.homCokernelEquivExt R (hf.smulShortComplex_shortExact (M := of R R)) X).symm.trans
    (Submodule.Quotient.equiv _ _ (homSelfLinearEquiv R X) (map_homSelfLinearEquiv_range X f))

/-- {name}`ModuleCat.extOneQuotSMulTopEquiv` sends the extension class of
$`0 \to R \to R \to R / f R \to 0` pushed forward along $`g : R \to X` to the class of {lean}`g 1`.
-/
@[simp]
theorem extOneQuotSMulTopEquiv_extClass_comp (hf : IsSMulRegular R f) {X : ModuleCat.{u} R}
    (g : of R R ⟶ X) :
    extOneQuotSMulTopEquiv hf X
        ((hf.smulShortComplex_shortExact (M := of R R)).extClass.comp (Ext.mk₀ g) (add_zero 1)) =
      Submodule.Quotient.mk (g.hom 1) := by
  -- `simp` does not find `homCokernelEquivExt_symm_comp_mk₀` here, as the goal writes the terms
  -- of `smulShortComplex (of R R) f` as `of R R`; unfolding `smulShortComplex` makes the
  -- remaining quotient classes match.
  rw [extOneQuotSMulTopEquiv, LinearEquiv.trans_apply, TauCeti.homCokernelEquivExt_symm_comp_mk₀]
  simp [smulShortComplex]

/-- The inverse of {name}`ModuleCat.extOneQuotSMulTopEquiv` sends the class of {lean}`x` to the
extension class of $`0 \to R \to R \to R / f R \to 0` pushed forward along $`r \mapsto r \cdot x`.
-/
theorem extOneQuotSMulTopEquiv_symm_mk (hf : IsSMulRegular R f) (X : ModuleCat.{u} R) (x : X) :
    (extOneQuotSMulTopEquiv hf X).symm (Submodule.Quotient.mk x) =
      (hf.smulShortComplex_shortExact (M := of R R)).extClass.comp
        (Ext.mk₀ (ofHom (LinearMap.toSpanSingleton R X x))) (add_zero 1) := by
  rw [LinearEquiv.symm_apply_eq, extOneQuotSMulTopEquiv_extClass_comp]
  simp

/-- *Naturality.* The identification $`\operatorname{Ext}^1(R / f R, X) \simeq X / f X` is natural
in {lean}`X`: a map $`g : X \longrightarrow Y` acts on $`\operatorname{Ext}^1` by postcomposition
and on $`X / f X` by {name}`QuotSMulTop.map`. -/
theorem extOneQuotSMulTopEquiv_comp_mk₀ (hf : IsSMulRegular R f) {X Y : ModuleCat.{u} R}
    (g : X ⟶ Y) (e : Ext.{u} (of R (QuotSMulTop f R)) X 1) :
    extOneQuotSMulTopEquiv hf Y (e.comp (Ext.mk₀ g) (add_zero 1)) =
      QuotSMulTop.map f g.hom (extOneQuotSMulTopEquiv hf X e) := by
  obtain ⟨y, rfl⟩ := (extOneQuotSMulTopEquiv hf X).symm.surjective e
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    simp [extOneQuotSMulTopEquiv_symm_mk, Ext.comp_assoc_of_second_deg_zero]

/-- *Vanishing of higher {name}`Ext`.* For an element {lean}`f` of {lean}`R` regular on {lean}`R`,
$`\operatorname{Ext}^n(R / f R, X) = 0` for $`n \ge 2`. -/
theorem ext_quotSMulTop_add_two_eq_zero (hf : IsSMulRegular R f) (X : ModuleCat.{u} R) (n : ℕ)
    (e : Ext.{u} (of R (QuotSMulTop f R)) X (n + 2)) : e = 0 :=
  (hf.smulShortComplex_shortExact (M := of R R)).ext_X₃_eq_zero_of_ext_X₁_eq_zero
    (fun _ ↦ Ext.eq_zero_of_projective _) e

end ModuleCat
