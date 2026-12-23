/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
-- supplies the `FaithfulSMul PGL(2, ℝ) ℍ` instance behind the projective faithfulness
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Algebra.Group.Subgroup.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{PSL}(2)` actions on the upper half-plane

The projective special linear groups $`\operatorname{PSL}(2, \mathbb{Z})` and
$`\operatorname{PSL}(2, \mathbb{R})` (quotients of $`\operatorname{SL}(2, \cdot)` by their centers
$`\{\pm I\}`) act faithfully on the upper half-plane $`\mathbb{H}`. The
$`\operatorname{PSL}(2, \mathbb{R})`-action is the central-quotient descent of the
$`\operatorname{SL}(2, R)`-action, uniformly in the coefficients; it agrees with Mathlib's
$`\operatorname{PGL}(2, \mathbb{R})`-action along
{name (full := Matrix.ProjectiveSpecialLinearGroup.toPGL)}`toPGL`
({forward (full := UpperHalfPlane.toPGL_smul)}`toPGL_smul`) and with the
$`\operatorname{PSL}(2, \mathbb{Z})`-action along the injective descent {name}`psl2zToPSL2R` from
TauCeti/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean. The actions are measurable and
preserve the invariant measure {lean}`open MeasureTheory UpperHalfPlane in (volume : Measure ℍ)`
(inherited from Mathlib's $`\operatorname{GL}(2, \mathbb{R})`-invariance).

## Main results

* {forward}`UpperHalfPlane.smul_eq_self_of_mem_center` — the center of $`\operatorname{SL}(2, R)`
  acts trivially, for any coefficients mapping to $`\mathbb{R}`.
* {forward}`UpperHalfPlane.instMulActionPSL2` — the $`\operatorname{PSL}(2, R)`-action for any
  coefficients mapping to $`\mathbb{R}`, descending the $`\operatorname{SL}(2, R)`-action along the
  central quotient, with the representative compatibility
  {forward (full := UpperHalfPlane.pslMk_smul)}`pslMk_smul` and its pointwise-image form
  {forward}`Matrix.SpecialLinearGroup.pslMk_smul_set`.
* {forward}`Subgroup.exists_mem_forall_smul_eq_of_le_map` and
  {forward}`Subgroup.exists_smul_mem_iff_mem_smul_set_of_map_eq` — a subgroup of
  $`\operatorname{PSL}(2, R)` lying in the image of $`\Gamma' \le \operatorname{SL}(2, R)` acts
  through lifts in $`\Gamma'`, so its orbits meet $`W` exactly over the saturation
  $`\Gamma' \cdot W`.
* {name}`FaithfulSMul` instances for $`\operatorname{PSL}(2, \mathbb{Z})` and
  $`\operatorname{PSL}(2, \mathbb{R})` on $`\mathbb{H}`, restricting Mathlib's faithful
  $`\operatorname{PGL}(2, \mathbb{R})`-action along the injective
  {name (full := Matrix.ProjectiveSpecialLinearGroup.toPGL)}`toPGL` and {name}`psl2zToPSL2R`.
* {name (full := MeasureTheory.SMulInvariantMeasure)}`SMulInvariantMeasure` instances for
  $`\operatorname{SL}(2, R)` and $`\operatorname{PSL}(2, R)` (any coefficients mapping to
  $`\mathbb{R}`) on $`(\mathbb{H}, \operatorname{volume})`.
* {forward}`UpperHalfPlane.psl2zToPSL2R_smul` and {forward}`UpperHalfPlane.sl2zToPSL2R_smul` — the
  integral actions factor through the $`\operatorname{PSL}(2, \mathbb{R})`-action along
  {name}`psl2zToPSL2R` and {name}`sl2zToPSL2R`.
* {forward}`Subgroup.exists_upperHalfPlane_notMem_orbit` — every orbit of a countable subgroup of
  $`\operatorname{PSL}(2, \mathbb{R})` misses a point of the upper half-plane.
* {forward}`Subgroup.orbitRel_map_sl2zToPSL2R_iff` — the orbits of the image in
  $`\operatorname{PSL}(2, \mathbb{R})` of a subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`
  are the orbits of $`\Gamma`.
* {forward}`Subgroup.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff` — a function on $`\mathbb{H}` is
  invariant under that image exactly when it is invariant under $`\Gamma`.
* {forward}`Matrix.GLPos.toPSL_smul` — the det-normalized projective representative
  {name}`Matrix.GLPos.toPSL` $`g` of a $`\operatorname{GL}(2, \mathbb{R})^+` element acts on
  $`\mathbb{H}` exactly as the original element.
* {forward}`TauCeti.ModularGroup.coe_T_zpow_smul` — the integral powers of $`T` act by horizontal
  translations.
* {forward}`TauCeti.UpperHalfPlane.pslS_smul` — {name}`TauCeti.pslS` (the
  $`\operatorname{PSL}(2, \mathbb{R})` image of {name}`ModularGroup.S`) acts on $`\mathbb{H}` as
  {name}`ModularGroup.S` does; {forward (full := TauCeti.UpperHalfPlane.re_pslS_smul)}`re_pslS_smul`
  gives its effect on the real part, up to the {name (full := Complex.normSq)}`normSq` factor.
* {forward}`TauCeti.UpperHalfPlane.exists_psl_smul_eq_iff_mem_range`: an element of
  $`\operatorname{PGL}(2, \mathbb{R})` acts on $`\mathbb{H}` as an element of
  $`\operatorname{PSL}(2, \mathbb{R})` exactly when it lies in the image of
  {name (full := Matrix.ProjectiveSpecialLinearGroup.toPGL)}`toPGL`.

Ported from the AINTLIB LeanModularForms project (LeanModularForms/Modularforms/PSL2Action.lean);
the AINTLIB Jacobian computation of $`\operatorname{SL}(2, \mathbb{Z})`-invariance of the hyperbolic
measure is *not* ported — Mathlib's
{lean}`open MeasureTheory Matrix UpperHalfPlane in SMulInvariantMeasure (GL (Fin 2) ℝ) ℍ volume`
subsumes it, and all invariance instances here descend from it.

## References

* \[DS\] Diamond–Shurman, _A First Course in Modular Forms_, §5.4
* \[Shi\] Shimura, _Arithmetic Theory of Automorphic Functions_, §1.5
* The AINTLIB LeanModularForms project,
  {url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`
  (Modularforms/PSL2Action.lean)
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise

open ModularGroup UpperHalfPlane Matrix.SpecialLinearGroup MeasureTheory

namespace UpperHalfPlane

variable {R : Type*} [CommRing R] [Algebra R ℝ]

/-- Each special linear transformation acts continuously on the upper half-plane. -/
instance : ContinuousConstSMul SL(2, R) ℍ where
  continuous_const_smul g := by
    -- the `SL(2, R)`-action on `ℍ` is `MulAction.compHom` along `mapGL ℝ`
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ g)

/-- $`\operatorname{SL}(2, R)` preserves the invariant measure on $`\mathbb{H}` for any coefficients
mapping to $`\mathbb{R}`; the action factors through $`\operatorname{GL}(2, \mathbb{R})`, whose
invariance is Mathlib's. -/
instance : SMulInvariantMeasure SL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    -- as above, rewrite through the `compHom` definition of the action
    simp only [MulAction.compHom_smul_def]
    exact (measurePreserving_smul (mapGL ℝ g) volume).measure_preimage hs.nullMeasurableSet

/-- Central elements of $`\operatorname{SL}(2, R)` fix every point of $`\mathbb{H}`, for any
coefficients mapping to $`\mathbb{R}`: they are the scalar matrices $`r \cdot 1` with $`r^2 = 1`,
and nonzero-scalar matrices act as the identity Möbius transformation. -/
@[simp]
theorem smul_eq_self_of_mem_center (c : SL(2, R)) (hc : c ∈ Subgroup.center SL(2, R))
    (τ : ℍ) : c • τ = τ := by
  obtain ⟨r, _, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  -- the representative acts as the nonzero scalar matrix `algebraMap R ℝ r • 1`, which is
  -- the identity Möbius transformation
  have h1 : mapGL ℝ c • τ = (1 : GL (Fin 2) ℝ) • τ := by
    refine smul_eq_smul_of_coe_eq_smul (c := algebraMap R ℝ r) ?_ τ
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    ext i j
    simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      ← hrc, Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply,
      apply_ite (algebraMap R ℝ)]
  -- rewrite the action through its `compHom` definition
  rw [MulAction.compHom_smul_def, h1, one_smul]

/-- The $`\operatorname{PSL}(2, R)`-action on $`\mathbb{H}` for any coefficients mapping to
$`\mathbb{R}`: the descent of the $`\operatorname{SL}(2, R)`-action along the central quotient,
well-defined since central elements fix every point ({name}`smul_eq_self_of_mem_center`). The
underlying permutation homomorphism is recoverable as {name}`MulAction.toPermHom`. -/
noncomputable instance instMulActionPSL2 : MulAction PSL(2, R) ℍ :=
  MulAction.compHom ℍ <| QuotientGroup.lift (Subgroup.center SL(2, R))
    (MulAction.toPermHom SL(2, R) ℍ) fun c hc ↦ Equiv.ext fun τ ↦ by
      simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
        using smul_eq_self_of_mem_center c hc τ

/-- The $`\operatorname{PSL}(2, R)` action of a representative coincides with the
$`\operatorname{SL}(2, R)` action. -/
@[simp]
theorem pslMk_smul (g : SL(2, R)) (τ : ℍ) : (↑g : PSL(2, R)) • τ = g • τ := (rfl)

/-- *The $`\operatorname{PSL}(2, R)`-action on subsets of $`\mathbb{H}` is the
$`\operatorname{SL}(2, R)`-action of any representative*, the pointwise-image counterpart of
{name}`UpperHalfPlane.pslMk_smul`. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.pslMk_smul_set (g : SL(2, R)) (S : Set ℍ) :
    (↑g : PSL(2, R)) • S = g • S :=
  Set.image_congr fun τ _ ↦ pslMk_smul g τ

/-- If $`\Gamma \le \operatorname{PSL}(2, R)` lies in the image of
$`\Gamma' \le \operatorname{SL}(2, R)`, then every element of {lean}`Γ` acts on $`\mathbb{H}` as one
of its lifts in {lean}`Γ'`. -/
theorem _root_.Subgroup.exists_mem_forall_smul_eq_of_le_map {Γ : Subgroup PSL(2, R)}
    {Γ' : Subgroup SL(2, R)} (hΓ : Γ ≤ Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, R))))
    (γ : Γ) : ∃ h ∈ Γ', ∀ τ : ℍ, h • τ = γ • τ := by
  obtain ⟨h, hh, hhγ⟩ := Subgroup.mem_map.mp (hΓ γ.property)
  exact ⟨h, hh, fun τ ↦ by rw [← pslMk_smul]; exact congrArg (· • τ) hhγ⟩

/-- If $`\Gamma \le \operatorname{PSL}(2, R)` is the image of
$`\Gamma' \le \operatorname{SL}(2, R)`, then a point of $`\mathbb{H}` is moved into {lean}`W` by an
element of {lean}`Γ` exactly when it lies in the saturation $`\Gamma' \cdot W`. -/
theorem _root_.Subgroup.exists_smul_mem_iff_mem_smul_set_of_map_eq {Γ : Subgroup PSL(2, R)}
    {Γ' : Subgroup SL(2, R)} (hΓ : Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, R))) = Γ)
    {W : Set ℍ} {τ : ℍ} : (∃ γ : Γ, γ • τ ∈ W) ↔ τ ∈ (Γ' : Set SL(2, R)) • W := by
  rw [Subgroup.mem_smul_set_iff_exists_smul_mem]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨h, hh, hhτ⟩ ↦ ⟨⟨h, hΓ ▸ Subgroup.mem_map_of_mem _ hh⟩, hhτ⟩⟩
  obtain ⟨h, hh, hhγ⟩ := Subgroup.exists_mem_forall_smul_eq_of_le_map hΓ.ge γ
  exact ⟨h, hh, (hhγ τ).symm ▸ hγ⟩

noncomputable instance : MeasurableConstSMul PSL(2, R) ℍ where
  measurable_const_smul g := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact measurable_const_smul a

/-- $`\operatorname{PSL}(2, R)` preserves the invariant measure on $`\mathbb{H}`, descending the
$`\operatorname{SL}(2, R)` invariance. -/
noncomputable instance : SMulInvariantMeasure PSL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact (measurePreserving_smul a (volume : Measure ℍ)).measure_preimage
      hs.nullMeasurableSet

/-- Mathlib's $`\operatorname{PGL}(2, \mathbb{R})`-action along {name}`toPGL` agrees with the
$`\operatorname{PSL}(2, \mathbb{R})`-action. -/
@[simp]
theorem toPGL_smul (g : PSL(2, ℝ)) (τ : ℍ) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [pslMk_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, pglMk_smul]
  -- the `SL(2, ℝ)`-action is definitionally the `GL(2, ℝ)`-action of the coercion;
  -- no rewriting lemma crosses this definitional boundary
  rfl

/-- The $`\operatorname{PSL}(2, \mathbb{R})`-action on $`\mathbb{H}` is faithful, through the
faithful $`\operatorname{PGL}(2, \mathbb{R})`-action and the injective {name}`toPGL`. -/
instance : FaithfulSMul PSL(2, ℝ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [toPGL_smul, toPGL_smul, h τ]

/-- The $`\operatorname{PSL}(2, \mathbb{Z})`-action factors through the
$`\operatorname{PSL}(2, \mathbb{R})`-action along the descent {name}`psl2zToPSL2R`. -/
@[simp]
theorem psl2zToPSL2R_smul (g : PSL(2, ℤ)) (τ : ℍ) : psl2zToPSL2R g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply, pslMk_smul, pslMk_smul]
  -- the `SL(2, ℤ)`-action and the cast `SL(2, ℝ)`-action are definitionally the
  -- `GL(2, ℝ)`-action of the common `mapGL ℝ` image
  rfl

/-- The $`\operatorname{SL}(2, \mathbb{Z})`-action factors through the
$`\operatorname{PSL}(2, \mathbb{R})`-action along {name}`sl2zToPSL2R`. -/
-- not `@[simp]`: `sl2zToPSL2R_apply` rewrites the left-hand side out of simp normal form
theorem sl2zToPSL2R_smul (g : SL(2, ℤ)) (τ : ℍ) : sl2zToPSL2R g • τ = g • τ := by
  rw [← psl2zToPSL2R_mk, psl2zToPSL2R_smul, pslMk_smul]

/-- The orbit of a point under a countable subgroup misses a point of the upper half-plane. -/
theorem _root_.Subgroup.exists_upperHalfPlane_notMem_orbit
    (Γ : Subgroup PSL(2, ℝ)) [Countable Γ] (w : ℍ) :
    ∃ z : ℍ, z ∉ MulAction.orbit Γ w := by
  by_contra! hall
  have hcount : (Set.univ : Set ℍ).Countable :=
    (Set.countable_range fun g : Γ ↦ g • w).mono fun z _ ↦ hall z
  -- the horizontal line `t ↦ t + I` embeds the uncountable `ℝ` into the upper half-plane
  have hinj : Function.Injective fun t : ℝ ↦ (⟨t + Complex.I, by simp⟩ : ℍ) := fun s t hst ↦ by
    simpa using congrArg (fun z : ℍ ↦ (z : ℂ).re) hst
  have : Countable ℍ := Set.countable_univ_iff.mp hcount
  exact not_countable (α := ℝ) hinj.countable

/-- *Orbits of the effective image of {lean}`Γ`* are the orbits of {lean}`Γ` itself: two points are
related exactly when an element of {lean}`Γ` carries one to the other. -/
theorem _root_.Subgroup.orbitRel_map_sl2zToPSL2R_iff (Γ : Subgroup SL(2, ℤ)) {z w : ℍ} :
    MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ z w ↔ ∃ g ∈ Γ, g • w = z := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, h⟩
    exact ⟨g, hg, by rwa [Subgroup.smul_def, sl2zToPSL2R_smul] at h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨sl2zToPSL2R g, Subgroup.mem_map_of_mem _ hg⟩,
      by rwa [Subgroup.smul_def, sl2zToPSL2R_smul]⟩

/-- *Invariance under the effective image of {lean}`Γ`.* A function on $`\mathbb{H}`, with values in
any type, is invariant under the image of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{R})` exactly when it is invariant under {lean}`Γ`. -/
theorem _root_.Subgroup.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff {α : Type*}
    (Γ : Subgroup SL(2, ℤ)) {f : ℍ → α} :
    (∀ g ∈ Γ.map sl2zToPSL2R, ∀ τ : ℍ, f (g • τ) = f τ) ↔ ∀ γ ∈ Γ, ∀ τ : ℍ, f (γ • τ) = f τ := by
  simp only [← SetLike.mem_coe, Subgroup.coe_map, Set.forall_mem_image, sl2zToPSL2R_smul]

/-- The $`\operatorname{PSL}(2, \mathbb{Z})`-action on $`\mathbb{H}` is faithful, through the
injective descent {name}`psl2zToPSL2R` and the faithfulness of the
$`\operatorname{PSL}(2, \mathbb{R})`-action. -/
instance : FaithfulSMul PSL(2, ℤ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    psl2zToPSL2R_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [psl2zToPSL2R_smul, psl2zToPSL2R_smul, h τ]

end UpperHalfPlane

namespace Matrix.GLPos

/-- Action equivariance: the projective representative {lean}`toPSL g` acts on $`\mathbb{H}` exactly
as {lean}`g` does, even though $`\det g` need not be $`1`. -/
@[simp]
theorem toPSL_smul (g : GL(2, ℝ)⁺) (τ : ℍ) : toPSL g • τ = g • τ := by
  rw [← UpperHalfPlane.toPGL_smul, toPGL_toPSL, UpperHalfPlane.pglMk_smul, Subgroup.mk_smul]

end Matrix.GLPos

namespace TauCeti.UpperHalfPlane

/-- {name}`pslS` acts on $`\mathbb{H}` as {name}`ModularGroup.S` does, i.e. as $`z \mapsto -1/z`. -/
theorem pslS_smul (τ : ℍ) : pslS • τ = _root_.ModularGroup.S • τ := by
  rw [pslS_def, psl2zToPSL2R_smul, pslMk_smul]

/-- {name}`pslS` reverses the sign of the real part, up to the norm-square factor. -/
theorem re_pslS_smul (τ : ℍ) : (pslS • τ : ℍ).re = -τ.re / Complex.normSq (τ : ℂ) := by
  rw [pslS_smul, _root_.ModularGroup.re_S_smul]

/-- Translating by {lean}`(g * pslS)⁻¹` negates the real part of the $`g^{-1}`-translate
$`w = g^{-1} \cdot z` and divides it by $`\operatorname{normSq}(w)`:
{lean}`∀ w : ℍ, w = g⁻¹ • z → ((g * pslS)⁻¹ • z).re = -w.re / Complex.normSq (w : ℂ)`. -/
theorem re_mul_pslS_inv_smul (g : PSL(2, ℝ)) (z : ℍ) :
    ((g * pslS)⁻¹ • z : ℍ).re = -(g⁻¹ • z : ℍ).re / Complex.normSq ((g⁻¹ • z : ℍ) : ℂ) := by
  rw [mul_inv_rev, pslS_inv, mul_smul, re_pslS_smul]

/-- The action of $`c : \operatorname{PGL}(2, \mathbb{R})` on $`\mathbb{H}` is the action of an
element of $`\operatorname{PSL}(2, \mathbb{R})` exactly when {lean}`c` lies in the image of
$`\operatorname{PSL}(2, \mathbb{R})`, the action of $`\operatorname{PGL}(2, \mathbb{R})` being
faithful. -/
theorem exists_psl_smul_eq_iff_mem_range (c : PGL(2, ℝ)) :
    (∃ q : PSL(2, ℝ), ∀ z : ℍ, q • z = c • z) ↔
      c ∈ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, eq_of_smul_eq_smul fun z : ℍ ↦ by rw [toPGL_smul, hq]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, fun z ↦ (toPGL_smul q z).symm⟩

end TauCeti.UpperHalfPlane

namespace TauCeti.ModularGroup

/-- The translation $`T^n`, as an element of $`\operatorname{PSL}(2, \mathbb{Z})`, acts on
$`\mathbb{H}` by $`z \mapsto z + n`. -/
@[simp]
theorem coe_T_zpow_smul (n : ℤ) (z : ℍ) :
    (_root_.ModularGroup.T : PSL(2, ℤ)) ^ n • z = (n : ℝ) +ᵥ z := by
  rw [← QuotientGroup.mk_zpow, UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul]

end TauCeti.ModularGroup
