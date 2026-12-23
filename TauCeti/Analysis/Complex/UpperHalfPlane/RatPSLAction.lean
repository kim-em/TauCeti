/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- supplies `UpperHalfPlane.forall_smul_eq_self_iff_mem_center`, which identifies the kernel
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational projective action on the upper half-plane

$`\operatorname{GL}(2, \mathbb{Q})^+` does not act on $`\mathbb{H}`;
$`\operatorname{PSL}(2, \mathbb{R})` does. This file supplies the homomorphism between them,
{forward (full := TauCeti.ratPosToPSL2R)}`ratPosToPSL2R`, and identifies its kernel on the
determinant-one locus.

Hecke operators are indexed by double cosets of matrices with _rational_ entries, so every geometric
statement about them has to be pushed along such a homomorphism before Mathlib's $`\mathbb{H}`-API
applies. The change of scalars (a monoid homomorphism from $`\operatorname{GL}(2, \mathbb{Q})` to
$`\operatorname{GL}(2, \mathbb{R})`) alone will not do: it is injective, so it keeps $`-1`, which
acts trivially on $`\mathbb{H}`. Anything demanding a _faithful_ action —
{name (scope := "Mathlib.MeasureTheory.Group.FundamentalDomain")}`MeasureTheory.IsFundamentalDomain`
in particular, whose a.e.-disjointness clause is {name}`Pairwise` over group elements — is then
unsatisfiable. Passing to $`\operatorname{PSL}(2, \mathbb{R})` collapses exactly the scalars, and
{forward (full := TauCeti.eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one)}`eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one`
says that on the determinant-one locus nothing else is lost: an element of the kernel with
determinant one is $`\pm1`. (Only that containment is proved here; the converse, that $`\pm1` do lie
in the kernel, is not needed by any consumer and is not claimed.)

## Main definitions

* {forward}`TauCeti.ratPosToRealPos`: the change of scalars (a monoid homomorphism from
  $`\operatorname{GL}(2, \mathbb{Q})^+` to $`\operatorname{GL}(2, \mathbb{R})^+`).
* {forward}`TauCeti.ratPosToPSL2R`: the composite of monoid homomorphisms
  $`\operatorname{GL}(2, \mathbb{Q})^+ \to \operatorname{GL}(2, \mathbb{R})^+ \to \operatorname{PSL}(2, \mathbb{R})`.

## Main results

* {forward}`UpperHalfPlane.ratPosToPSL2R_smul`: {forward_lean (ns := TauCeti)}`ratPosToPSL2R g` acts
  on $`\mathbb{H}` as the real matrix does.
* {forward}`TauCeti.eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one`: an element of
  {forward_lean (ns := TauCeti)}`MonoidHom.ker ratPosToPSL2R` with determinant one is $`\pm1` — a
  containment, not an identification.
* {forward}`TauCeti.ratPosToPSL2R_ker_inf_le`: the consequence consumers apply —
  {forward_lean (ns := TauCeti)}`MonoidHom.ker ratPosToPSL2R ⊓ H ≤ Γ` whenever $`H` lies in the
  determinant-one locus and $`-1 \in \Gamma`, which holds of every $`\Gamma_0(N)`.

## References

* \[DS\] Diamond–Shurman, _A First Course in Modular Forms_, §5.5
-/

public section

open Matrix UpperHalfPlane

open scoped MatrixGroups

namespace TauCeti

/-- The change of scalars {lean}`GL(2, ℚ)⁺ →* GL(2, ℝ)⁺`, the restriction of
{lean}`(Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) : GL (Fin 2) ℚ →* GL (Fin 2) ℝ)` to the
positive-determinant subgroups. Its underlying {lean}`GL (Fin 2) ℝ` matrix is that map applied to
$`g` definitionally, so a goal mixing the two spellings closes by {name}`rfl`. -/
noncomputable def ratPosToRealPos : GL(2, ℚ)⁺ →* GL(2, ℝ)⁺ :=
  (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)).restrict fun _ ↦
    (Matrix.GeneralLinearGroup.map_mem_glpos_iff Rat.cast_strictMono.monotone).mpr

/-- The underlying {lean}`GL (Fin 2) ℝ` matrix of {lean}`ratPosToRealPos g` is the entrywise change
of scalars $`\mathbb{Q} \to \mathbb{R}` applied to {lean}`g`. -/
-- `by rfl`, not `rfl`: `ratPosToRealPos` is not `@[expose]`, so a theorem exported from this
-- module cannot unfold it in term mode.
@[simp]
theorem coe_ratPosToRealPos (g : GL(2, ℚ)⁺) :
    (ratPosToRealPos g : GL (Fin 2) ℝ) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (g : GL (Fin 2) ℚ) := by rfl

/-- *The rational projective action.* $`\operatorname{GL}(2, \mathbb{Q})^+` acts on $`\mathbb{H}`
through $`\operatorname{PSL}(2, \mathbb{R})`: the change of scalars {name}`ratPosToRealPos` followed
by the projectivization {name}`Matrix.GLPos.toPSL`. Compute the action with
{forward}`UpperHalfPlane.ratPosToPSL2R_smul`; unlike {name}`ratPosToRealPos` this map is
deliberately _not_ injective, as it collapses the scalar matrices, which act trivially on
$`\mathbb{H}`. -/
noncomputable def ratPosToPSL2R : GL(2, ℚ)⁺ →* PSL(2, ℝ) := Matrix.GLPos.toPSL.comp ratPosToRealPos

/-- {lean}`ratPosToPSL2R g` acts on $`\mathbb{H}` exactly as the real matrix {lean}`g` does.
Rewriting with this turns a goal about the $`\operatorname{PSL}(2, \mathbb{R})`-action into one
about Mathlib's $`\operatorname{GL}(2, \mathbb{R})`-action on $`\mathbb{H}`; it is the
$`\mathbb{Q}`-coefficient counterpart of {name}`Matrix.GLPos.toPSL_smul`. -/
@[simp]
theorem _root_.UpperHalfPlane.ratPosToPSL2R_smul (g : GL(2, ℚ)⁺) (τ : ℍ) :
    ratPosToPSL2R g • τ =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (g : GL (Fin 2) ℚ) • τ := by
  unfold ratPosToPSL2R
  rw [MonoidHom.comp_apply, Matrix.GLPos.toPSL_smul]
  -- the last step is `coe_ratPosToRealPos` under the action, not a definitional unfolding
  exact congrArg (fun m : GL (Fin 2) ℝ ↦ m • τ) (coe_ratPosToRealPos g)

/-- An element of {forward_lean (ns := TauCeti)}`MonoidHom.ker ratPosToPSL2R` has central real
image.

Central in {lean}`GL (Fin 2) ℝ` means scalar
({name}`Matrix.GeneralLinearGroup.center_eq_range_scalar`), so this alone pins the image down only
up to a scalar; adding determinant one cuts it to $`\pm1` — that stronger form is
{forward}`eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one`. -/
theorem map_mem_center_of_mem_ratPosToPSL2R_ker {g : GL(2, ℚ)⁺} (hg : g ∈ ratPosToPSL2R.ker) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (g : GL (Fin 2) ℚ) ∈ Subgroup.center
      (GL (Fin 2) ℝ) :=
  -- the real matrix acts on `ℍ` exactly as its projective class does, and that class is `1`
  UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun τ ↦ by
    rw [← ratPosToPSL2R_smul, MonoidHom.mem_ker.mp hg, one_smul]

/-- *On the determinant-one locus, a kernel element is $`\pm1`.*

This is one containment only; nothing here says $`\pm1` lie in the kernel, and no consumer needs
that. Use it to discharge {forward_lean}`ratPosToPSL2R.ker ⊓ H ≤ Γ` whenever $`H` lies in the
determinant-one locus and $`\Gamma` contains $`\pm1` — every $`\Gamma_0(N)`, in particular. Without
{lean}`hdet` only {name}`map_mem_center_of_mem_ratPosToPSL2R_ker` is available, and that pins the
image down to a scalar, no further. -/
theorem eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one {g : GL(2, ℚ)⁺}
    (hg : g ∈ ratPosToPSL2R.ker)
    (hdet : ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1) :
    (g : GL (Fin 2) ℚ) = 1 ∨ (g : GL (Fin 2) ℚ) = -1 := by
  -- central in `GL(2, ℝ)` means scalar
  obtain ⟨c, hcs⟩ :=
    Matrix.GeneralLinearGroup.center_eq_range_scalar.le (map_mem_center_of_mem_ratPosToPSL2R_ker hg)
  -- a scalar of determinant one has scalar `±1`
  have hc2 : c = 1 ∨ c = -1 := by
    have hsq : (c : ℝ) ^ 2 = 1 := by
      simpa [Matrix.GeneralLinearGroup.map_det, hdet]
        using congrArg Units.val (congrArg Matrix.GeneralLinearGroup.det hcs)
    exact (sq_eq_one_iff.mp hsq).imp Units.ext Units.ext
  -- and the change of scalars is injective
  refine hc2.imp ?_ ?_ <;> rintro rfl <;>
    exact Matrix.GeneralLinearGroup.map_injective (algebraMap ℚ ℝ).injective <| by
      simpa [Units.ext_iff, ← RingHom.mapMatrix_apply, -Matrix.scalar_apply] using hcs.symm

/-- *The kernel meets the determinant-one locus inside any {lean}`Γ` containing $`-1`.*

This is the consequence of {name}`eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one` that
consumers actually apply: it is the kernel hypothesis of the Hecke-coset tiling
in the Hecke-ring library for $`\operatorname{GL}_2`, and without it every call site
repeats the same two-case split.

Only $`-1 \in \Gamma` is asked for; the $`1` branch is discharged internally by {lean}`Γ.one_mem`.
Every $`\Gamma_0(N)` contains $`-1`, whose lower-left entry is zero. *$`\Gamma_1(N)` does not*,
except at $`N \mid 2`: $`-1` has diagonal $`(-1, -1)` and $`\Gamma_1(N)` asks for $`\equiv (1, 1)`.
A consumer whose {lean}`Γ` is a $`\Gamma_1(N)` therefore cannot use this lemma at $`N \ge 3`, and
indeed $`\ker(\operatorname{ratPosToPSL2R}) \cap H \le \Gamma_1(N)` is false there, since $`-1` lies
in the kernel.

The form a consumer actually wants is {lean}`Γ.withCenter`, which adjoins the centre and so contains
$`-1` for every {lean}`Γ`. That is the shape the Petersson layer works in — the Petersson inner
product over cosets sums over $`\operatorname{SL}(2, \mathbb{Z})` modulo {lean}`Γ.withCenter` — so
the hypothesis is satisfiable exactly where it is needed.

{lean}`hH` is stated on the underlying matrix because that is the form in which the determinant
condition defining the locus arrives. -/
theorem ratPosToPSL2R_ker_inf_le {H Γ : Subgroup GL(2, ℚ)⁺}
    (hH : ∀ g ∈ H, ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1)
    (hneg : (-1 : GL(2, ℚ)⁺) ∈ Γ) :
    ratPosToPSL2R.ker ⊓ H ≤ Γ := by
  rintro g ⟨hk, hm⟩
  rcases eq_one_or_neg_one_of_mem_ratPosToPSL2R_ker_of_det_eq_one hk (hH g hm) with h | h
  · exact (Subtype.ext h : g = 1) ▸ Γ.one_mem
  · exact (Subtype.ext h : g = -1) ▸ hneg


end TauCeti
