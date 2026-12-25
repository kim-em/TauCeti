/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Basic
public import TauCeti.NumberTheory.ModularForms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight-$`k` slash action of $`\operatorname{GL}(2, \mathbb{Q})`

Mathlib defines the slash action of $`\operatorname{GL}(2, \mathbb{R})` on
$`\mathbb{H} \to \mathbb{C}` and specialises it to $`\operatorname{SL}(2, \mathbb{Z})` through
{name}`monoidHomSlashAction`. The Hecke operators need the group in between: their coset
representatives are _rational_ matrices of positive determinant — $`\Delta_0(N)` is a submonoid of
$`\operatorname{GL}(2, \mathbb{Q})` — and they are slashed against functions invariant under an
integral congruence subgroup.

This file supplies that action, by the same mechanism Mathlib uses for
$`\operatorname{SL}(2, \mathbb{Z})`: transport along the entrywise map
{lean}`GL (Fin 2) ℚ →* GL (Fin 2) ℝ`. It is a scoped instance
({forward}`ModularForm.ratSlashAction`), so a module that does not want
$`f \mid[k] g` to elaborate at rational $`g` simply does not open the scope.

$`f \mid[k] g` is the real slash at the mapped matrix _definitionally_, so every
$`\operatorname{GL}(2, \mathbb{R})` lemma applies after rewriting with
{forward_lean (ns := UpperHalfPlane.IsBoundedAtImInfty)}`rat_slash`; the point of the instance is
that consumers need not insert the coercion by hand.

## The {lean}`HeckeRing.GLn.SLnZ 2` / $`\mathcal{SL}` bridge

{name}`SlashInvariantForm` and friends are indexed by subgroups of
$`\operatorname{GL}(2, \mathbb{R})`, while the Hecke development works at
$`\operatorname{SLnZ}(2) \le \operatorname{GL}(2, \mathbb{Q})` under the rational action defined
here. Both {lean}`HeckeRing.GLn.SLnZ 2` and $`\mathcal{SL}` are ranges of
{name (full := Matrix.SpecialLinearGroup.mapGL)}`mapGL` out of the same
$`\operatorname{SL}_2(\mathbb{Z})`, so mathlib's {name}`Matrix.SpecialLinearGroup.map_mapGL` relates
them directly and the two membership directions are corollaries of it.
{forward_lean (ns := ModularForm)}`slash_eq_of_mem_SLnZ` is the form consumers want: real invariance
under $`\mathcal{SL}` gives rational invariance under {lean}`HeckeRing.GLn.SLnZ 2`.

The file also carries the rational forms of mathlib's two behaviour-at-$`i\infty` slash lemmas, in
the {name}`UpperHalfPlane` namespace: they belong beside
{forward_lean (ns := UpperHalfPlane.IsBoundedAtImInfty)}`rat_slash`, which is the bridge their
proofs cross, rather than in any module about particular matrices.

## The reflection $`J`

Mathlib's slash builds complex conjugation into the action of a matrix of negative determinant, so
the slash by the reflection $`J = \operatorname{diag}(-1, 1)` is the conjugate form
$`\tau \mapsto \operatorname{conj}(f(-\operatorname{conj}(\tau)))`. Its rational lift
{forward}`TauCeti.UpperHalfPlane.ratJ` brings it to the rational action and to the cusps
$`\mathbb{P}^1(\mathbb{Q})`.

## Main results

* {forward}`ModularForm.rat_slash`: the rational action is the real one at the mapped matrix.
* {forward}`SlashInvariantFormClass.slash_eq_of_mem_SLnZ`: a form invariant under $`\mathcal{SL}` is
  fixed by the rational slash action of every element of {lean}`HeckeRing.GLn.SLnZ 2`.
* {forward}`ModularForm.rat_slash_def_of_det_pos`,
  {forward}`ModularForm.rat_slash_apply_of_det_pos`: the expanded formula at positive determinant,
  free of the $`\sigma` twist.
* {forward}`ModularForm.det_map_ratCast_pos`: positivity of the determinant survives the embedding.
* {forward}`ModularForm.rat_smul_slash_of_det_pos`: scalars pass through the slash of a
  positive-determinant rational matrix, with no $`\sigma` twist.
* {forward}`ModularForm.map_ratCast_mem_SL`, {forward}`ModularForm.exists_mem_SLnZ_of_mem_SL`: the
  two directions of the {lean}`HeckeRing.GLn.SLnZ 2` / {lean}`open MatrixGroups in 𝒮ℒ`
  correspondence.
* {forward}`ModularForm.rat_slash_mapGL`: the rational slash at
  $`\operatorname{mapGL}(\mathbb{Q}, \sigma)` is the real slash at
  $`\operatorname{mapGL}(\mathbb{R}, \sigma)`, and {forward}`ModularForm.slash_eq_of_mem_map_mapGL`,
  {forward}`ModularForm.slash_eq_of_mem_map_mapGL_real`: the two directions of slash-invariance
  under the images of a subgroup $`G \le \operatorname{SL}_2(\mathbb{Z})` in
  $`\operatorname{GL}(2, \mathbb{Q})` and in $`\operatorname{GL}(2, \mathbb{R})`, together with
  {forward}`ModularForm.map_mapGL_le_glpos`.
* {forward}`ModularForm.slash_eq_of_mem_SLnZ`: real slash-invariance under
  {lean}`open MatrixGroups in 𝒮ℒ` gives rational slash-invariance under
  {lean}`HeckeRing.GLn.SLnZ 2`.
* {forward}`UpperHalfPlane.IsBoundedAtImInfty.rat_slash`,
  {forward}`UpperHalfPlane.IsZeroAtImInfty.rat_slash`: the rational forms of mathlib's
  {name}`UpperHalfPlane.IsZeroAtImInfty.slash` lemmas — boundedness and vanishing at $`i\infty`
  survive a rational slash whose matrix has vanishing $`(1, 0)` entry.
* {forward}`TauCeti.UpperHalfPlane.ratJ`: the reflection $`J = \operatorname{diag}(-1, 1)` as a
  rational matrix, a lift of Mathlib's {name}`UpperHalfPlane.J`
  ({forward}`TauCeti.UpperHalfPlane.map_ratJ`), with its determinant $`-1`, its square $`1` and its
  action $`x \mapsto -x` on the cusps.
* {forward}`TauCeti.UpperHalfPlane.slash_J_apply`, {forward}`TauCeti.UpperHalfPlane.slash_ratJ`: the
  slash by $`J`, and so by {forward (full := TauCeti.UpperHalfPlane.ratJ)}`ratJ`, is the conjugate
  form $`\tau \mapsto \operatorname{conj}(f(-\operatorname{conj}(\tau)))` in every weight.

## Provenance

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck): the
{forward_lean}`SlashAction ℤ (GL (Fin 2) ℚ) (ℍ → ℂ)` instance built by {name}`monoidHomSlashAction`,
and the scalar-pull-through step inside its Hecke-slash scalar-multiplication lemma. AINTLIB names
the embedding [glMap][AINTLIB-2baa76f-44]; here it is spelled out as
{lean}`Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)` at each use rather than
abbreviated, so there is no corresponding declaration. The scalar lemma is stated here at the
{name}`SMul`/{name}`IsScalarTower` generality of Mathlib's {name}`ModularForm.SL_smul_slash` rather
than AINTLIB's $`c : \mathbb{C}`.

The {lean}`HeckeRing.GLn.SLnZ 2` / {lean}`open MatrixGroups in 𝒮ℒ` bridge corresponds to AINTLIB's
lemma that the embedding sends integral matrices into the real image and converse existence lemma
(same file).
AINTLIB's lemma relating its embedding to the integral map into the general linear group has no
counterpart: mathlib's {name}`Matrix.SpecialLinearGroup.map_mapGL` already states it for an
arbitrary scalar tower.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Chapter 3.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AINTLIB-2baa76f-44]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean#L44
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace ModularForm

/-- The weight-$`k` slash action of $`\operatorname{GL}(2, \mathbb{Q})`, induced from
$`\operatorname{GL}(2, \mathbb{R})` along $`\mathbb{Q} \hookrightarrow \mathbb{R}`. Scoped, so it is
opted into rather than imposed. -/
noncomputable scoped instance ratSlashAction : SlashAction ℤ (GL (Fin 2) ℚ) (ℍ → ℂ) :=
  monoidHomSlashAction (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ))

/-- The rational slash action is the real one at the mapped matrix. Definitional, but named:
it is how every $`\operatorname{GL}(2, \mathbb{R})` lemma is brought to bear on a rational slash.

The three lemmas here mirror Mathlib's integral trio exactly, including the absence of a {lit}`_def`
suffix on this one: {name}`ModularForm.SL_slash` is the transport
(Mathlib/NumberTheory/ModularForms/SlashActions.lean, line 155), {name}`ModularForm.SL_slash_def`
the expanded formula (:158) and {name}`ModularForm.SL_slash_apply` the pointwise one (:162).
{lit}`_def` marks the _expanded_ statement in this family, not the transport, so it belongs to
{forward}`rat_slash_def_of_det_pos` below. -/
lemma rat_slash (k : ℤ) (g : GL (Fin 2) ℚ) (f : ℍ → ℂ) :
    f ∣[k] g = f ∣[k] (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) := (rfl)

/-- A rational matrix of positive determinant maps to a real one of positive determinant.
Stated with {name}`Matrix.det`, the form {name}`UpperHalfPlane.σ_eq_refl_of_det_pos` consumes. -/
lemma det_map_ratCast_pos {g : GL (Fin 2) ℚ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [Matrix.GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using hg

/-- *The expanded formula for a positive-determinant rational slash*, with no {name}`σ` twist:

$`f \mid[k] g = \tau \mapsto f(\hat{g} \cdot \tau) \cdot |\det \hat{g}|^{k - 1} \cdot \operatorname{denom}(\hat{g}, \tau)^{-k}`,

where {forward_lean}`ĝ` abbreviates {lean}`Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g`, the
real image of {lean}`g`. The distinction is not cosmetic: {lean}`g : GL (Fin 2) ℚ` does not act on
$`\mathbb{H}` at all, and {name}`denom` is likewise only defined at the real matrix, so every
occurrence in the statement below is at {forward_lean}`ĝ`.

Mathlib's {name}`ModularForm.slash_def` carries $`\sigma g` around the value of {lean}`f`, which is
complex conjugation on the negative-determinant branch. This is the analogue of
{name}`ModularForm.SL_slash_def`, which drops the twist because $`\det = 1`; here positivity is the
hypothesis that does it. -/
lemma rat_slash_def_of_det_pos (k : ℤ) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (f : ℍ → ℂ) :
    f ∣[k] g = fun τ ↦
      f ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) • τ) *
        |((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g).det : ℝ)| ^ (k - 1) *
          denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) τ ^ (-k) := by
  rw [rat_slash, _root_.ModularForm.slash_def_of_det_pos k (det_map_ratCast_pos hg)]

/-- The pointwise form of {name}`rat_slash_def_of_det_pos`, matching
{name}`ModularForm.SL_slash_apply`. -/
lemma rat_slash_apply_of_det_pos (k : ℤ) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] g) τ =
      f ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) • τ) *
        |((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g).det : ℝ)| ^ (k - 1) *
          denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) τ ^ (-k) :=
  congrFun (rat_slash_def_of_det_pos k hg f) τ

/-- *Scalars pass through the slash of a positive-determinant rational matrix.* Mathlib's
{name}`ModularForm.smul_slash` carries the twist $`\sigma A c`, which is complex conjugation when
the determinant is negative; on the positive branch {name}`σ` is the identity
({name}`UpperHalfPlane.σ_eq_refl_of_det_pos`) and the scalar simply commutes.

This is what makes a Hecke operator $`\mathbb{C}`-linear: it is a sum of slashes by representatives
of positive determinant. The scalar generality matches {name}`ModularForm.SL_smul_slash`, the same
statement for the integral action. -/
@[simp]
lemma rat_smul_slash_of_det_pos {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ] (k : ℤ)
    {g : GL (Fin 2) ℚ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (f : ℍ → ℂ) (c : α) :
    (c • f) ∣[k] g = c • f ∣[k] g := by
  rw [rat_slash, rat_slash]
  exact _root_.ModularForm.smul_slash_of_det_pos k (det_map_ratCast_pos hg) f c

/-- An element of $`\operatorname{SL}_2(\mathbb{Z}) \le \operatorname{GL}(2, \mathbb{Q})` maps into
{lean}`𝒮ℒ`. -/
lemma map_ratCast_mem_SL {δ : GL (Fin 2) ℚ} (hδ : δ ∈ SLnZ 2) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) δ ∈ 𝒮ℒ := by
  obtain ⟨s, rfl⟩ := (mem_SLnZ_iff 2).mp hδ
  exact ⟨s, (map_mapGL (R := ℤ) (S := ℚ) (T := ℝ) s).symm⟩

/-- Every element of {lean}`𝒮ℒ` is the image of one of {lean}`SLnZ 2`. -/
lemma exists_mem_SLnZ_of_mem_SL {γ : GL (Fin 2) ℝ} (hγ : γ ∈ 𝒮ℒ) :
    ∃ δ ∈ SLnZ 2, Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) δ = γ := by
  obtain ⟨s, rfl⟩ := MonoidHom.mem_range.mp hγ
  exact ⟨mapGL ℚ s, (mem_SLnZ_iff 2).mpr ⟨s, rfl⟩, map_mapGL (R := ℤ) (S := ℚ) (T := ℝ) s⟩

/-- Real slash-invariance under {lean}`𝒮ℒ` gives rational slash-invariance under {lean}`SLnZ 2`. -/
lemma slash_eq_of_mem_SLnZ (k : ℤ) {f : ℍ → ℂ} (hf : ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f)
    {δ : GL (Fin 2) ℚ}
    (hδ : δ ∈ SLnZ 2) : f ∣[k] δ = f := by
  rw [rat_slash]
  exact hf _ (map_ratCast_mem_SL hδ)

/-- *The $`\mathbb{Q}`/$`\mathbb{R}` bridge for the slash by an integral matrix*: the rational
action at {lean}`mapGL ℚ σ` is the real action at {lean}`mapGL ℝ σ`. Both are ranges of
{name}`mapGL` out of the same $`\operatorname{SL}(2, \mathbb{Z})`, and mathlib's
{name}`Matrix.SpecialLinearGroup.map_mapGL` relates them along
$`\mathbb{Z} \to \mathbb{Q} \to \mathbb{R}`.

This is the one lemma needed to state a hypothesis rationally and consume it at a level $`G` mapped
along {name (full := Matrix.SpecialLinearGroup.mapGL)}`mapGL` into
$`\operatorname{GL}(2, \mathbb{R})`, or the other way about. -/
lemma rat_slash_mapGL (k : ℤ) (f : ℍ → ℂ) (σ : SL(2, ℤ)) :
    f ∣[k] (mapGL ℚ σ : GL (Fin 2) ℚ) = f ∣[k] (mapGL ℝ σ : GL (Fin 2) ℝ) := by
  rw [rat_slash, map_mapGL]

/-- Real slash-invariance under the image of $`G \le \operatorname{SL}_2(\mathbb{Z})` in
$`\operatorname{GL}(2, \mathbb{R})` — the way a level is spelled for {name}`SlashInvariantForm` —
gives rational slash-invariance under its image in $`\operatorname{GL}(2, \mathbb{Q})`, which is the
way the Hecke triples of HeckeRing/GL2/ are spelled. {name}`slash_eq_of_mem_SLnZ` is the case
$`G = \top`, written with the ranges {lean}`SLnZ 2` and {lean}`𝒮ℒ` that the level-one development
uses. -/
lemma slash_eq_of_mem_map_mapGL {k : ℤ} {G : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}
    (hf : ∀ γ ∈ G.map (mapGL ℝ), f ∣[k] γ = f) {δ : GL (Fin 2) ℚ}
    (hδ : δ ∈ G.map (mapGL ℚ)) : f ∣[k] δ = f := by
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hδ
  rw [rat_slash_mapGL]
  exact hf _ (Subgroup.mem_map_of_mem _ hσ)

/-- The converse of {name}`slash_eq_of_mem_map_mapGL`: rational slash-invariance under the image of
$`G \le \operatorname{SL}_2(\mathbb{Z})` in $`\operatorname{GL}(2, \mathbb{Q})` gives real
slash-invariance under its image in $`\operatorname{GL}(2, \mathbb{R})`. This is the direction that
discharges the {name (full := SlashInvariantForm.slash_action_eq')}`slash_action_eq'` field of a
{name}`SlashInvariantForm`. -/
lemma slash_eq_of_mem_map_mapGL_real {k : ℤ} {G : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}
    (hf : ∀ δ ∈ G.map (mapGL ℚ), f ∣[k] δ = f) {γ : GL (Fin 2) ℝ}
    (hγ : γ ∈ G.map (mapGL ℝ)) : f ∣[k] γ = f := by
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hγ
  rw [← rat_slash_mapGL]
  exact hf _ (Subgroup.mem_map_of_mem _ hσ)

/-- The image of $`G \le \operatorname{SL}_2(\mathbb{Z})` in $`\operatorname{GL}(2, \mathbb{Q})`
consists of matrices of determinant $`1`, so it lies in {name}`GLPos`. This is the hypothesis
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic")}`HeckeRing.GLn.det_rightCosetRep_pos`
asks of the flanking group. -/
lemma map_mapGL_le_glpos (G : Subgroup SL(2, ℤ)) :
    G.map (mapGL ℚ) ≤ Matrix.GLPos (Fin 2) ℚ := by
  rintro _ ⟨σ, -, rfl⟩
  exact SLnZ_le_glpos 2 ((mem_SLnZ_iff 2).mpr ⟨σ, rfl⟩)

end ModularForm

namespace SlashInvariantFormClass

/-- *A slash-invariant form is invariant under the rational image of its level.* This is
{name}`ModularForm.slash_eq_of_mem_map_mapGL` with the real-invariance hypothesis discharged from
the {name}`SlashInvariantFormClass` instance — the common case of a bundled form. The class is
indexed by a subgroup of $`\operatorname{GL}(2, \mathbb{R})`, so a form of integral level {lean}`G`
carries invariance at {lean}`G.map (mapGL ℝ)`; this transports it to {lean}`G.map (mapGL ℚ)`, the
way the Hecke triples of HeckeRing/GL2/ are spelled. Consumers carrying an arbitrary invariance
hypothesis instead use {name}`ModularForm.slash_eq_of_mem_map_mapGL` directly. -/
lemma slash_eq_of_mem_map_mapGL {F : Type*} {k : ℤ} {G : Subgroup SL(2, ℤ)}
    [FunLike F ℍ ℂ] [SlashInvariantFormClass F (G.map (mapGL ℝ)) k] (f : F) {δ : GL (Fin 2) ℚ}
    (hδ : δ ∈ G.map (mapGL ℚ)) : ⇑f ∣[k] δ = ⇑f :=
  ModularForm.slash_eq_of_mem_map_mapGL
    (fun γ' hγ' ↦ SlashInvariantFormClass.slash_action_eq f γ' hγ') hδ

end SlashInvariantFormClass

namespace UpperHalfPlane

/-- *The rational form of {name}`IsBoundedAtImInfty.slash`.* Mathlib's lemma is stated for the real
slash; the matrix and its hypothesis are given here over $`\mathbb{Q}`, since
{name}`Matrix.GeneralLinearGroup.map` acts entrywise and so carries {lean}`g 1 0 = 0` along
{lean}`algebraMap ℚ ℝ`. -/
lemma IsBoundedAtImInfty.rat_slash (k : ℤ) {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (f ∣[k] g) := by
  rw [ModularForm.rat_slash]
  exact hf.slash k (by simp [hg])

/-- *The rational form of {name}`IsZeroAtImInfty.slash`.* -/
lemma IsZeroAtImInfty.rat_slash (k : ℤ) {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0) {f : ℍ → ℂ} (hf : IsZeroAtImInfty f) :
    IsZeroAtImInfty (f ∣[k] g) := by
  rw [ModularForm.rat_slash]
  exact hf.slash k (by simp [hg])

end UpperHalfPlane

/-- A form invariant under {lean}`𝒮ℒ` is fixed by the rational slash action of every element of
{lean}`SLnZ 2`. -/
theorem _root_.SlashInvariantFormClass.slash_eq_of_mem_SLnZ {F : Type*} [FunLike F ℍ ℂ]
    {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k] (f : F) (γ : GL (Fin 2) ℚ)
    (hγ : γ ∈ SLnZ 2) : ⇑f ∣[k] γ = ⇑f := by
  have hinst : SlashInvariantFormClass F ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k := by
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff 2).mp hγ
  exact SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f
    (Subgroup.mem_map_of_mem _ (Subgroup.mem_top σ))

namespace TauCeti.UpperHalfPlane

open scoped OnePoint

/-- The reflection $`J = \operatorname{diag}(-1, 1)` as a rational matrix. Its image in
$`\operatorname{GL}(2, \mathbb{R})` is Mathlib's {name}`UpperHalfPlane.J`
({forward}`TauCeti.UpperHalfPlane.map_ratJ`), which acts on $`\mathbb{H}` by
$`\tau \mapsto -\operatorname{conj}(\tau)`, so the slash by {name}`ratJ` is the conjugate form
({forward}`TauCeti.UpperHalfPlane.slash_ratJ_apply`). It has determinant $`-1`, is its own inverse,
and acts on the cusps by $`x \mapsto -x`, fixing $`0` and $`\infty`. -/
def ratJ : GL (Fin 2) ℚ :=
  .mkOfDetNeZero !![-1, 0; 0, 1] (by simp)

@[simp]
theorem coe_ratJ : (ratJ : Matrix (Fin 2) (Fin 2) ℚ) = !![-1, 0; 0, 1] :=
  (rfl)

/-- A rational matrix is {name}`ratJ` exactly when its matrix is $`\operatorname{diag}(-1, 1)`. -/
theorem eq_ratJ_iff {D : GL (Fin 2) ℚ} :
    D = ratJ ↔ (D : Matrix (Fin 2) (Fin 2) ℚ) = !![-1, 0; 0, 1] := by
  rw [Units.ext_iff, coe_ratJ]

/-- {name}`ratJ` has determinant $`-1`. -/
theorem det_ratJ : (ratJ : Matrix (Fin 2) (Fin 2) ℚ).det = -1 := by
  simp [det_fin_two_of]

@[simp]
theorem ratJ_mul_ratJ : ratJ * ratJ = 1 :=
  Units.ext <| by simp [one_fin_two]

@[simp]
theorem ratJ_sq : ratJ ^ 2 = 1 := by
  rw [sq, ratJ_mul_ratJ]

@[simp]
theorem ratJ_inv : ratJ⁻¹ = ratJ :=
  inv_eq_of_mul_eq_one_right ratJ_mul_ratJ

/-- The image of {name}`ratJ` in $`\operatorname{GL}(2, \mathbb{R})` is {name}`UpperHalfPlane.J`. -/
@[simp]
theorem map_ratJ : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

/-- {name}`ratJ` fixes the cusp $`\infty`. -/
@[simp]
theorem ratJ_smul_infty : ratJ • (∞ : OnePoint ℚ) = ∞ := by
  rw [OnePoint.smul_infty_eq_self_iff]
  simp

/-- {name}`ratJ` acts on the rational cusps by $`x \mapsto -x`. -/
@[simp]
theorem ratJ_smul_coe (x : ℚ) : ratJ • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp

/-- Slashing by {name}`J` conjugates the value at the reflected point
$`J \cdot \tau = -\operatorname{conj}(\tau)`, in every weight. -/
lemma slash_J_apply (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) : (f ∣[k] J) τ = starRingEnd ℂ (f (J • τ)) := by
  simp [ModularForm.slash_apply]

/-- The rational slash by {name}`ratJ` is the real slash by {name}`J`. -/
@[simp]
theorem slash_ratJ (k : ℤ) (f : ℍ → ℂ) : f ∣[k] ratJ = f ∣[k] J := by
  rw [ModularForm.rat_slash, map_ratJ]

/-- *The conjugate form.* Slashing by {name}`ratJ` conjugates the value at the reflected point
$`J \cdot \tau = -\operatorname{conj}(\tau)`, in every weight: {lean}`f ∣[k] ratJ` is the form
$`f_{\rho}` of {Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.Conjugate`. -/
theorem slash_ratJ_apply (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] ratJ) τ = starRingEnd ℂ (f (J • τ)) := by
  rw [slash_ratJ, slash_J_apply]

end TauCeti.UpperHalfPlane
