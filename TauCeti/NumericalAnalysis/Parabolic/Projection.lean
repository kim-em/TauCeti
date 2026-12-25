/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ritz and pivot projections onto a trial space

Galerkin methods for a parabolic problem work with a real seminormed space $`V` (the space in which
the solution lives), a real inner product space $`H` (the pivot space, in which the equation is
tested), a continuous linear map $`\iota` from $`V` to $`H` and a bilinear form
$`a : V \to_{L[\mathbb{R}]} V \to_{L[\mathbb{R}]} \mathbb{R}` (the weak form of the elliptic
operator). A finite-dimensional trial space $`S` (a submodule of $`V`) carries two projections:

* the *Ritz* (or elliptic) projection $`r` of $`w \in V`: $`r \in S` and $`a(r, \chi) = a(w, \chi)`
  for every $`\chi \in S`;
* the *pivot* (or $`L^2`) projection $`p` of $`g \in H`: $`p \in S` and
  $`\langle \iota p, \iota \chi \rangle = \langle g, \iota \chi \rangle` for every $`\chi \in S`.

The error of a Galerkin approximation of a parabolic problem is split as the difference of the
discrete solution and the Ritz projection of the exact solution, plus the Ritz defect; the pivot
projection supplies discrete initial values and the stable projection onto $`S` in $`H`. Following
the sources, both projections are predicates rather than chosen maps.

## Main definitions and results

* {forward}`TauCeti.IsRitzProjection` $`a`, $`S`, $`w`, $`r`: $`r` is a Ritz projection of $`w` onto
  $`S` for $`a`.
* {forward}`TauCeti.existsUnique_isRitzProjection`: if $`a` is nondegenerate on $`S`
  ($`a(r, \chi) = 0` for all $`\chi \in S` forces $`r = 0` for $`r \in S`), every $`w` has a unique
  Ritz projection; {forward}`TauCeti.existsUnique_isRitzProjection_of_pos` for a form positive on
  $`S \setminus \{0\}`. Symmetry of $`a` is not needed.
* {forward}`TauCeti.exists_continuousLinearMap_isRitzProjection`: the Ritz projection is then a
  continuous linear map, so it preserves continuity and differentiability in time;
  {forward}`TauCeti.hasDerivWithinAt_of_isRitzProjection`: for a normed $`V`, the Ritz projections
  of a differentiable curve are differentiable, with derivative the Ritz projection of the
  derivative.
* {forward}`TauCeti.IsPivotProjection` $`\iota`, $`S`, $`g`, $`p`: $`p` is a pivot projection of
  $`g` onto $`S`.
* {forward}`TauCeti.isPivotProjection_iff_mem_and_starProjection_eq`: $`p` is a pivot projection of
  $`g` iff $`p \in S` and $`\iota p` is the orthogonal projection of $`g` onto $`\iota(S)`.
* {forward}`TauCeti.existsUnique_isPivotProjection`: if $`\iota` is injective on $`S`, every $`g`
  has a unique pivot projection.
* {forward}`TauCeti.norm_le_of_isPivotProjection`: the stability bound $`\|\iota p\| \le \|g\|`.

Both projections are linear in the projected element
({forward (full := TauCeti.IsRitzProjection.add)}`IsRitzProjection.add`,
{forward (full := TauCeti.IsPivotProjection.smul)}`IsPivotProjection.smul`, …), and $`S` is fixed by
them ({forward (full := TauCeti.isRitzProjection_self)}`isRitzProjection_self`,
{forward (full := TauCeti.isPivotProjection_self)}`isPivotProjection_self`).

## References

* V. Thomée, _Galerkin Finite Element Methods for Parabolic Problems_, 2nd ed., Springer, 2006:
  (1.22), p. 8, for the Ritz projection, and p. 40 for the $`L^2` projection $`P_h`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The Ritz projection -/

section Ritz

variable {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V} {w w' r r' : V}

variable (a S w r) in
/-- {lean}`r` is a Ritz (elliptic) projection of {lean}`w` onto the trial space {lean}`S` for the
bilinear form {lean}`a`: $`r \in S` and $`a(r, \chi) = a(w, \chi)` for every $`\chi \in S`. -/
structure IsRitzProjection : Prop where
  /-- The Ritz projection lies in the trial space. -/
  mem : r ∈ S
  /-- The Ritz projection has the same energy pairing as {lean}`w` with every element of {lean}`S`.
-/
  apply_eq : ∀ χ ∈ S, a r χ = a w χ

/-- *Galerkin orthogonality* of the Ritz defect: $`a(r - w, \chi) = 0` for every $`\chi \in S`. -/
theorem IsRitzProjection.apply_sub_eq_zero (h : IsRitzProjection a S w r) {χ : V} (hχ : χ ∈ S) :
    a (r - w) χ = 0 := by
  simp [h.apply_eq χ hχ]

/-- An element of the trial space is its own Ritz projection. -/
theorem isRitzProjection_self (hw : w ∈ S) : IsRitzProjection a S w w :=
  ⟨hw, fun _ _ => rfl⟩

/-- The Ritz projection is additive. -/
theorem IsRitzProjection.add (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w' r') :
    IsRitzProjection a S (w + w') (r + r') :=
  ⟨S.add_mem h.mem h'.mem, fun χ hχ => by simp [h.apply_eq χ hχ, h'.apply_eq χ hχ]⟩

/-- The Ritz projection commutes with subtraction. -/
theorem IsRitzProjection.sub (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w' r') :
    IsRitzProjection a S (w - w') (r - r') :=
  ⟨S.sub_mem h.mem h'.mem, fun χ hχ => by simp [h.apply_eq χ hχ, h'.apply_eq χ hχ]⟩

/-- The Ritz projection is homogeneous. -/
theorem IsRitzProjection.smul (h : IsRitzProjection a S w r) (c : ℝ) :
    IsRitzProjection a S (c • w) (c • r) :=
  ⟨S.smul_mem c h.mem, fun χ hχ => by simp [h.apply_eq χ hχ]⟩

/-- Ritz projections are unique when {lean}`a` is nondegenerate on {lean}`S`. -/
theorem IsRitzProjection.unique (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0)
    (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w r') : r = r' :=
  sub_eq_zero.1 <| hnd _ (S.sub_mem h.mem h'.mem) fun χ hχ => by
    simpa using (h.sub h').apply_sub_eq_zero hχ

variable (a S) in
/-- If {lean}`a` is nondegenerate on the finite-dimensional trial space {lean}`S`, the Ritz
projection onto {lean}`S` is a continuous linear map $`R` in {lean}`V →L[ℝ] V`. So a curve $`w` that
is continuous or differentiable in time has Ritz projections $`R \circ w` that are continuous or
differentiable too. -/
theorem exists_continuousLinearMap_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) :
    ∃ R : V →L[ℝ] V, ∀ w, IsRitzProjection a S w (R w) := by
  -- `a` restricted to `S` is an injective map `S → Dual S`; by dimension count it is bijective.
  let B : S →ₗ[ℝ] Module.Dual ℝ S := (ContinuousLinearMap.toLinearMap₁₂ a).domRestrict₁₂ S S
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun r hr =>
      Subtype.ext <| hnd r r.property fun χ hχ => ?_
    simpa [B, LinearMap.domRestrict₁₂_apply] using congr($hr ⟨χ, hχ⟩)
  let e : S ≃ₗ[ℝ] Module.Dual ℝ S :=
    B.linearEquivOfInjective hB (Subspace.dual_finrank_eq (K := ℝ) (V := S)).symm
  -- Inverting `B` on the continuous functionals, a finite-dimensional normed space, is
  -- continuous.
  have : FiniteDimensional ℝ (S →L[ℝ] ℝ) :=
    .of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
  let L : (S →L[ℝ] ℝ) →ₗ[ℝ] S := e.symm.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  let φ := a.bilinearComp (ContinuousLinearMap.id ℝ V) S.subtypeL
  refine ⟨S.subtypeL ∘L LinearMap.toContinuousLinearMap L ∘L φ,
    fun w => ⟨by simp, fun χ hχ => ?_⟩⟩
  have h : B (L (φ w)) = φ w := e.apply_symm_apply _
  simpa [B, φ, LinearMap.domRestrict₁₂_apply] using congr($h ⟨χ, hχ⟩)

variable (a S) in
/-- *Existence and uniqueness of the Ritz projection.* If {lean}`a` is nondegenerate on the
finite-dimensional trial space {lean}`S`, every {lean}`w` has a unique Ritz projection onto
{lean}`S`. -/
theorem existsUnique_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) (w : V) :
    ∃! r, IsRitzProjection a S w r := by
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection a S hnd
  exact ⟨R w, hR w, fun r' h' => h'.unique hnd (hR w)⟩

variable (a S) in
/-- *Existence and uniqueness of the Ritz projection* for a form positive on $`S \setminus \{0\}`.
-/
theorem existsUnique_isRitzProjection_of_pos [FiniteDimensional ℝ S]
    (hpos : ∀ χ ∈ S, χ ≠ 0 → 0 < a χ χ) (w : V) : ∃! r, IsRitzProjection a S w r :=
  existsUnique_isRitzProjection a S
    (fun r hr h => by_contra fun hne => (hpos r hr hne).ne' (h r hr)) w

end Ritz

/-! ### The pivot projection -/

section Pivot

variable {ι : V →L[ℝ] H} {S : Submodule ℝ V} {g g' : H} {w p p' : V}

variable (ι S g p) in
/-- {lean}`p` is a pivot projection of $`g \in H` onto the trial space {lean}`S`: $`p \in S` and
$`\langle \iota p, \iota \chi \rangle = \langle g, \iota \chi \rangle` for every $`\chi \in S`. For
$`H = L^2` this is the $`L^2` projection. -/
structure IsPivotProjection : Prop where
  /-- The pivot projection lies in the trial space. -/
  mem : p ∈ S
  /-- The pivot projection has the same pivot inner product as {lean}`g` with every element of
  {lean}`S`. -/
  inner_eq : ∀ χ ∈ S, ⟪ι p, ι χ⟫_ℝ = ⟪g, ι χ⟫_ℝ

/-- The pivot defect {lean}`ι p - g` is orthogonal to $`\iota(S)`. -/
theorem IsPivotProjection.inner_sub_eq_zero (h : IsPivotProjection ι S g p) {χ : V}
    (hχ : χ ∈ S) : ⟪ι p - g, ι χ⟫_ℝ = 0 := by
  rw [inner_sub_left, h.inner_eq χ hχ, sub_self]

/-- An element of the trial space is the pivot projection of its image. -/
theorem isPivotProjection_self (hw : w ∈ S) : IsPivotProjection ι S (ι w) w :=
  ⟨hw, fun _ _ => rfl⟩

/-- The pivot projection is additive. -/
theorem IsPivotProjection.add (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g' p') :
    IsPivotProjection ι S (g + g') (p + p') :=
  ⟨S.add_mem h.mem h'.mem, fun χ hχ => by
    simp [inner_add_left, h.inner_eq χ hχ, h'.inner_eq χ hχ]⟩

/-- The pivot projection commutes with subtraction. -/
theorem IsPivotProjection.sub (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g' p') :
    IsPivotProjection ι S (g - g') (p - p') :=
  ⟨S.sub_mem h.mem h'.mem, fun χ hχ => by
    simp [inner_sub_left, h.inner_eq χ hχ, h'.inner_eq χ hχ]⟩

/-- The pivot projection is homogeneous. -/
theorem IsPivotProjection.smul (h : IsPivotProjection ι S g p) (c : ℝ) :
    IsPivotProjection ι S (c • g) (c • p) :=
  ⟨S.smul_mem c h.mem, fun χ hχ => by simp [real_inner_smul_left, h.inner_eq χ hχ]⟩

/-- A pivot projection is a preimage in {lean}`S` of the orthogonal projection of {lean}`g` onto
$`\iota(S)`. -/
theorem isPivotProjection_iff_mem_and_starProjection_eq
    [(S.map (ι : V →ₗ[ℝ] H)).HasOrthogonalProjection] :
    IsPivotProjection ι S g p ↔
      p ∈ S ∧ (S.map (ι : V →ₗ[ℝ] H)).starProjection g = ι p := by
  refine ⟨fun h => ⟨h.mem, ?_⟩, fun ⟨hp, hg⟩ => ⟨hp, fun χ hχ => ?_⟩⟩
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_map_of_mem h.mem) ?_
    rintro _ ⟨χ, hχ, rfl⟩
    rw [← neg_sub, inner_neg_left, neg_eq_zero]
    exact h.inner_sub_eq_zero hχ
  · have hmem : ι χ ∈ S.map (ι : V →ₗ[ℝ] H) := Submodule.mem_map_of_mem hχ
    rw [← hg, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hmem]

/-- *Stability of the pivot projection*: {lean}`‖ι p‖ ≤ ‖g‖`. -/
theorem norm_le_of_isPivotProjection (h : IsPivotProjection ι S g p) : ‖ι p‖ ≤ ‖g‖ := by
  have hp := h.inner_eq p h.mem
  rw [real_inner_self_eq_norm_sq] at hp
  have := real_inner_le_norm g (ι p)
  nlinarith [norm_nonneg (ι p), norm_nonneg g]

/-- Pivot projections are unique when {lean}`ι` is injective on {lean}`S`. -/
theorem IsPivotProjection.unique (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0)
    (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g p') : p = p' := by
  have hd := h.sub h'
  rw [sub_self] at hd
  exact sub_eq_zero.1 <| hι _ hd.mem <| by
    simpa using norm_le_of_isPivotProjection hd

variable (ι S) in
/-- *Existence and uniqueness of the pivot projection.* If {lean}`ι` is injective on the
finite-dimensional trial space {lean}`S`, every $`g \in H` has a unique pivot projection onto
{lean}`S`. -/
theorem existsUnique_isPivotProjection [FiniteDimensional ℝ S]
    (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0) (g : H) : ∃! p, IsPivotProjection ι S g p := by
  obtain ⟨p, hp, hpg⟩ :=
    Submodule.mem_map.1 ((S.map (ι : V →ₗ[ℝ] H)).starProjection_apply_mem g)
  have h : IsPivotProjection ι S g p :=
    isPivotProjection_iff_mem_and_starProjection_eq.2 ⟨hp, hpg.symm⟩
  exact ⟨p, h, fun p' h' => h'.unique hι h⟩

end Pivot

/-! ### Ritz projections of a differentiable curve -/

section RitzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If {lean}`a` is nondegenerate on the finite-dimensional trial space {lean}`S` and {lean}`u` is
differentiable at {lean}`t` within {lean}`s`, the Ritz projections {lean}`Ru` of {lean}`u` on
{lean}`s` are differentiable at {lean}`t` within {lean}`s`, with derivative the Ritz projection of
$`u'(t)`. -/
theorem hasDerivWithinAt_of_isRitzProjection {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V}
    [FiniteDimensional ℝ S] (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) {u Ru : ℝ → V}
    {u' r : V} {s : Set ℝ} {t : ℝ} (hR : ∀ τ ∈ s, IsRitzProjection a S (u τ) (Ru τ))
    (hu : HasDerivWithinAt u u' s t) (hr : IsRitzProjection a S u' r) (ht : t ∈ s) :
    HasDerivWithinAt Ru r s t := by
  obtain ⟨R, hRw⟩ := exists_continuousLinearMap_isRitzProjection a S hnd
  rw [hr.unique hnd (hRw u')]
  exact (R.hasFDerivAt.comp_hasDerivWithinAt t hu).congr_of_mem
    (fun τ hτ ↦ (hR τ hτ).unique hnd (hRw (u τ))) ht

end RitzMap

end TauCeti
