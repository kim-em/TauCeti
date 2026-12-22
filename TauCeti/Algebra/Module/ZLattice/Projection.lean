/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.InnerProductSpace.Projection.Basis
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Projecting a lattice along a rational subspace

Let $`\Delta` be a discrete full lattice in a finite-dimensional real inner product space $`E` and
$`W` a real subspace. The intersection $`\Delta \cap W` is recorded as the lattice
{name}`ZLattice.comap` ℝ Δ W.subtype, the pullback of Δ along the inclusion W.subtype
({name}`Submodule.subtype`) over ℝ, in $`W`, and $`W` is rational for $`\Delta` when
$`\Delta \cap W` spans $`W`. In that case $`\Delta` has a basis whose first $`\dim W` vectors form a
basis of $`\Delta \cap W` ({name}`ZLattice.exists_basis_sum_finrank`), and the first block of such a
basis spans $`W` over $`\mathbb{R}` ({name}`ZLattice.span_range_ofZLatticeBasis_inl`), both in
{module}`TauCeti.Algebra.Module.ZLattice.AdaptedBasis`.

Let $`\pi : E \to W^\perp` be the orthogonal projection. For a basis of $`\Delta` whose first block
spans $`W`, the projections of the second block are a real basis of $`W^\perp` whose
$`\mathbb{Z}`-span is the image $`\pi(\Delta)`
({forward}`ZLattice.span_orthogonalProjectionInr_ofZLatticeBasis`). So if $`W` is rational for
$`\Delta`, the projection $`\pi(\Delta)` is a full lattice in $`W^\perp`, and its covolume is the
covolume of $`\Delta` divided by the covolume of $`\Delta \cap W`, all covolumes being taken for the
intrinsic volumes of $`E`, $`W` and $`W^\perp`
({forward}`ZLattice.covolume_map_orthogonalProjectionOnto`). No unimodularity or self-duality of
$`\Delta` is assumed.

## Main results

* {forward}`ZLattice.span_orthogonalProjectionInr_ofZLatticeBasis`: the projections to $`W^\perp` of
  the second block of a basis of $`\Delta` whose first block spans $`W` span $`\pi(\Delta)` over
  $`\mathbb{Z}`.
* {forward}`ZLattice.discreteTopology_map_orthogonalProjectionOnto`,
  {forward}`ZLattice.isZLattice_map_orthogonalProjectionOnto`: if $`\Delta \cap W` spans $`W`, then
  $`\pi(\Delta)` is a discrete full lattice in $`W^\perp`.
* {forward}`ZLattice.covolume_map_orthogonalProjectionOnto`: if $`\Delta \cap W` spans $`W`, then
  $`\operatorname{covolume}(\pi(\Delta)) = \operatorname{covolume}(\Delta) / \operatorname{covolume}(\Delta \cap W)`.

## References

* T. Horesh and Y. Karasik, _Equidistribution of primitive lattices in ℝⁿ_, Q. J. Math. 74
  (2023), 1253–1294, Proposition B.4, p. 1290.
-/

public section

open MeasureTheory Module Submodule

namespace ZLattice

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Δ : Submodule ℤ E} [DiscreteTopology Δ] [IsZLattice ℝ Δ] {W : Submodule ℝ E}

/-- *The projected basis spans the projected lattice.* Let {lean}`b` be a basis of a full lattice
{lean}`Δ` indexed by $`\iota \oplus \kappa` whose first block spans {lean}`W`. The
$`\mathbb{Z}`-span of the projections to {lean}`Wᗮ` of the second block is the image of {lean}`Δ`
under the orthogonal projection to {lean}`Wᗮ`. -/
theorem span_orthogonalProjectionInr_ofZLatticeBasis {ι κ : Type*} (b : Basis (ι ⊕ κ) ℤ Δ)
    (hW : span ℝ (Set.range (b.ofZLatticeBasis ℝ Δ ∘ Sum.inl)) = W) :
    span ℤ (Set.range ((b.ofZLatticeBasis ℝ Δ).orthogonalProjectionInr hW)) =
      Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ) := by
  conv_rhs => rw [← b.ofZLatticeBasis_span ℝ Δ]
  rw [Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (span_mono ?_) (span_le.2 ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨.inr j, by simp⟩
  · rintro _ ⟨i | j, rfl⟩
    · have hi : (b (.inl i) : E) ∈ W := by
        rw [← hW, ← b.ofZLatticeBasis_apply ℝ Δ]
        exact subset_span ⟨i, rfl⟩
      simp [orthogonalProjectionOnto_orthogonal_apply_eq_zero hi]
    · exact subset_span ⟨j, by simp⟩

/-- The projection of a full lattice to the orthogonal complement of a rational subspace is the
$`\mathbb{Z}`-span of a real basis of the complement. -/
private theorem exists_basis_span_eq_map_orthogonalProjectionOnto
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    ∃ (s : ℕ) (q : Basis (Fin s) ℝ Wᗮ),
      span ℤ (Set.range q) =
        Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ) := by
  obtain ⟨s, b, c, -, hbc⟩ := exists_basis_sum_finrank Δ hL
  have hW := span_range_ofZLatticeBasis_inl hL b c hbc
  exact ⟨s, _, span_orthogonalProjectionInr_ofZLatticeBasis b hW⟩

/-- If $`\Delta \cap W` spans {lean}`W`, the projection of {lean}`Δ` to {lean}`Wᗮ` is discrete. -/
theorem discreteTopology_map_orthogonalProjectionOnto
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    DiscreteTopology (Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ)) := by
  obtain ⟨s, q, hq⟩ := exists_basis_span_eq_map_orthogonalProjectionOnto hL
  rw [← hq]
  infer_instance

/-- If $`\Delta \cap W` spans {lean}`W`, the projection of {lean}`Δ` to {lean}`Wᗮ` spans {lean}`Wᗮ`.
Its discreteness, required to state this, is
{name}`ZLattice.discreteTopology_map_orthogonalProjectionOnto`. -/
theorem isZLattice_map_orthogonalProjectionOnto
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤)
    [DiscreteTopology (Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ))] :
    IsZLattice ℝ (Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ)) := by
  obtain ⟨s, q, hq⟩ := exists_basis_span_eq_map_orthogonalProjectionOnto hL
  exact ⟨hq ▸ ZSpan.span_top q⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- *The covolume of a projected lattice.* If the intersection of a full lattice {lean}`Δ` with a
real subspace {lean}`W` spans {lean}`W`, the projection of {lean}`Δ` to {lean}`Wᗮ` has covolume
$`\operatorname{covolume}(\Delta) / \operatorname{covolume}(\Delta \cap W)`, each covolume being
taken for the volume of the inner product of {lean}`E`, {lean}`W` or {lean}`Wᗮ`. -/
theorem covolume_map_orthogonalProjectionOnto
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    covolume (Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ)) =
      covolume Δ / covolume (ZLattice.comap ℝ Δ W.subtype) := by
  have : IsZLattice ℝ (ZLattice.comap ℝ Δ W.subtype) := ⟨hL⟩
  obtain ⟨s, b, c, -, hbc⟩ := exists_basis_sum_finrank Δ hL
  have hW := span_range_ofZLatticeBasis_inl hL b c hbc
  set q := (b.ofZLatticeBasis ℝ Δ).orthogonalProjectionInr hW
  have hq := span_orthogonalProjectionInr_ofZLatticeBasis b hW
  -- The squared covolumes are Gram determinants, and the Gram determinant of `b` splits.
  have hgram : (Matrix.gram ℝ fun x ↦ (b x : E)).det =
      (Matrix.gram ℝ fun i ↦ ((c i : W) : E)).det *
        (Matrix.gram ℝ fun j ↦ ((q j : Wᗮ) : E)).det := by
    have hsplit : (fun x ↦ (b x : E)) =
        Sum.elim (fun i ↦ (b (.inl i) : E)) (fun j ↦ (b (.inr j) : E)) := by
      ext (i | j) <;> simp
    rw [hsplit, Matrix.det_gram_sumElim_eq_mul_det_gram_starProjection _ _
      (by simpa [Function.comp_def] using hW)]
    simp [q, hbc, coe_orthogonalProjectionOnto_apply]
  have hsq : covolume Δ ^ 2 = (covolume (ZLattice.comap ℝ Δ W.subtype) *
      covolume (Δ.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ))) ^ 2 := by
    rw [mul_pow, covolume_sq_eq_det_gram Δ b, covolume_sq_eq_det_gram _ c, ← hq,
      covolume_span_sq_eq_det_gram q, hgram, ← W.subtypeₗᵢ.gram_comp, ← Wᗮ.subtypeₗᵢ.gram_comp]
    simp [Function.comp_def]
  have hP := covolume_pos (span ℤ (Set.range q)) volume
  rw [hq] at hP
  have hL' := covolume_pos (ZLattice.comap ℝ Δ W.subtype) volume
  rw [eq_div_iff hL'.ne', mul_comm]
  exact (pow_left_inj₀ (covolume_pos Δ volume).le (mul_pos hL' hP).le two_ne_zero).1 hsq |>.symm

end InnerProductSpace

end ZLattice
