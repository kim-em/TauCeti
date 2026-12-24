/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Basic
public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice

import Mathlib.LinearAlgebra.Dimension.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattice normal vectors of a cone along a facet

Let $`\tau` be a facet of a lattice-rational cone $`\sigma`, so that the real span of $`\sigma` has
one more dimension than that of $`\tau`. The quotient $`N_{\sigma} / N_{\tau}` of the sublattices
spanned by the two cones is then a lattice of rank one, and exactly one of its two generators points
into $`\sigma`. A lift $`n_{\sigma,\tau} \in N_{\sigma}` of that generator is a _lattice normal_ of
$`\sigma` along $`\tau`. It is determined modulo $`N_{\tau}`, so every integral character vanishing
on $`N_{\tau}` takes a well-defined value on it.

Lattice normals are the coefficients of the balancing condition of Minkowski weights on a complete
fan, which describe the operational Chow groups of the toric variety: a weight on the cones of
codimension $`j` is balanced at a cone $`\tau` of codimension $`j + 1` when
$`\sum_{\sigma \supset \tau} c(\sigma) \langle u, n_{\sigma,\tau}\rangle = 0` for every character
$`u` vanishing on $`\tau`.

## Main declarations

* {forward}`TauCeti.Toric.IsLatticeNormal`: $`n` lies in $`N_{\sigma}`, generates $`N_{\sigma}`
  modulo $`N_{\tau}`, and points into $`\sigma`: some lattice vector of $`\sigma` is a positive
  multiple of $`n` modulo $`N_{\tau}`.
* {forward}`TauCeti.Toric.exists_isLatticeNormal`: a lattice-rational cone has a lattice normal
  along every lattice-rational subcone of one dimension less.
* {forward}`TauCeti.Toric.IsLatticeNormal.sub_mem`: along a face, a lattice normal is unique modulo
  $`N_{\tau}`.
* {forward}`TauCeti.Toric.IsLatticeNormal.apply_eq`: so characters vanishing on $`N_{\tau}` take the
  same value on any two lattice normals.
* {forward}`TauCeti.Toric.latticeNormal`: a chosen lattice normal, with
  {forward}`TauCeti.Toric.isLatticeNormal_latticeNormal` for facets.

## References

* W. Fulton and B. Sturmfels, _Intersection theory on toric varieties_, Topology 36 (1997),
  §1 and §2.
* W. Fulton, _Introduction to Toric Varieties_, §5.1.
-/

public section

open Module

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ τ : PointedCone ℝ V}

/-- A lattice vector {lean}`n` is a _lattice normal_ of the cone {lean}`σ` along {lean}`τ` when it
lies in the sublattice $`N_{\sigma}`, generates $`N_{\sigma}` modulo $`N_{\tau}`, and points into
{lean}`σ`: some lattice vector of {lean}`σ` is a positive multiple of {lean}`n` modulo $`N_{\tau}`.
When {lean}`τ` is a facet of {lean}`σ`, the class of {lean}`n` is the generator of the rank-one
lattice $`N_{\sigma} / N_{\tau}` on the side of {lean}`σ`. -/
structure IsLatticeNormal (i : N →+ V) (τ σ : PointedCone ℝ V) (n : N) : Prop where
  /-- A lattice normal lies in the sublattice of {lean}`σ`. -/
  mem : n ∈ coneSublattice i σ
  /-- A lattice normal generates the sublattice of {lean}`σ` modulo that of {lean}`τ`. -/
  exists_sub_zsmul_mem : ∀ m ∈ coneSublattice i σ, ∃ k : ℤ, m - k • n ∈ coneSublattice i τ
  /-- A lattice normal points into {lean}`σ`. -/
  exists_pos : ∃ g : N, i g ∈ σ ∧ ∃ k : ℤ, 0 < k ∧ g - k • n ∈ coneSublattice i τ

/-- If $`\tau \le \sigma` are lattice rational and the span of {lean}`σ` has one more dimension, the
quotient $`N_{\sigma} / N_{\tau}` is torsion free of rank one, hence cyclic: some
$`e \in N_{\sigma}` generates $`N_{\sigma}` modulo $`N_{\tau}`. -/
private theorem exists_generator (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    (hτ : IsLatticeRational i τ) (hτσ : τ ≤ σ)
    (hdim : finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 =
      finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    ∃ e ∈ coneSublattice i σ, ∀ m ∈ coneSublattice i σ,
      ∃ k : ℤ, m - k • e ∈ coneSublattice i τ := by
  have := hi.free
  have := hi.finite
  set L := (coneSublattice i σ).toIntSubmodule
  set L' := (coneSublattice i τ).toIntSubmodule.comap L.subtype
  have hrank : finrank ℤ (L ⧸ L') = 1 := by
    have h := Submodule.finrank_quotient_add_finrank L'
    rw [(Submodule.comapSubtypeEquivOfLe (coneSublattice_mono (i := i) hτσ)).finrank_eq,
      hτ.finrank_coneSublattice hi, hσ.finrank_coneSublattice hi, ← hdim] at h
    omega
  have : IsTorsionFree ℤ (L ⧸ L') := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro k x hkx
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkx
      rw [or_iff_not_imp_left, Submodule.Quotient.mk_eq_zero]
      exact fun hk ↦ mem_coneSublattice_of_zsmul_mem hk hkx
  -- Lift the generator of the free rank-one quotient.
  let b := Module.finBasisOfFinrankEq ℤ (L ⧸ L') hrank
  obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective L' (b 0)
  refine ⟨e, e.property, fun m hm ↦ ⟨b.repr (Submodule.Quotient.mk ⟨m, hm⟩) 0, ?_⟩⟩
  have h := b.sum_repr (Submodule.Quotient.mk ⟨m, hm⟩)
  rw [Fin.sum_univ_one, ← he, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at h
  rw [Submodule.mem_comap, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe] at h
  simpa only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul] using h

/-- A lattice-rational cone {lean}`σ` has a lattice normal along every lattice-rational cone
$`\tau \le \sigma` whose real span has one dimension less. -/
theorem exists_isLatticeNormal (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    (hτ : IsLatticeRational i τ) (hτσ : τ ≤ σ)
    (hdim : finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 =
      finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    ∃ n, IsLatticeNormal i τ σ n := by
  -- The quotient `N_σ / N_τ` is torsion free of rank one, and one of its two generators is
  -- positive on a lattice vector of `σ` outside `N_τ`.
  obtain ⟨e, he, hgen⟩ := exists_generator hi hσ hτ hτσ hdim
  obtain ⟨g, hgσ, hgτ⟩ := hσ.exists_mem_notMem_coneSublattice (τ := τ) fun hle ↦ by
    have := hi.finiteDimensional
    have := Submodule.finrank_mono hle
    omega
  -- The sign of the coefficient of `g` decides which of `e` and `-e` points into `σ`.
  obtain ⟨k, hgk⟩ := hgen g (mem_coneSublattice.2 (Submodule.subset_span hgσ))
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero] at hgk
    exact hgτ hgk
  rcases hk.lt_or_gt with hk | hk
  · refine ⟨-e, neg_mem he, fun m hm ↦ ?_, g, hgσ, -k, neg_pos.2 hk, by simpa using hgk⟩
    obtain ⟨l, hl⟩ := hgen m hm
    exact ⟨-l, by simpa using hl⟩
  · exact ⟨e, he, hgen, g, hgσ, k, hk, hgk⟩

namespace IsLatticeNormal

variable {n n' : N}

/-- Two lattice normals pointing in opposite directions modulo $`N_{\tau}` lie in $`N_{\tau}`:
otherwise the lattice vectors of {lean}`σ` witnessing their positivity would add up to a vector of
the face {lean}`τ`, forcing them into {lean}`τ`. -/
private theorem mem_of_add_mem (hτσ : τ.IsFaceOf σ) (hn : IsLatticeNormal i τ σ n)
    (hn' : IsLatticeNormal i τ σ n') (hadd : n + n' ∈ coneSublattice i τ) :
    n ∈ coneSublattice i τ := by
  obtain ⟨g, hg, k, hk, hgk⟩ := hn.exists_pos
  obtain ⟨g', hg', k', hk', hgk'⟩ := hn'.exists_pos
  have hsum : k' • g + k • g' ∈ coneSublattice i τ := by
    have := add_mem (add_mem (zsmul_mem hgk k') (zsmul_mem hgk' k)) (zsmul_mem hadd (k * k'))
    convert this using 1
    simp only [smul_sub, smul_add, smul_smul, mul_comm k' k]
    abel
  have hmem : (k' : ℝ) • i g + (k : ℝ) • i g' ∈ τ := by
    refine hτσ.mem_of_mem_span (add_mem (σ.smul_mem (by positivity) hg)
      (σ.smul_mem (by positivity) hg')) ?_
    simpa [Int.cast_smul_eq_zsmul] using hsum
  have hgτ : i g ∈ τ := by
    have h := hτσ.mem_of_add_mem_left (σ.smul_mem (by positivity) hg)
      (σ.smul_mem (by positivity) hg') hmem
    simpa [smul_smul, (show (k' : ℝ) ≠ 0 by positivity)] using
      τ.smul_mem (inv_nonneg.2 (show (0 : ℝ) ≤ k' by positivity)) h
  have hkn : k • n ∈ coneSublattice i τ := by
    simpa using sub_mem (mem_coneSublattice.2 (Submodule.subset_span hgτ)) hgk
  exact mem_coneSublattice_of_zsmul_mem hk.ne' hkn

/-- Along a face {lean}`τ` of {lean}`σ`, a lattice normal is unique modulo the sublattice
$`N_{\tau}`. -/
theorem sub_mem (hτσ : τ.IsFaceOf σ) (hn : IsLatticeNormal i τ σ n)
    (hn' : IsLatticeNormal i τ σ n') : n - n' ∈ coneSublattice i τ := by
  obtain ⟨a, ha⟩ := hn'.exists_sub_zsmul_mem n hn.mem
  obtain ⟨b, hb⟩ := hn.exists_sub_zsmul_mem n' hn'.mem
  -- If `n` lies in `N_τ`, so does `n'`.
  have hτ : n ∈ coneSublattice i τ → n - n' ∈ coneSublattice i τ := fun h ↦
    _root_.sub_mem h (by simpa using add_mem hb (zsmul_mem h b))
  have hab : (1 - a * b) • n ∈ coneSublattice i τ := by
    convert add_mem ha (zsmul_mem hb a) using 1
    simp only [sub_smul, one_smul, smul_sub, smul_smul]
    abel
  by_cases h1 : a * b = 1
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
    · simpa using ha
    · exact hτ (mem_of_add_mem hτσ hn hn' (by simpa using ha))
  · exact hτ (mem_coneSublattice_of_zsmul_mem (sub_ne_zero.2 (Ne.symm h1)) hab)

/-- Along a face {lean}`τ` of {lean}`σ`, an integral character vanishing on $`N_{\tau}` takes the
same value on any two lattice normals. -/
theorem apply_eq (hτσ : τ.IsFaceOf σ) (hn : IsLatticeNormal i τ σ n)
    (hn' : IsLatticeNormal i τ σ n') {u : N →+ ℤ} (hu : coneSublattice i τ ≤ u.ker) :
    u n = u n' := by
  simpa [sub_eq_zero] using hu (hn.sub_mem hτσ hn')

end IsLatticeNormal

/-- A chosen lattice normal of {lean}`σ` along {lean}`τ`. It satisfies {name}`IsLatticeNormal`
whenever some lattice normal exists, in particular along every facet of a lattice-rational cone
({forward}`isLatticeNormal_latticeNormal`); characters vanishing on $`N_{\tau}` do not see the
choice ({name}`IsLatticeNormal.apply_eq`). -/
noncomputable def latticeNormal (i : N →+ V) (τ σ : PointedCone ℝ V) : N :=
  Classical.epsilon (IsLatticeNormal i τ σ)

/-- Along a lattice-rational subcone of one dimension less, the chosen lattice normal is a lattice
normal. -/
theorem isLatticeNormal_latticeNormal (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ)
    (hτ : IsLatticeRational i τ) (hτσ : τ ≤ σ)
    (hdim : finrank ℝ (Submodule.span ℝ (τ : Set V)) + 1 =
      finrank ℝ (Submodule.span ℝ (σ : Set V))) :
    IsLatticeNormal i τ σ (latticeNormal i τ σ) :=
  Classical.epsilon_spec (exists_isLatticeNormal hi hσ hτ hτσ hdim)

end TauCeti.Toric
