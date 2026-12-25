/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
public import TauCeti.MeasureTheory.Group.Lattice
public import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SpecialLinearTwo
public import TauCeti.MeasureTheory.Measure.Haar.Unimodular
public import TauCeti.NumberTheory.Modular
public import TauCeti.NumberTheory.Modular.Orbits
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{SL}(2, \mathbb{Z})` is a nonuniform lattice in $`\operatorname{SL}(2, \mathbb{R})`

Let $`\Gamma` be a discrete subgroup of $`\operatorname{SL}(2, \mathbb{R})` and
$`F \subseteq \mathbb{H}` a set of finite hyperbolic area meeting every $`\Gamma`-orbit of the upper
half-plane. The preimage of $`F` under the orbit map $`g \mapsto g \cdot i` has Haar measure the
area of $`F` ({name}`Matrix.SpecialLinearGroup.volume_preimage_smul_I`), and its translates by
$`\Gamma` cover $`\operatorname{SL}(2, \mathbb{R})`, so every fundamental domain of $`\Gamma` acting
by left multiplication has measure at most the area of $`F`. For
$`\Gamma = \operatorname{SL}(2, \mathbb{Z})` the standard modular fundamental domain is such a set,
of area $`\pi / 3`.

A countable subgroup acting on the left with a fundamental domain of finite Haar measure forces the
modular character to be trivial
({name}`MeasureTheory.IsFundamentalDomain.isMulRightInvariant_of_measure_ne_top`). So
$`\operatorname{SL}(2, \mathbb{Z})` shows that $`\operatorname{SL}(2, \mathbb{R})` is unimodular:
its Haar measure is right invariant and invariant under inversion. Inversion then turns fundamental
domains of the left action into fundamental domains of the right action $`g \mapsto g \gamma` with
the same measure, which is the lattice condition {name}`Subgroup.IsLattice`
({name}`Subgroup.isLattice_of_isFundamentalDomain_measure_lt_top`).

The lattice $`\operatorname{SL}(2, \mathbb{Z})` is not uniform: if
$`K \cdot \operatorname{SL}(2, \mathbb{Z}) = \operatorname{SL}(2, \mathbb{R})` for a compact $`K`,
every point of $`\mathbb{H}` would be an $`\operatorname{SL}(2, \mathbb{Z})`-translate of a point of
the compact set $`K^{-1} \cdot i`, whose imaginary parts lie in some $`[m, M]` with $`m > 0`. But
the translates of $`i y` by $`\operatorname{SL}(2, \mathbb{Z})` have imaginary part $`y` or at most
$`1 / y`, because $`\operatorname{Im}(\gamma \cdot z) = \operatorname{Im}(z) / |c z + d|^2`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.instCountableRangeMapIntCast`: the image of
  $`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{SL}(2, \mathbb{R})` is countable.
* {forward}`Matrix.SpecialLinearGroup.instIsMulRightInvariantSL2R`:
  $`\operatorname{SL}(2, \mathbb{R})` is unimodular.
* {forward}`Subgroup.isLattice_of_forall_exists_smul_mem`: a discrete subgroup of
  $`\operatorname{SL}(2, \mathbb{R})` whose orbits on $`\mathbb{H}` all meet a set of finite area is
  a lattice.
* {forward}`Matrix.SpecialLinearGroup.isLattice_range_map_intCast`:
  $`\operatorname{SL}(2, \mathbb{Z})` is a lattice in $`\operatorname{SL}(2, \mathbb{R})`.
* {forward}`Matrix.SpecialLinearGroup.not_isUniformLattice_range_map_intCast`: it is not a uniform
  lattice.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
* Dave Witte Morris, _Introduction to Arithmetic Groups_, Deductive Press, 2015, §4.1.
-/

public section

open MeasureTheory Measure Set UpperHalfPlane
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups ENNReal Pointwise

namespace Subgroup

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

/-- If every {lean}`Γ`-orbit of $`\mathbb{H}` meets {lean}`F`, a discrete subgroup {lean}`Γ` of
$`\operatorname{SL}(2, \mathbb{R})` acting by left multiplication has a measurable fundamental
domain of Haar measure at most the area of {lean}`F`. -/
theorem exists_isFundamentalDomain_volume_le_of_forall_exists_smul_mem {F : Set ℍ}
    (hF : ∀ z : ℍ, ∃ γ ∈ Γ, γ • z ∈ F) :
    ∃ D : Set SL(2, ℝ), MeasurableSet D ∧ IsFundamentalDomain Γ D volume ∧ volume D ≤ volume F := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨D, hDm, hD⟩ := Γ.exists_isFundamentalDomain_mul_left (volume : Measure SL(2, ℝ))
  refine ⟨D, hDm, hD, ?_⟩
  -- the `Γ`-translates of the preimage of `F` under the orbit map cover `SL(2, ℝ)`
  have hcov : D ⊆ ⋃ γ : Γ, γ • ((· • I) ⁻¹' F : Set SL(2, ℝ)) := fun x _ ↦ by
    obtain ⟨γ, hγ, hγx⟩ := hF (x • I)
    refine mem_iUnion.mpr ⟨⟨γ, hγ⟩⁻¹, ?_⟩
    simpa [mem_smul_set_iff_inv_smul_mem, mul_smul] using hγx
  exact (hD.measure_le_of_subset_iUnion_smul hcov).trans
    (Matrix.SpecialLinearGroup.volume_preimage_smul_I F).le

end Subgroup

namespace Matrix.SpecialLinearGroup

/-- Every orbit of $`\operatorname{SL}(2, \mathbb{Z})` on $`\mathbb{H}` meets the standard
fundamental domain. -/
private theorem forall_exists_smul_mem_fd :
    ∀ z : ℍ, ∃ γ ∈ (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range,
      γ • z ∈ ModularGroup.fd := fun z ↦ by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  exact ⟨map (Int.castRingHom ℝ) g, ⟨g, rfl⟩, by simpa using hg⟩

/-- The image of $`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{SL}(2, \mathbb{R})` is
countable, as a discrete subgroup of a second countable group. -/
instance instCountableRangeMapIntCast :
    Countable (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range :=
  countable_of_Lindelof_of_discrete

/-- *$`\operatorname{SL}(2, \mathbb{R})` is unimodular.* Its Haar measure is right invariant:
$`\operatorname{SL}(2, \mathbb{Z})` acting by left multiplication has a fundamental domain of finite
measure, which forces the modular character to be trivial. -/
instance instIsMulRightInvariantSL2R : (volume : Measure SL(2, ℝ)).IsMulRightInvariant := by
  obtain ⟨D, -, hD, hDF⟩ :=
    Subgroup.exists_isFundamentalDomain_volume_le_of_forall_exists_smul_mem
      forall_exists_smul_mem_fd
  exact hD.isMulRightInvariant_of_measure_ne_top
    (hDF.trans_lt ModularGroup.volume_fd_lt_top).ne

/-- The Haar measure of $`\operatorname{SL}(2, \mathbb{R})` is invariant under inversion. -/
instance instIsInvInvariantSL2R : (volume : Measure SL(2, ℝ)).IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant _

end Matrix.SpecialLinearGroup

namespace Subgroup

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

/-- *A criterion for lattices in $`\operatorname{SL}(2, \mathbb{R})`.* A discrete subgroup of
$`\operatorname{SL}(2, \mathbb{R})` whose orbits on $`\mathbb{H}` all meet a set of finite
hyperbolic area is a lattice. -/
theorem isLattice_of_forall_exists_smul_mem {F : Set ℍ} (hFv : volume F ≠ ∞)
    (hF : ∀ z : ℍ, ∃ γ ∈ Γ, γ • z ∈ F) : Γ.IsLattice volume := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨D, -, hD, hDF⟩ := exists_isFundamentalDomain_volume_le_of_forall_exists_smul_mem hF
  exact isLattice_of_isFundamentalDomain_measure_lt_top hD (hDF.trans_lt hFv.lt_top)

end Subgroup

namespace Matrix.SpecialLinearGroup

/-- *$`\operatorname{SL}(2, \mathbb{Z})` is a lattice in $`\operatorname{SL}(2, \mathbb{R})`.* -/
theorem isLattice_range_map_intCast :
    (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range.IsLattice volume :=
  Subgroup.isLattice_of_forall_exists_smul_mem ModularGroup.volume_fd_lt_top.ne
    forall_exists_smul_mem_fd

/-- *$`\operatorname{SL}(2, \mathbb{Z})` is not a uniform lattice in
$`\operatorname{SL}(2, \mathbb{R})`.* If
$`K \cdot \operatorname{SL}(2, \mathbb{Z}) = \operatorname{SL}(2, \mathbb{R})` for a compact $`K`,
every point of $`\mathbb{H}` would be a translate of a point of $`K^{-1} \cdot i`, whose imaginary
parts lie in some $`[m, M]` with $`m > 0`; but the translates of $`i y` have imaginary part $`y` or
at most $`1 / y` ({name}`ModularGroup.im_smul_eq_or_le_inv`). -/
theorem not_isUniformLattice_range_map_intCast :
    ¬ (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range.IsUniformLattice volume := by
  intro h
  obtain ⟨K, hK, hKΓ⟩ := h.exists_isCompact_mul_eq_univ
  have hKne : K.Nonempty := by
    by_contra hK0
    rw [not_nonempty_iff_eq_empty.mp hK0, Set.empty_mul] at hKΓ
    exact empty_ne_univ hKΓ
  -- the imaginary parts of `K⁻¹ • i` lie in `[m, M]`, `m > 0`
  have hcont : Continuous fun k : SL(2, ℝ) ↦ (k⁻¹ • I).im :=
    UpperHalfPlane.continuous_im.comp (continuous_inv.smul continuous_const)
  obtain ⟨k₀, -, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  obtain ⟨k₁, -, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  set m := (k₀⁻¹ • I).im
  set M := (k₁⁻¹ • I).im
  have hm : 0 < m := UpperHalfPlane.im_pos _
  set y := max M m⁻¹ + 1
  have hy : 0 < y := by positivity
  let w : ℍ := ⟨y * Complex.I, by simpa using hy⟩
  have hw : w.im = y := by simp [w, UpperHalfPlane.im]
  obtain ⟨k, hk, γ, ⟨g, rfl⟩, hkγ⟩ : (toSL2R w)⁻¹ ∈ K * (_ : Set SL(2, ℝ)) :=
    hKΓ ▸ mem_univ _
  -- `k⁻¹ • i = g • w`
  have hkw : k⁻¹ • I = g • w := by
    rw [inv_smul_I_eq_smul_of_mul_eq_toSL2R_inv (b := map (Int.castRingHom ℝ) g) hkγ]
    simp only [ModularGroup.sl_moeb, toGL_smul]
  have hlo : m ≤ (g • w).im := hkw ▸ hmin hk
  have hhi : (g • w).im ≤ M := hkw ▸ hmax hk
  rcases ModularGroup.im_smul_eq_or_le_inv g w with h | h
  · rw [h, hw] at hhi
    linarith [le_max_left M m⁻¹]
  · rw [hw] at h
    have : y⁻¹ < m := by
      rw [inv_lt_comm₀ hy hm]
      linarith [le_max_right M m⁻¹]
    linarith

end Matrix.SpecialLinearGroup
