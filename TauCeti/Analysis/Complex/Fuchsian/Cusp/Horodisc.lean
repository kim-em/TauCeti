/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate
import TauCeti.Analysis.Complex.Fuchsian.Cusp.ChangeScaling
import TauCeti.Analysis.Complex.Fuchsian.Shimizu
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Precisely invariant horodiscs at a cusp

Let $`D` be a normalized cusp datum of $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, with scaling
$`\sigma` and width $`w`. The _horodisc of height $`A`_ at the cusp of $`D` is the set
$`\{z \mid A < \operatorname{Im}(\sigma \cdot z)\}`: in the scaling coordinate it is the half-plane
above height $`A`, and it is exactly the preimage of a punctured disc under the exponential
coordinate ({name}`TauCeti.Subgroup.CuspDatum.norm_qCoordinate_lt_iff`).

The cusp stabilizer permutes each horodisc, because in the scaling coordinate it acts by
translations. The point of this file is the converse for a discrete $`\Gamma`: as soon as the height
is at least the width, nothing else does. An element of $`\Gamma` moving a point of the horodisc
back into the horodisc lies in the cusp stabilizer, so two elements of $`\Gamma` in different cosets
of the stabilizer carry the horodisc to disjoint sets. This is the _precise invariance_ that makes
the horodisc descend to a punctured-disc neighbourhood of the cusp in the quotient.

Horodiscs are also the thin part of the cusp stabilizer. The translation by $`n \cdot w` moves a
point at height $`y` a hyperbolic distance $`d` with
$`\operatorname{sinh}(d / 2) = |n| \cdot w / (2 \cdot y)`, so the points moved less than
$`\varepsilon` by some nonidentity element of the stabilizer form the horodisc of height
$`w / (2 \cdot \operatorname{sinh}(\varepsilon / 2))`.

The same argument separates horodiscs at two different cusps. If $`g \in \Gamma` does not carry the
cusp of a second datum $`D'` to the cusp of $`D`, then the heights of $`g \cdot z` above the cusp of
$`D` and of $`z` above the cusp of $`D'` have product at most
$`\operatorname{width}(D) \cdot \operatorname{width}(D')`. Hence horodiscs whose heights are at
least the widths never meet across such an element, and at two cusps that are not
$`\Gamma`-equivalent their images in the orbit space $`\Gamma \backslash \mathbb{H}` are disjoint.
These disjoint punctured-disc neighbourhoods of inequivalent cusps are what separate distinct cusp
points once they are adjoined to the quotient, while at two $`\Gamma`-equivalent cusps the horodisc
images agree up to a rescaling of the height, so that the neighbourhoods adjoined at a cusp orbit do
not depend on the chosen representative. The same inequality shows that orbits stay uniformly low
near any point of $`\mathbb{H}`, which separates a point of the orbit space from every adjoined
cusp.

All of these bounds are Shimizu's lemma
({name}`Subgroup.im_smul_mul_im_le_abs_mul_of_upperRightHom_mem`), applied to the conjugate group
$`\sigma \Gamma \sigma^{-1}`, which contains the translation by $`w` and is again discrete.

## Main results

* {forward}`TauCeti.Subgroup.CuspDatum.smul_horodisc_of_mem_stabilizer`: the cusp stabilizer
  preserves every horodisc.
* {forward}`TauCeti.Subgroup.CuspDatum.mem_horodisc_iff_exists_dist_smul_lt`: the points moved less
  than $`\varepsilon` by a nonidentity element of the cusp stabilizer form the horodisc of height
  $`\operatorname{width}(D) / (2 \cdot \operatorname{sinh}(\varepsilon / 2))`.
* {forward}`TauCeti.Subgroup.CuspDatum.im_scaling_smul_smul_mul_im_scaling_smul_le`: Shimizu's
  inequality comparing the heights above two cusps.
* {forward}`TauCeti.Subgroup.CuspDatum.disjoint_smul_horodisc_horodisc`: an element of $`\Gamma` not
  carrying one cusp to the other carries a high horodisc at the first off a high horodisc at the
  second.
* {forward}`TauCeti.Subgroup.CuspDatum.mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc`: precise
  invariance, and
  {forward}`TauCeti.Subgroup.CuspDatum.smul_cusp_eq_of_mem_horodisc_of_smul_mem_horodisc`, its form
  for the lifts of $`\Gamma` to $`\operatorname{SL}(2, \mathbb{R})`.
* {forward}`TauCeti.Subgroup.CuspDatum.disjoint_smul_horodisc` and
  {forward}`TauCeti.Subgroup.CuspDatum.disjoint_smul_horodisc_self`: the translates of a high
  horodisc by two elements lying in different cosets of the cusp stabilizer are disjoint.
* {forward}`TauCeti.Subgroup.CuspDatum.exists_image_quotientMk_horodisc_eq`: horodiscs at two
  $`\Gamma`-equivalent cusps have the same images in the orbit space up to a fixed rescaling of the
  height.
* {forward}`TauCeti.Subgroup.CuspDatum.disjoint_image_quotientMk_horodisc_iff`: high horodiscs at
  two cusps have disjoint images in the orbit space exactly when the cusps are not
  $`\Gamma`-equivalent.
* {forward}`TauCeti.Subgroup.CuspDatum.exists_isOpen_mem_disjoint_image_quotientMk_horodisc`: near
  any point of $`\mathbb{H}`, orbits stay uniformly low, so a neighbourhood of a point of the orbit
  space misses the image of a high horodisc.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §4.2.
* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §2.4.
-/

public section

open Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint UpperHalfPlane
open scoped Complex.UnitDisc MatrixGroups Pointwise

namespace TauCeti.Subgroup.CuspDatum

variable {Γ : Subgroup PSL(2, ℝ)} (D : Γ.CuspDatum)

/-- The horodisc of height {lean}`A` at the cusp represented by {lean}`D`, in its normalized scaling
coordinate. -/
def horodisc (A : ℝ) : Set ℍ := {z | A < (D.scaling • z).im}

/-- Membership in a horodisc is the corresponding lower bound on the scaled imaginary part. -/
@[simp]
theorem mem_horodisc {A : ℝ} {z : ℍ} : z ∈ horodisc D A ↔ A < (D.scaling • z).im := Iff.rfl

/-- A horodisc is the inverse image of the corresponding punctured disc under the normalized
q-coordinate. -/
theorem norm_qCoordinate_lt_iff_mem_horodisc (A : ℝ) (z : ℍ) :
    ‖((qCoordinate D z : 𝔻) : ℂ)‖ < Real.exp (-2 * Real.pi * A / D.width) ↔
      z ∈ horodisc D A := by
  rw [norm_qCoordinate_lt_iff, mem_horodisc]

/-- A horodisc is the inverse image of the corresponding punctured disc under the width
parameter. -/
theorem norm_sqrtCoordinate_lt_iff_mem_horodisc (A : ℝ) (τ : ℍ) :
    ‖sqrtCoordinate D τ‖ < Real.exp (-2 * Real.pi * A / (2 * D.width)) ↔ τ ∈ horodisc D A := by
  rw [sqrtCoordinate_def, Function.Periodic.norm_qParam_lt_iff (by positivity [D.width_pos]),
    mem_horodisc, coe_im]

/-- In the scaling coordinate the cusp stabilizer acts by translations, so it preserves the
height above the real axis. -/
@[simp]
theorem im_scaling_smul_smul_of_mem_stabilizer {g : Γ} (hg : g ∈ stabilizer Γ D.cusp) (z : ℍ) :
    (D.scaling • (g • z)).im = (D.scaling • z).im := by
  obtain ⟨n, rfl⟩ := D.mem_stabilizer_iff.mp hg
  rw [scaling_smul_generator_zpow, vadd_im]

/-- *The cusp stabilizer preserves every horodisc at its cusp.* -/
@[simp]
theorem smul_horodisc_of_mem_stabilizer {g : Γ} (hg : g ∈ stabilizer Γ D.cusp) (A : ℝ) :
    g • horodisc D A = horodisc D A := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horodisc, mem_horodisc,
    im_scaling_smul_smul_of_mem_stabilizer D (inv_mem hg)]

/-- A power of the selected generator moves {lean}`z` a hyperbolic distance $`d` with
$`\operatorname{sinh}(d / 2) = |n| \cdot \operatorname{width}(D) / (2 \cdot \operatorname{Im}(\operatorname{scaling}(D) \cdot z))`.
-/
theorem sinh_half_dist_generator_zpow_smul (n : ℤ) (z : ℍ) :
    Real.sinh (dist (D.generator ^ n • z) z / 2) =
      |(n : ℝ)| * D.width / (2 * (D.scaling • z).im) := by
  rw [← dist_smul D.scaling, scaling_smul_generator_zpow, sinh_half_dist_vadd, abs_mul,
    abs_of_pos D.width_pos]

/-- *The thin part of a cusp stabilizer is a horodisc.* For $`\varepsilon > 0`, a point lies in the
horodisc of height $`\operatorname{width}(D) / (2 \cdot \operatorname{sinh}(\varepsilon / 2))`
exactly when some nonidentity element of the cusp stabilizer moves it a hyperbolic distance less
than {lean}`ε`. -/
theorem mem_horodisc_iff_exists_dist_smul_lt {ε : ℝ} (hε : 0 < ε) (z : ℍ) :
    z ∈ horodisc D (D.width / (2 * Real.sinh (ε / 2))) ↔
      ∃ g ∈ stabilizer Γ D.cusp, g ≠ 1 ∧ dist (g • z) z < ε := by
  have hlt (n : ℤ) : dist (D.generator ^ n • z) z < ε ↔
      |(n : ℝ)| * D.width / (2 * (D.scaling • z).im) < Real.sinh (ε / 2) := by
    rw [← sinh_half_dist_generator_zpow_smul, Real.sinh_lt_sinh,
      div_lt_div_iff_of_pos_right two_pos]
  rw [mem_horodisc, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    refine ⟨D.generator, D.generator_mem_stabilizer, fun h1 ↦ ?_, ?_⟩
    · simpa [h1] using D.orderOf_generator_eq_zero
    · simpa using (hlt 1).mpr (by
        rw [Int.cast_one, abs_one, one_mul, div_lt_iff₀ (by positivity)]
        linarith)
  · rintro ⟨g, hg, hg1, hgz⟩
    obtain ⟨n, rfl⟩ := D.mem_stabilizer_iff.mp hg
    have hn : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : n ≠ 0 := by rintro rfl; exact hg1 (zpow_zero _)
      exact_mod_cast Int.one_le_abs this
    have h := (hlt n).mp hgz
    rw [div_lt_iff₀ (by positivity)] at h
    nlinarith [D.width_pos]

/-- A horodisc is open. -/
theorem isOpen_horodisc (A : ℝ) : IsOpen (horodisc D A) :=
  isOpen_lt continuous_const (continuous_im.comp (continuous_const_smul _))

/-- Horodiscs shrink as their height grows. -/
theorem horodisc_antitone : Antitone (horodisc D) := fun _ _ h _ hz ↦ h.trans_lt hz

/-- Every horodisc is nonempty. -/
theorem nonempty_horodisc (A : ℝ) : (horodisc D A).Nonempty := by
  refine ⟨D.scaling⁻¹ • (⟨max A 0 + 1, by positivity⟩ : {x : ℝ // 0 < x}) • UpperHalfPlane.I, ?_⟩
  rw [mem_horodisc, smul_inv_smul]
  simp only [pos_real_im, UpperHalfPlane.I_im, mul_one]
  linarith [le_max_left A 0]

/-- *Heights above equivalent cusps are proportional.* If $`k \in \Gamma` carries the cusp of
{lean}`D` to the cusp of {lean}`D'`, then $`\sigma' k \sigma^{-1}` fixes $`\infty`, so it is a
positive real affine map, and the height of $`k \cdot z` above the cusp of {lean}`D'` is a fixed
positive multiple of the height of $`z` above the cusp of {lean}`D`. -/
theorem exists_im_scaling_smul_smul_eq_mul (D' : Γ.CuspDatum) {k : Γ}
    (hk : k • D.cusp = D'.cusp) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : ℍ, (D'.scaling • k • z).im = a * (D.scaling • z).im := by
  obtain ⟨a, b, ha, h⟩ := TauCeti.cuspDatum_exists_scaling_smul_eq_affine hk
  exact ⟨a, ha, fun z ↦ by simpa using congrArg Complex.im (h z)⟩

/-- An element of {lean}`Γ` carrying the cusp of {lean}`D` to the cusp of {lean}`D'` carries the
horodiscs at {lean}`D` onto the horodiscs at {lean}`D'`, rescaling the height by a fixed positive
factor. -/
theorem exists_smul_horodisc_eq (D' : Γ.CuspDatum) {k : Γ} (hk : k • D.cusp = D'.cusp) :
    ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, k • horodisc D A = horodisc D' (a * A) := by
  obtain ⟨a, ha, h⟩ := exists_im_scaling_smul_smul_eq_mul D D' hk
  refine ⟨a, ha, fun A ↦ ?_⟩
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horodisc, mem_horodisc, ← smul_inv_smul k z, h,
    inv_smul_smul, mul_lt_mul_iff_right₀ ha]

/-- *Horodiscs at equivalent cusps have the same images.* If the cusps of {lean}`D` and {lean}`D'`
are {lean}`Γ`-equivalent, then after rescaling heights by a fixed positive factor the horodiscs at
the two cusps have the same image in the orbit space $`\Gamma \backslash \mathbb{H}`. -/
theorem exists_image_quotientMk_horodisc_eq (D' : Γ.CuspDatum)
    (hc : D'.cusp ∈ orbit Γ D.cusp) :
    ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, Quotient.mk (orbitRel Γ ℍ) '' horodisc D' (a * A) =
      Quotient.mk (orbitRel Γ ℍ) '' horodisc D A := by
  obtain ⟨k, hk⟩ := mem_orbit_iff.mp hc
  obtain ⟨a, ha, h⟩ := exists_smul_horodisc_eq D D' hk
  refine ⟨a, ha, fun A ↦ ?_⟩
  rw [← h]
  ext q
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, Quotient.sound (mem_orbit_iff.mpr ⟨k⁻¹, inv_smul_smul k z⟩)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨k • z, ⟨z, hz, rfl⟩, Quotient.sound (mem_orbit_iff.mpr ⟨k, rfl⟩)⟩

/-- *Shimizu's inequality at two cusps.* Let {lean}`D` and {lean}`D'` be normalized cusp data of a
discrete $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`. If $`g \in \Gamma` does not carry the cusp
of {lean}`D'` to the cusp of {lean}`D`, then the height of $`g \cdot z` above the cusp of {lean}`D`
and the height of {lean}`z` above the cusp of {lean}`D'`, each measured in the scaling coordinate of
its datum, have product at most {lean}`D.width * D'.width`.

This is Shimizu's lemma ({name}`Subgroup.im_smul_mul_im_le_abs_mul_of_upperRightHom_mem`) for the
conjugate group $`\sigma \Gamma \sigma^{-1}`, which contains the translation by {lean}`D.width`,
applied to $`\sigma g \sigma'^{-1}`, which conjugates the translation by {lean}`D'.width` into it.
-/
theorem im_scaling_smul_smul_mul_im_scaling_smul_le [DiscreteTopology Γ] (D' : Γ.CuspDatum)
    {g : Γ} (hg : g • D'.cusp ≠ D.cusp) (z : ℍ) :
    (D.scaling • g • z).im * (D'.scaling • z).im ≤ D.width * D'.width := by
  -- the conjugate group `σ Γ σ⁻¹` is discrete and contains the translation by the width of `D`
  set Δ : Subgroup PSL(2, ℝ) := ConjAct.toConjAct D.scaling • Γ
  have hmem : ∀ x ∈ Γ, D.scaling * x * D.scaling⁻¹ ∈ Δ := fun x hx => by
    rw [← ConjAct.ofConjAct_toConjAct D.scaling, ← ConjAct.smul_def]
    exact _root_.Subgroup.smul_mem_pointwise_smul _ _ _ hx
  have hT : upperRightHom D.width ∈ Δ := by
    rw [← D.scaling_mul_generator_mul_inv]
    exact hmem _ D.generator.property
  -- `σ g σ'⁻¹` conjugates the translation by the width of `D'` into `σ Γ σ⁻¹`
  have hh : D.scaling * g * D'.scaling⁻¹ * upperRightHom D'.width *
      (D.scaling * g * D'.scaling⁻¹)⁻¹ ∈ Δ := by
    have heq : D.scaling * g * D'.scaling⁻¹ * upperRightHom D'.width *
        (D.scaling * g * D'.scaling⁻¹)⁻¹ =
          D.scaling * ((g : PSL(2, ℝ)) * D'.generator * (g : PSL(2, ℝ))⁻¹) * D.scaling⁻¹ := by
      rw [← D'.scaling_mul_generator_mul_inv]
      group
    rw [heq]
    exact hmem _ (Γ.mul_mem (Γ.mul_mem g.property D'.generator.property) (Γ.inv_mem g.property))
  -- it does not fix `∞`, because `g` does not carry the cusp of `D'` to the cusp of `D`
  have hinf : (D.scaling * g * D'.scaling⁻¹) • (∞ : OnePoint ℝ) ≠ ∞ := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr D'.scaling_smul_cusp.symm,
      ← D.scaling_smul_cusp]
    exact fun h => hg (MulAction.injective D.scaling h)
  have hkey := _root_.Subgroup.im_smul_mul_im_le_abs_mul_of_upperRightHom_mem
    D.width_pos.ne' D'.width_pos.ne' hT hh hinf (D'.scaling • z)
  rwa [mul_smul, mul_smul, inv_smul_smul, ← _root_.Subgroup.smul_def,
    abs_of_pos (mul_pos D.width_pos D'.width_pos)] at hkey

/-- *Horodiscs at two cusps.* Let {lean}`D` and {lean}`D'` be normalized cusp data of a discrete
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, and let the heights satisfy $`0 \le A` and
{lean}`D.width * D'.width ≤ A * A'`, for instance {lean}`D.width ≤ A` and {lean}`D'.width ≤ A'`. If
$`g \in \Gamma` does not carry the cusp of {lean}`D'` to the cusp of {lean}`D`, it carries the
horodisc of height {lean}`A'` at {lean}`D'` off the horodisc of height {lean}`A` at {lean}`D`. -/
theorem disjoint_smul_horodisc_horodisc [DiscreteTopology Γ] (D' : Γ.CuspDatum) {A A' : ℝ}
    (hA : 0 ≤ A) (hAA' : D.width * D'.width ≤ A * A') {g : Γ} (hg : g • D'.cusp ≠ D.cusp) :
    Disjoint (g • horodisc D' A') (horodisc D A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hgz
  rw [mem_horodisc] at hz hgz
  have hA' : 0 < A' := pos_of_mul_pos_right
    ((mul_pos D.width_pos D'.width_pos).trans_le hAA') hA
  have hprod : A * A' < (D.scaling • g • z).im * (D'.scaling • z).im :=
    mul_lt_mul'' hgz hz hA hA'.le
  linarith [im_scaling_smul_smul_mul_im_scaling_smul_le D D' hg z]

/-- *Precise invariance of high horodiscs.* Let {lean}`D` be a normalized cusp datum of a discrete
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` and let the height {lean}`A` be at least the width
of {lean}`D`. If an element of {lean}`Γ` carries a point of the horodisc of height {lean}`A` back
into that horodisc, then it fixes the cusp. -/
theorem mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc [DiscreteTopology Γ] {A : ℝ}
    (hA : D.width ≤ A) {g : Γ} {z : ℍ} (hz : z ∈ horodisc D A)
    (hgz : g • z ∈ horodisc D A) :
    g ∈ stabilizer Γ D.cusp := by
  by_contra hstab
  refine Set.disjoint_left.mp (disjoint_smul_horodisc_horodisc D D (D.width_pos.le.trans hA)
    (mul_le_mul hA hA D.width_pos.le (D.width_pos.le.trans hA)) (g := g) ?_)
    (Set.smul_mem_smul_set hz) hgz
  exact fun h => hstab (mem_stabilizer_iff.mpr h)

/-- *High horodiscs are precisely invariant under the lifts of {lean}`Γ`.* For a discrete {lean}`Γ`
and $`\Gamma' \le \operatorname{SL}(2, \mathbb{R})` mapping into {lean}`Γ`, an element of {lean}`Γ'`
moving a point of the horodisc of height at least the width into it fixes the cusp. This is
{name}`TauCeti.Subgroup.CuspDatum.mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc` for the
lifts. -/
theorem smul_cusp_eq_of_mem_horodisc_of_smul_mem_horodisc [DiscreteTopology Γ]
    {Γ' : _root_.Subgroup SL(2, ℝ)}
    (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) ≤ Γ) {A : ℝ}
    (hA : D.width ≤ A) {g : SL(2, ℝ)} (hg : g ∈ Γ') {σ : ℍ} (hσ : σ ∈ horodisc D A)
    (hgσ : g • σ ∈ horodisc D A) :
    (g : PSL(2, ℝ)) • D.cusp = D.cusp :=
  mem_stabilizer_iff.mp (mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc D hA hσ
    (g := ⟨g, hΓ (_root_.Subgroup.mem_map_of_mem _ hg)⟩)
    (by rwa [Subgroup.mk_smul, UpperHalfPlane.pslMk_smul]))

/-- *High horodiscs lie in the free locus.* For a discrete {lean}`Γ`, a point of a horodisc of
height at least the width has trivial stabilizer: an element fixing it lies in the cusp stabilizer,
whose nontrivial elements are translations in the scaling coordinate and fix no point. -/
theorem stabilizer_eq_bot_of_mem_horodisc [DiscreteTopology Γ] {A : ℝ} (hA : D.width ≤ A) {z : ℍ}
    (hz : z ∈ horodisc D A) : stabilizer Γ z = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_stabilizer_iff] at hg
  obtain ⟨n, rfl⟩ := D.mem_stabilizer_iff.mp
    (mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc D hA hz (by rwa [hg]))
  have h := scaling_smul_generator_zpow D n z
  rw [hg] at h
  have h' := congrArg UpperHalfPlane.re h
  simp [D.width_pos.ne'] at h'
  simp [h']

/-- *Precise invariance of high horodiscs, disjointness form.* Two elements of {lean}`Γ` carrying a
horodisc of height at least the width to sets that meet differ by an element of the cusp
stabilizer. -/
theorem disjoint_smul_horodisc [DiscreteTopology Γ] {A : ℝ} (hA : D.width ≤ A) {g h : Γ}
    (hgh : g⁻¹ * h ∉ stabilizer Γ D.cusp) :
    Disjoint (g • horodisc D A) (h • horodisc D A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
  replace hyz : h • y = g • z := hyz
  refine hgh (mem_stabilizer_of_mem_horodisc_of_smul_mem_horodisc D hA hy ?_)
  rwa [mul_smul, hyz, inv_smul_smul]

/-- An element of {lean}`Γ` outside the cusp stabilizer moves every horodisc of height at least the
width off itself. -/
theorem disjoint_smul_horodisc_self [DiscreteTopology Γ] {A : ℝ} (hA : D.width ≤ A) {g : Γ}
    (hg : g ∉ stabilizer Γ D.cusp) :
    Disjoint (g • horodisc D A) (horodisc D A) := by
  simpa using disjoint_smul_horodisc D hA (g := g) (h := 1) (by simpa using hg)

/-- Horodiscs at two {lean}`Γ`-equivalent cusps have intersecting images in the orbit space,
whatever their heights: a point high enough above the first cusp is carried by {lean}`Γ` to a point
high above the second. -/
theorem not_disjoint_image_quotientMk_horodisc_of_mem_orbit (D' : Γ.CuspDatum)
    (hc : D'.cusp ∈ orbit Γ D.cusp) (A A' : ℝ) :
    ¬Disjoint (Quotient.mk (orbitRel Γ ℍ) '' horodisc D A)
      (Quotient.mk (orbitRel Γ ℍ) '' horodisc D' A') := by
  obtain ⟨a, ha, h⟩ := exists_image_quotientMk_horodisc_eq D D' hc
  -- both images contain the image of a horodisc at `D` high enough for both heights
  refine Set.Nonempty.not_disjoint (((nonempty_horodisc D (max A (A' / a))).image _).mono
    (Set.subset_inter (Set.image_mono (horodisc_antitone D (le_max_left _ _))) ?_))
  rw [← h]
  exact Set.image_mono (horodisc_antitone D' ((div_le_iff₀' ha).mp (le_max_right A (A' / a))))

/-- *Horodiscs at inequivalent cusps have disjoint images.* Let {lean}`D` and {lean}`D'` be
normalized cusp data of a discrete $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, and let the
heights satisfy $`0 \le A` and {lean}`D.width * D'.width ≤ A * A'`, for instance {lean}`D.width ≤ A`
and {lean}`D'.width ≤ A'`. The images of the horodiscs of heights {lean}`A` at {lean}`D` and
{lean}`A'` at {lean}`D'` in the orbit space $`\Gamma \backslash \mathbb{H}` are disjoint exactly
when the two cusps are not {lean}`Γ`-equivalent. -/
theorem disjoint_image_quotientMk_horodisc_iff [DiscreteTopology Γ] (D' : Γ.CuspDatum)
    {A A' : ℝ} (hA : 0 ≤ A) (hAA' : D.width * D'.width ≤ A * A') :
    Disjoint (Quotient.mk (orbitRel Γ ℍ) '' horodisc D A)
        (Quotient.mk (orbitRel Γ ℍ) '' horodisc D' A') ↔
      D'.cusp ∉ orbit Γ D.cusp := by
  refine ⟨fun h hc => not_disjoint_image_quotientMk_horodisc_of_mem_orbit D D' hc A A' h,
    fun hc => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hyz)
  refine Set.disjoint_left.mp (disjoint_smul_horodisc_horodisc D D' hA hAA' (g := g⁻¹) ?_)
    (Set.smul_mem_smul_set hy) (by rwa [inv_smul_smul])
  intro h
  exact hc (mem_orbit_iff.mpr ⟨g, by rw [← h, smul_inv_smul]⟩)

/-- *Orbits stay uniformly low near a point.* Let {lean}`D` be a normalized cusp datum of a discrete
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`. Every point of $`\mathbb{H}` has an open
neighbourhood $`S` and a height $`A` such that no element of {lean}`Γ` carries a point of $`S` above
height $`A` over the cusp of {lean}`D`: the cusp stabilizer preserves heights, and Shimizu's
inequality bounds the height of $`g \cdot w` for $`g` outside it. -/
theorem exists_isOpen_mem_forall_im_scaling_smul_smul_le [DiscreteTopology Γ] (z : ℍ) :
    ∃ S : Set ℍ, IsOpen S ∧ z ∈ S ∧ ∃ A : ℝ, ∀ g : Γ, ∀ w ∈ S, (D.scaling • g • w).im ≤ A := by
  set h := (D.scaling • z).im
  have h0 : 0 < h := (D.scaling • z).im_pos
  have hcont : Continuous fun w : ℍ ↦ (D.scaling • w).im :=
    continuous_im.comp (continuous_const_smul _)
  refine ⟨{w | h / 2 < (D.scaling • w).im} ∩ {w | (D.scaling • w).im < 2 * h},
    (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const),
    ⟨(by linarith : h / 2 < h), (by linarith : h < 2 * h)⟩,
    max (2 * h) (2 * D.width * D.width / h), fun g w ⟨hw1, hw2⟩ ↦ ?_⟩
  by_cases hg : g ∈ stabilizer Γ D.cusp
  · rw [im_scaling_smul_smul_of_mem_stabilizer D hg]
    exact hw2.le.trans (le_max_left _ _)
  · have hkey := im_scaling_smul_smul_mul_im_scaling_smul_le D D
      (fun h ↦ hg (MulAction.mem_stabilizer_iff.mpr h)) w
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ h0]
    have him : 0 ≤ (D.scaling • g • w).im := (D.scaling • g • w).im_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hw1.le him]

/-- *A point of the orbit space is separated from every cusp.* Let {lean}`D` be a normalized cusp
datum of a discrete $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`. Every point of $`\mathbb{H}`
has an open neighbourhood whose image in the orbit space $`\Gamma \backslash \mathbb{H}` is disjoint
from the image of a sufficiently high horodisc at {lean}`D`. -/
theorem exists_isOpen_mem_disjoint_image_quotientMk_horodisc [DiscreteTopology Γ] (z : ℍ) :
    ∃ S : Set ℍ, IsOpen S ∧ z ∈ S ∧ ∃ A : ℝ,
      Disjoint (Quotient.mk (orbitRel Γ ℍ) '' S) (Quotient.mk (orbitRel Γ ℍ) '' horodisc D A) := by
  obtain ⟨S, hS, hz, A, hA⟩ := exists_isOpen_mem_forall_im_scaling_smul_smul_le D z
  refine ⟨S, hS, hz, A, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hvw)
  exact absurd hv (not_lt.mpr (hA g w hw))

end TauCeti.Subgroup.CuspDatum
