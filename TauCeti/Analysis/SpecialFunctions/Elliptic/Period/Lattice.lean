/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Topology
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The period lattice of a complex elliptic curve

A period lattice $`\Lambda` is recovered from its Weierstrass curve
$`E_{\Lambda} : y^2 = x^3 - (g_2 / 4) x - g_3 / 4`: two lattices with the same invariants $`g_2` and
$`g_3` are equal ({name}`PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq`). Homothetic lattices
$`\Lambda' = c \Lambda` have $`g_2(\Lambda') = c^{-4} g_2(\Lambda)` and
$`g_3(\Lambda') = c^{-6} g_3(\Lambda)`, so the content is that a scalar $`c` with $`c^4 g_2 = g_2`
and $`c^6 g_3 = g_3` preserves $`\Lambda`. When $`g_2 g_3 \ne 0` this forces $`c = \pm1`. When
$`g_3 = 0` the curve has $`j = 1728`, so $`\Lambda` is homothetic to $`\mathbb{Z} i + \mathbb{Z}`,
which is preserved by multiplication by $`i` and hence by every fourth root of unity; when
$`g_2 = 0` the curve has $`j = 0` and $`\Lambda` is homothetic to $`\mathbb{Z} \rho + \mathbb{Z}`,
preserved by every sixth root of unity.

Consequently a change of variables between two lattice curves $`E_{\Lambda}` and $`E_{\Lambda'}` is
a rescaling, and $`\Lambda' = u \Lambda` for its scaling factor $`u`
({name}`PeriodPair.lattice_eq_smul_of_variableChange_smul_eq`). Every elliptic curve $`E` over
$`\mathbb{C}` is the image of some $`E_{\Lambda}` under a change of variables with $`u = 1`, and by
the above this $`\Lambda` is unique: it is the *period lattice* $`\operatorname{periodLattice}(E)`
of $`E`. The normalization $`u = 1` is the one under which the invariant differential
$`dx / (2y + a_1x + a_3)` of $`E` pulls back to $`dz` along the lattice point map
$`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z) / 2)` composed with the point isomorphism from
$`E_{\Lambda}` to $`E` induced by the chosen change of variables with $`u = 1`, so
{forward}`WeierstrassCurve.periodLattice` of $`E` is the lattice of periods of that differential;
differentials themselves are not used here. A change of variables with $`u = 1` preserves $`c_4` and
$`c_6`, and $`E_{\Lambda}` has $`c_4 = 12 g_2(\Lambda)` and $`c_6 = 216 g_3(\Lambda)`, so the period
lattice is the unique lattice with $`g_2 = c_4(E) / 12` and $`g_3 = c_6(E) / 216`; its discriminant
$`g_2^3 - 27 g_3^2` is $`\Delta(E)`. The period lattice scales by $`u` under a change of variables
with scaling factor $`u` ({forward}`WeierstrassCurve.variableChange_periodLattice`), and its
covolume by $`\|u\|^2`; its complex scalar multiplier order {name}`Submodule.leftOrder` of the
period lattice {forward}`WeierstrassCurve.periodLattice` of $`E` is invariant under coordinate
changes and $`j`-equivalence, and $`E(\mathbb{C})` is isomorphic as a topological group to
$`\mathbb{C}` modulo the period lattice {forward}`WeierstrassCurve.periodLattice` of $`E`.

## Main definitions

* {forward}`WeierstrassCurve.periodLattice`: the period lattice of an elliptic curve over
  $`\mathbb{C}`.

## Main results

* {name}`PeriodPair.lattice_smul_eq_self_of_g₃_eq_zero`,
  {name}`PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero`: a lattice with $`g_3 = 0` is preserved by
  the fourth roots of unity, one with $`g_2 = 0` by the sixth roots of unity.
* {name}`PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq`,
  {name}`PeriodPair.weierstrassCurve_eq_iff_lattice_eq`: *period-lattice recovery*, a lattice is
  determined by $`g_2` and $`g_3`, equivalently by its Weierstrass curve.
* {name}`PeriodPair.lattice_eq_smul_of_variableChange_smul_eq`: a change of variables $`C` taking
  $`E_{\Lambda}` to $`E_{\Lambda'}` has $`\Lambda' = u \Lambda` with $`u` the scaling factor of
  $`C`.
* {forward}`WeierstrassCurve.periodLattice_eq_iff`: $`\operatorname{periodLattice}(E) = \Lambda`
  exactly when $`E` is the image of $`E_{\Lambda}` under a change of variables with $`u = 1`.
* {forward}`WeierstrassCurve.periodLattice_eq_iff_g₂_eq_and_g₃_eq`:
  {forward}`WeierstrassCurve.periodLattice` of $`E` is the lattice with $`g_2 = c_4(E) / 12` and
  $`g_3 = c_6(E) / 216`.
* {forward}`WeierstrassCurve.Δ_eq_of_periodLattice_eq`,
  {forward}`WeierstrassCurve.j_eq_of_periodLattice_eq`: the discriminant $`g_2^3 - 27 g_3^2` and the
  $`j`-invariant $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` of the period lattice are those of $`E`.
* {forward}`WeierstrassCurve.variableChange_periodLattice`: rescaling naturality of the period
  lattice.
* {forward}`WeierstrassCurve.periodLattice_map_variableChange`: the same for a curve over a ring
  $`R` and an embedding a ring homomorphism $`\varphi` from $`R` to $`\mathbb{C}`, where the lattice
  scales by $`\varphi u`.
* {forward}`WeierstrassCurve.covolume_variableChange_periodLattice`: a change of variables with
  scaling factor $`u` multiplies the covolume of the period lattice by $`\|u\|^2`.
* {forward}`WeierstrassCurve.covolume_periodLattice_map_variableChange`: the same for a curve over a
  ring $`R` and an embedding a ring homomorphism $`\varphi` from $`R` to $`\mathbb{C}`, where the
  covolume scales by $`\|\varphi(u)\|^2`.
* {forward}`WeierstrassCurve.leftOrder_variableChange_periodLattice`,
  {forward}`WeierstrassCurve.leftOrder_periodLattice_eq_of_j_eq`: coordinate-change and
  $`j`-invariance of the complex scalar multiplier order {name}`Submodule.leftOrder` of a period
  lattice.
* {forward}`WeierstrassCurve.nonempty_continuousAddEquiv_periodLattice`: $`E(\mathbb{C})` is
  isomorphic as a topological additive group to $`\mathbb{C} / \operatorname{periodLattice}(E)`.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §III.1, §VI.3–6.
* J.-P. Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.3.
-/

public noncomputable section

open Complex WeierstrassCurve
open scoped Pointwise

/-! ### The period lattice of a complex elliptic curve -/

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℂ) [E.IsElliptic]

/-- The *period lattice* of an elliptic curve {lean}`E` over $`\mathbb{C}`: the unique lattice
$`\Lambda` whose Weierstrass curve $`y^2 = x^3 - (g_2(\Lambda) / 4) x - g_3(\Lambda) / 4` is taken
to {lean}`E` by a change of variables with scaling factor $`u = 1`
({forward}`WeierstrassCurve.periodLattice_eq_iff`). The normalization $`u = 1` makes it the lattice
of periods of the invariant differential $`dx / (2y + a_1x + a_3)` of {lean}`E`, which the lattice
point map $`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z) / 2)`, composed with the point isomorphism
from $`E_{\Lambda}` to {lean}`E` induced by the chosen change of variables with $`u = 1`, pulls back
to $`dz`. -/
def periodLattice : Submodule ℤ ℂ :=
  E.exists_periodPair_variableChange_smul_eq.choose.lattice

variable {E}

/-- $`\operatorname{periodLattice}(E) = \Lambda` exactly when {lean}`E` is the image of the
Weierstrass curve of $`\Lambda` under a change of variables with scaling factor $`u = 1`. -/
theorem periodLattice_eq_iff {L : PeriodPair} :
    E.periodLattice = L.lattice ↔
      ∃ C : VariableChange ℂ, C.u = 1 ∧ C • L.weierstrassCurve = E := by
  obtain ⟨C₀, hu₀, h₀⟩ := E.exists_periodPair_variableChange_smul_eq.choose_spec
  refine ⟨fun h ↦ ⟨C₀, hu₀, ?_⟩, fun ⟨C, hu, hC⟩ ↦ ?_⟩
  · rwa [← PeriodPair.weierstrassCurve_eq_of_lattice_eq h]
  · have := PeriodPair.lattice_eq_smul_of_variableChange_smul_eq (C := C⁻¹ * C₀)
      (L' := L) (by rw [mul_smul, h₀, ← hC, inv_smul_smul])
    rw [periodLattice, this]
    simp [VariableChange.mul_def, VariableChange.inv_def, hu, hu₀]

/-- Every complex elliptic curve has a period lattice spanned by a period pair. -/
theorem exists_periodPair_lattice_eq_periodLattice :
    ∃ L : PeriodPair, L.lattice = E.periodLattice :=
  ⟨E.exists_periodPair_variableChange_smul_eq.choose, by rw [periodLattice]⟩

/-- The period lattice of a complex elliptic curve is discrete. -/
instance : DiscreteTopology E.periodLattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  rw [← hL]
  infer_instance

/-- The period lattice of a complex elliptic curve spans $`\mathbb{C}` over $`\mathbb{R}`. -/
instance : IsZLattice ℝ E.periodLattice where
  span_top := by
    obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
    rw [← hL]
    exact IsZLattice.span_top

/-- The period lattice of the Weierstrass curve of $`\Lambda` is $`\Lambda`. -/
@[simp]
theorem _root_.PeriodPair.periodLattice_weierstrassCurve (L : PeriodPair) :
    L.weierstrassCurve.periodLattice = L.lattice :=
  periodLattice_eq_iff.mpr ⟨1, rfl, one_smul _ _⟩

/-- *Rescaling naturality of the period lattice*: a change of variables with scaling factor $`u`
multiplies the period lattice by $`u`. -/
theorem variableChange_periodLattice (C : VariableChange ℂ) :
    (C • E).periodLattice = E.periodLattice.map (LinearMap.mulLeft ℤ (C.u : ℂ)) := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C₀, hu₀, h₀⟩ := periodLattice_eq_iff.mp hL.symm
  rw [← hL, ← PeriodPair.lattice_smul, periodLattice_eq_iff]
  refine ⟨C * C₀ * ⟨C.u, 0, 0, 0⟩⁻¹, ?_, ?_⟩
  · simp [VariableChange.mul_def, VariableChange.inv_def, hu₀]
  · rw [PeriodPair.weierstrassCurve_smul, mul_smul, inv_smul_smul, mul_smul, h₀]

/-- *Rescaling naturality of the period lattice under an embedding*: if {lean}`W` is an elliptic
curve over a ring {lean}`R` and {lean}`φ : R →+* ℂ`, a change of variables {lean}`C` over {lean}`R`
with scaling factor $`u` multiplies the period lattice of the complex curve {lean}`W.map φ` by
$`\varphi u`. -/
theorem periodLattice_map_variableChange {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] (φ : R →+* ℂ) (C : VariableChange R) :
    ((C • W).map φ).periodLattice =
      (W.map φ).periodLattice.map (LinearMap.mulLeft ℤ (φ C.u)) := by
  simpa only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass]
    using variableChange_periodLattice (E := W.map φ) (C.map φ)

/-- *The period lattice is pinned by $`g_2` and $`g_3`*: {lean}`E.periodLattice` is the lattice
$`\Lambda` with $`g_2(\Lambda) = c_4(E) / 12` and $`g_3(\Lambda) = c_6(E) / 216`. -/
theorem periodLattice_eq_iff_g₂_eq_and_g₃_eq {L : PeriodPair} :
    E.periodLattice = L.lattice ↔ L.g₂ = E.c₄ / 12 ∧ L.g₃ = E.c₆ / 216 := by
  obtain ⟨L₀, hL₀⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C, hu, hC⟩ := periodLattice_eq_iff.mp hL₀.symm
  -- A change of variables with `u = 1` preserves `c₄` and `c₆`.
  have h₄ : E.c₄ / 12 = L₀.g₂ := by
    rw [← hC, variableChange_c₄, hu, PeriodPair.weierstrassCurve_c₄]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    ring
  have h₆ : E.c₆ / 216 = L₀.g₃ := by
    rw [← hC, variableChange_c₆, hu, PeriodPair.weierstrassCurve_c₆]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    ring
  rw [← hL₀, PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq, h₄, h₆, eq_comm (a := L₀.g₂),
    eq_comm (a := L₀.g₃)]

/-- The discriminant of a complex elliptic curve is $`g_2^3 - 27 g_3^2` for its period lattice. -/
theorem Δ_eq_of_periodLattice_eq {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    E.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  obtain ⟨C, hu, rfl⟩ := periodLattice_eq_iff.mp h
  rw [variableChange_Δ, hu, PeriodPair.weierstrassCurve_Δ]
  simp

/-- The {name}`j`-invariant of a complex elliptic curve is $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` for
its period lattice. -/
theorem j_eq_of_periodLattice_eq {L : PeriodPair} (h : E.periodLattice = L.lattice) :
    E.j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  obtain ⟨C, -, rfl⟩ := periodLattice_eq_iff.mp h
  rw [variableChange_j, PeriodPair.weierstrassCurve_j]

/-- *Scaling law of the covolume*: a change of variables with scaling factor $`u` multiplies the
covolume of the period lattice by $`\|u\|^2`. -/
theorem covolume_variableChange_periodLattice (C : VariableChange ℂ) :
    ZLattice.covolume (C • E).periodLattice =
      ‖(C.u : ℂ)‖ ^ 2 * ZLattice.covolume E.periodLattice := by
  have : NeZero (C.u : ℂ) := ⟨C.u.ne_zero⟩
  convert ZLattice.covolume_complex_smul (L := E.periodLattice) (C.u : ℂ) using 2
  -- The image of the period lattice under `z ↦ u * z` is its pointwise rescaling `u • _`.
  ext z
  simp [variableChange_periodLattice, Submodule.mem_smul_pointwise_iff_exists]

/-- *Scaling law of the covolume under an embedding*: if {lean}`W` is an elliptic curve over a ring
{lean}`R` and {lean}`φ : R →+* ℂ`, a change of variables {lean}`C` over {lean}`R` with scaling
factor $`u` multiplies the covolume of the period lattice of the complex curve {lean}`W.map φ` by
$`\|\varphi(u)\|^2`. -/
theorem covolume_periodLattice_map_variableChange {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] (φ : R →+* ℂ) (C : VariableChange R) :
    ZLattice.covolume ((C • W).map φ).periodLattice =
      ‖φ C.u‖ ^ 2 * ZLattice.covolume (W.map φ).periodLattice := by
  simpa only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass]
    using covolume_variableChange_periodLattice (E := W.map φ) (C.map φ)

/-- *Uniformization of a complex elliptic curve by its period lattice*: the points of an elliptic
curve {lean}`E` over $`\mathbb{C}` are isomorphic as a topological group to $`\mathbb{C}` modulo the
period lattice {forward}`WeierstrassCurve.periodLattice` of $`E`.
-/
theorem nonempty_continuousAddEquiv_periodLattice :
    Nonempty (ℂ ⧸ E.periodLattice.toAddSubgroup ≃ₜ+ E.toProjective.Point) := by
  obtain ⟨L, C, hu, rfl⟩ := E.exists_periodPair_variableChange_smul_eq
  rw [periodLattice_eq_iff.mpr ⟨C, hu, rfl⟩]
  exact ⟨L.weierstrassPointContinuousAddEquiv.trans
    (Projective.Point.continuousAddEquivVariableChange _ C).symm⟩

/-- Isomorphic complex elliptic curves have the same period-lattice multiplier order. -/
@[simp] theorem leftOrder_variableChange_periodLattice (E : WeierstrassCurve ℂ) [E.IsElliptic]
    (C : VariableChange ℂ) : (C • E).periodLattice.leftOrder = E.periodLattice.leftOrder := by
  rw [variableChange_periodLattice]
  exact E.periodLattice.leftOrder_smul C.u.isUnit.isRegular.left (by simp)

/-- Complex elliptic curves with the same {name}`j`-invariant have the same period-lattice
multiplier order. -/
theorem leftOrder_periodLattice_eq_of_j_eq {E E' : WeierstrassCurve ℂ} [E.IsElliptic]
    [E'.IsElliptic] (h : E.j = E'.j) : E.periodLattice.leftOrder = E'.periodLattice.leftOrder := by
  obtain ⟨C, rfl⟩ := exists_variableChange_of_j_eq E E' h
  exact (leftOrder_variableChange_periodLattice E C).symm

end WeierstrassCurve
