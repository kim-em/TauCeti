/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Flow
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus
import TauCeti.LinearAlgebra.Matrix.CokernelIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Covering multiplicity and homology divisibility of closed suspension orbits

Let $`\varphi` be a diffeomorphism of a manifold $`M` and $`Y_{\varphi}` its smooth mapping torus. A
point $`x` of period $`d` under $`\varphi` gives a closed orbit $`\gamma` of the suspension flow, of
period $`d` ({name}`TauCeti.SmoothMappingTorus.flowClosedOrbit`). In the suspension coordinates its
real period is the integer $`d`, which is also the number of times it winds around the base circle
$`\mathbb{R} / \mathbb{Z}`
({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom_closedOrbitHomologyClass`), and its covering
multiplicity is $`d / m`, where $`m` is the least period of $`x`
({name}`TauCeti.SmoothMappingTorus.multiplicity_flowClosedOrbit`). This file compares the
multiplicity with a further invariant, the divisibility of the integral class
$`[\gamma] \in H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass`): the integers $`k` for which
$`[\gamma] = k \cdot c` for some class $`c`.

* *Multiplicity divides the class.* The class of $`\gamma` is its multiplicity times the class of
  the underlying primitive closed orbit, the closed orbit through $`x` of period $`m`
  ({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_multiplicity_nsmul`), and the
  same holds for the classes of the orbit tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma` in
  $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`
  ({forward}`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_eq_multiplicity_nsmul`). These tori
  have the same image for every multiple of $`m`, so their image does not record the multiplicity.
* *Divisors of the class divide the period.* If $`[\gamma] = k \cdot c`, then $`k` divides $`d`,
  since the projection of $`Y_{\varphi}` to the base circle sends $`[\gamma]` to $`d` times the
  circuit class of $`\mathbb{R} / \mathbb{Z}`
  ({name}`TauCeti.SmoothMappingTorus.singularHomologyMap_proj_closedOrbitHomologyClass`,
  {forward}`TauCeti.SmoothMappingTorus.dvd_of_zsmul_eq_closedOrbitHomologyClass`).

So the multiplicity divides the class, and every divisor of the class divides the period. For a
linear map $`\varphi(x) = A \cdot x` of the torus $`\iota \to \mathbb{R} / p\mathbb{Z}`, with
$`\det (1 - A^d) \ne 0`, the class of $`\gamma` is $`d \cdot [\gamma_0] - j(\tau_d x)`, where
$`[\gamma_0]` is the class of the closed orbit of period $`1` through $`0`,
$`\tau_d x \in \mathbb{Z}^i / (1 - A) \mathbb{Z}^i` is the torsion label of $`x` and $`j` is induced
by the inclusion of the fibre
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`). Since
$`(c, n) \mapsto n \cdot [\gamma_0] - j c` is an isomorphism
$`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i \times \mathbb{Z} \simeq H_1(Y_{\varphi}; \mathbb{Z})`, the
class $`[\gamma]` is divisible by $`k` exactly when $`k` divides both $`d` and the torsion label
({forward}`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff`). When
$`\det (1 - A) = \pm1`, the torsion group $`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i` is trivial,
$`[\gamma] = d \cdot [\gamma_0]`
({forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_of_isUnit_det`), and
$`[\gamma]` is divisible by exactly the divisors of its period
({forward}`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff_of_isUnit_det`),
whatever its multiplicity.

*The cat map.* For Arnold's cat map {forward_lean}`A = !![2, 1; 1, 1]`, $`\det (1 - A) = -1`, the
square of the cat map has five fixed points and the cat map only one, so the cat map has a point of
least period two ({name}`TauCeti.exists_minimalPeriod_catMapUnit_smul_eq_two`). Its closed orbit is
primitive, of multiplicity one, and its class is $`2 \cdot [\gamma_0]`
({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul)}`exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul`).
So the homology divisibility of a closed orbit is not its covering multiplicity: a primitive closed
orbit may lie in a divisible class.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_multiplicity_nsmul`,
  {forward}`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_eq_multiplicity_nsmul`: the class of
  a closed orbit, and of its orbit torus, is its multiplicity times the class of the underlying
  primitive one.
* {forward}`TauCeti.SmoothMappingTorus.dvd_of_zsmul_eq_closedOrbitHomologyClass`: every divisor of
  the class of a closed orbit divides its period.
* {forward}`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff`: for a linear
  torus map, the divisors of the class of a closed orbit are the common divisors of its period and
  its torsion label.
* {forward}`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff_of_isUnit_det`:
  when $`\det (1 - A) = \pm1`, they are the divisors of its period.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul)}`exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul`:
  the cat map has a primitive closed orbit whose class is divisible by two.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### Multiplicity and divisibility for an arbitrary monodromy -/

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [LocallyCompactSpace M] {n : ℕ∞ω} {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M}

/-- *The class of a closed orbit is a multiple of its primitive class.* The integral class of the
closed orbit through a point {lean}`x` of period $`d > 0` is its multiplicity $`d / m` times the
class of the underlying primitive closed orbit, the closed orbit through {lean}`x` of period the
least period $`m` of {lean}`x`. -/
theorem closedOrbitHomologyClass_eq_multiplicity_nsmul (h : IsPeriodicPt φ d x) (hd : 0 < d) :
    closedOrbitHomologyClass h = ((flowClosedOrbit φ h hd).multiplicity : ℕ) •
      closedOrbitHomologyClass (isPeriodicPt_minimalPeriod φ x) :=
  closedOrbitHomologyClass_eq_nsmul h _ (multiplicity_mul_minimalPeriod_flowClosedOrbit h hd)

/-- *The class of an orbit torus is a multiple of its primitive class.* The integral class of the
orbit torus $`(\mathbb{R} / \mathbb{Z}) \times \gamma` of the closed orbit $`\gamma` through a point
{lean}`x` of period $`d > 0` is the multiplicity of $`\gamma` times the class of the orbit torus of
the underlying primitive closed orbit. Both tori have the same image
({name}`TauCeti.SmoothMappingTorus.range_orbitTorus`). -/
theorem orbitTorusHomologyClass_eq_multiplicity_nsmul (h : IsPeriodicPt φ d x) (hd : 0 < d) :
    orbitTorusHomologyClass h = ((flowClosedOrbit φ h hd).multiplicity : ℕ) •
      orbitTorusHomologyClass (isPeriodicPt_minimalPeriod φ x) := by
  rw [orbitTorusHomologyClass_def, closedOrbitHomologyClass_eq_multiplicity_nsmul h hd,
    map_nsmul, orbitTorusHomologyClass_def]

omit [T2Space M] [LocallyCompactSpace M] in
/-- *Divisors of the class of a closed orbit divide its period.* If the integral class of the closed
orbit through a point of period {lean}`d` is $`k \cdot c` for some class {lean}`c`, then {lean}`k`
divides {lean}`d`. -/
theorem dvd_of_zsmul_eq_closedOrbitHomologyClass (h : IsPeriodicPt φ d x) {k : ℤ}
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : k • c = closedOrbitHomologyClass h) : k ∣ d := by
  -- The base projection sends `[γ]` to `d` times the circuit class of the base circle.
  have hπ := congrArg (AddCircle.firstHomologyAddEquiv 1)
    (singularHomologyMap_proj_closedOrbitHomologyClass h)
  refine ⟨AddCircle.firstHomologyAddEquiv 1
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, continuous_proj φ⟩ c), ?_⟩
  simpa [← hc, AddCircle.firstHomologyAddEquiv_fundamentalClass] using hπ.symm

end General

/-! ### Linear torus maps -/

section Linear

variable {d : ℕ} {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- *Divisibility of the class of a torsion label and a period.* For the mapping torus of
$`\varphi(x) = A \cdot x`, the class $`n \cdot [\gamma_0] - j c` of $`H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TauCeti.SmoothMappingTorus.torsionPeriodClassHom`) is divisible by {lean}`k` exactly when
the torsion label $`c \in \mathbb{Z}^i / (1 - A) \mathbb{Z}^i` is divisible by {lean}`k` and
{lean}`k` divides {lean}`n`. -/
theorem exists_zsmul_eq_torsionPeriodClassHom_iff (hφ : ⇑φ = fun y ↦ A • y) (k : ℤ)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    (∃ h, k • h = torsionPeriodClassHom φ hφ (c, n)) ↔ (∃ c', k • c' = c) ∧ k ∣ n := by
  constructor
  · rintro ⟨h, hh⟩
    -- Write `h` in the coordinates of `torsionPeriodClassEquiv` and compare coordinates.
    obtain ⟨⟨c', n'⟩, rfl⟩ := torsionPeriodClassHom_surjective hφ h
    rw [← map_zsmul] at hh
    have := torsionPeriodClassHom_injective hφ hh
    rw [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at this
    exact ⟨⟨c', this.1⟩, ⟨n', this.2.symm⟩⟩
  · rintro ⟨⟨c', rfl⟩, ⟨n', rfl⟩⟩
    exact ⟨torsionPeriodClassHom φ hφ (c', n'), by rw [← map_zsmul, Prod.smul_mk, smul_eq_mul]⟩

/-- *Divisibility of the class of a closed orbit of a linear torus map.* For a point {lean}`x` of
period {lean}`d` of $`\varphi(x) = A \cdot x`, with $`\det (1 - A^d) \ne 0`, the class of its closed
orbit in $`H_1(Y_{\varphi}; \mathbb{Z})` is divisible by {lean}`k` exactly when {lean}`k` divides
{lean}`d` and the torsion label $`\tau_d x` of {lean}`x` is divisible by {lean}`k` in
$`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i`. -/
theorem exists_zsmul_eq_closedOrbitHomologyClass_iff (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p} (hx : IsPeriodicPt φ d x)
    (k : ℤ) :
    (∃ h, k • h = closedOrbitHomologyClass hx) ↔
      (∃ c, k • c = Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩) ∧ k ∣ d := by
  rw [closedOrbitHomologyClass_eq_torsionPeriodClassHom hφ hd hx,
    exists_zsmul_eq_torsionPeriodClassHom_iff]

variable (hφ : ⇑φ = fun y ↦ A • y) (hdet : IsUnit (1 - (A : Matrix ι ι ℤ)).det)
include hdet

include hφ in
/-- *Closed orbits when $`\det (1 - A) = \pm1`.* For $`\varphi(x) = A \cdot x` with
$`\det (1 - A) = \pm1`, as for Arnold's cat map, the class of the closed orbit through a point of
period {lean}`d` is $`d \cdot [\gamma_0]`, where $`[\gamma_0]` is the class of the closed orbit of
period $`1` through $`0`: the torsion group $`\mathbb{Z}^i / (1 - A) \mathbb{Z}^i` is trivial, so a
class of $`H_1(Y_{\varphi}; \mathbb{Z})` is determined by its time period. -/
theorem closedOrbitHomologyClass_eq_nsmul_of_isUnit_det {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx =
      d • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
  have : Subsingleton ((ι → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.subsingleton_quotient_range_mulVecLin_of_isUnit_det hdet
  -- Write the class as `n • [γ₀] - j c`; then `c = 0`, and `n = d` is its time period.
  obtain ⟨⟨c, n⟩, hcn⟩ := torsionPeriodClassHom_surjective hφ (closedOrbitHomologyClass hx)
  have hn : (d : ℤ) = n := by
    rw [← intTimePeriodHom_closedOrbitHomologyClass hx, ← hcn,
      intTimePeriodHom_torsionPeriodClassHom]
  rw [← hcn, Subsingleton.elim c 0, ← hn, torsionPeriodClassHom_apply, map_zero, sub_zero,
    natCast_zsmul]

include hφ in
/-- *Divisibility of closed orbits when $`\det (1 - A) = \pm1`.* For $`\varphi(x) = A \cdot x` with
$`\det (1 - A) = \pm1`, the class of the closed orbit through a point of period {lean}`d` is
divisible by {lean}`k` exactly when {lean}`k` divides {lean}`d`, whatever the multiplicity of the
closed orbit. -/
theorem exists_zsmul_eq_closedOrbitHomologyClass_iff_of_isUnit_det {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) (k : ℤ) :
    (∃ h, k • h = closedOrbitHomologyClass hx) ↔ k ∣ d := by
  have hγ : closedOrbitHomologyClass hx = torsionPeriodClassHom φ hφ (0, d) := by
    rw [closedOrbitHomologyClass_eq_nsmul_of_isUnit_det hφ hdet hx,
      torsionPeriodClassHom_apply, map_zero, sub_zero, natCast_zsmul]
  rw [hγ, exists_zsmul_eq_torsionPeriodClassHom_iff, and_iff_right ⟨0, smul_zero k⟩]

end Linear

/-! ### The cat map -/

section CatMap

variable {p : ℝ} [Fact (0 < p)]
  {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}

/-- *A primitive closed orbit in a divisible class.* For the cat map $`\varphi(x) = P \cdot x` of
the torus {lean}`Fin 2 → AddCircle p`, {forward_lean}`P = !![2, 1; 1, 1]`, there is a point $`x` of
period two whose closed orbit is primitive, of multiplicity one, and whose class in
$`H_1(Y_{\varphi}; \mathbb{Z})` is $`2 \cdot [\gamma_0]`, where $`[\gamma_0]` is the class of the
closed orbit of period $`1` through $`0`. So the homology divisibility of a closed orbit is not its
covering multiplicity. -/
theorem exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) :
    ∃ (x : Fin 2 → AddCircle p) (hx : IsPeriodicPt φ 2 x),
      (flowClosedOrbit φ hx two_pos).IsPrimitive ∧
        closedOrbitHomologyClass hx =
          2 • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_catMapUnit_smul_eq_two p (Fact.out : 0 < p).ne'
  rw [← hφ] at hx
  have hper := isPeriodicPt_minimalPeriod φ x
  rw [hx] at hper
  refine ⟨x, hper, (isPrimitive_flowClosedOrbit_iff hper two_pos).2 hx, ?_⟩
  exact closedOrbitHomologyClass_eq_nsmul_of_isUnit_det hφ isUnit_det_one_sub_coe_catMapUnit hper

end CatMap

end TauCeti.SmoothMappingTorus
