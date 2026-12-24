/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Topology.VectorBundle.IsometricAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar averages of operators between sections of bundles with group actions

Let a group $`G` act on a manifold $`M`, and on vector bundles $`E` and $`F` over $`M` by linear
isometries of the fibres covering this action ({name}`TauCeti.IsometricBundleAction`), written
$`\Phi g y : E_{g^{-1} y} \to E_y` and $`\Psi g y : F_{g^{-1} y} \to F_y`, so that $`g` moves a
section $`s` of $`E` to $`y \mapsto \Phi(g, y)(s(g^{-1} y))`. Suppose that the elements $`g^{-1}`
move $`C^n` sections of $`E` to $`C^n` sections, by maps $`\sigma g`. An operator
$`P : \Gamma(E) \to \Gamma(F)` on the $`C^n` sections is moved by $`g` to
$`g \cdot P = g \circ P \circ g^{-1}`, that is

$`(g \cdot P)(s)(x) = \Psi(g, x)(P(\sigma(g, s))(g^{-1} x))`.

For a measure $`\nu` on $`G`, such as a Haar measure, the *Haar average* of $`P` is the operator
$`Q` with $`Q(s)(x) = \int (g \cdot P)(s)(x) \, d\nu(g)`. The fibres of $`F` are only normed spaces,
not necessarily complete, so this identity is read through every continuous linear functional
$`\varphi` on $`F_x`:

$`\varphi(Q(s, x)) = \int \varphi((g \cdot P)(s, x)) \, d\nu(g)`.

Averages of pseudodifferential operators between bundles are constructed in this form, with the
action on $`M` written through diffeomorphisms $`\rho g`, for instance for operators of order
$`-\infty` in
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage")}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`.
This file proves the basic properties of such averages, the bundle forms of
{name (scope := "TauCeti.Geometry.Diffeomorphism.HaarAverage")}`TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`
and
{name (scope := "TauCeti.Geometry.Diffeomorphism.HaarAverage")}`TauCeti.integral_pushforwardOperator_apply_of_forall_eq`
for operators on functions:

* {forward}`TauCeti.IsometricBundleAction.eq_of_forall_apply_eq_integral`: the identity determines
  $`Q`, since continuous linear functionals separate the points of a normed space over $`\mathbb{R}`
  or $`\mathbb{C}`;
* {forward}`TauCeti.IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral`: *the
  Haar average is equivariant.* For a left-invariant $`\nu`, $`Q` commutes with the actions: if
  $`v(y) = \Phi(h, y)(u(h^{-1} y))` for all $`y`, then $`Q(v, y) = \Psi(h, y)(Q(u, h^{-1} y))`. This
  is the form of equivariance from which the realizations of equivariant elliptic operators in
  $`L^2` commute with the unitary representations of $`G`
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex")}`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`);
* {forward}`TauCeti.IsometricBundleAction.apply_eq_measureReal_smul_of_forall_apply_eq_integral`,
  {forward}`TauCeti.IsometricBundleAction.eq_of_forall_apply_eq_integral_of_isProbabilityMeasure`:
  *averaging fixes equivariant operators*, up to the total mass $`\nu(G)`; for a probability
  measure the average of an equivariant operator is the operator itself, and in particular
  averaging over the trivial group does nothing.

For bundle maps, the operators of order zero, the corresponding average is
{name (scope := "TauCeti.Topology.VectorBundle.LinearAction.HomAverage")}`TauCeti.LinearBundleAction.averageHom`,
with the same two properties
({name (scope := "TauCeti.Topology.VectorBundle.LinearAction.HomAverage")}`TauCeti.LinearBundleAction.averageHom_equivariant`,
{name (scope := "TauCeti.Topology.VectorBundle.LinearAction.HomAverage")}`TauCeti.LinearBundleAction.averageHom_of_forall`).

Equivariance is the left invariance of $`\nu`, through $`h \cdot (g \cdot P) = (h g) \cdot P`, and
needs neither measurability nor integrability of the integrands: both sides of
$`\int f(h g) \, d\nu(g) = \int f(g) \, d\nu(g)` vanish together when $`f` is not integrable.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.IsometricBundleAction

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {EM : Type*} [NormedAddCommGroup EM]
  [NormedSpace 𝕜' EM] {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜' EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace 𝕜' V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle V E] [VectorBundle 𝕜 V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace 𝕜' W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace 𝕜 (F x)] [FiberBundle W F] [VectorBundle 𝕜 W F]
  {G : Type*} [Group G] [MulAction G M]
  {Φ : IsometricBundleAction 𝕜 V E G} {Ψ : IsometricBundleAction 𝕜 W F G}
  {σ : G → Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; V, E⟯} {P Q : Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; W, F⟯}

/-- Moving the section {lean}`u` by {lean}`h` and then by $`g^{-1}` is moving it by
$`(h^{-1} g)^{-1} = g^{-1} h`. -/
private theorem inv_mul_apply_eq_of_forall_apply_eq
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {h : G} {u v : Cₛ^n⟮I; V, E⟯} (hv : ∀ y, v y = Φ h y (u (h⁻¹ • y))) (g : G) :
    σ (h⁻¹ * g) u = σ g v := by
  ext y
  -- The vector `Φ k y (u (k⁻¹ • y))` depends on `k` only through its value, so it can be rewritten
  -- along `(h⁻¹ * g)⁻¹ = g⁻¹ * h`.
  have key : ∀ k k' : G, k = k' → Φ k y (u (k⁻¹ • y)) = Φ k' y (u (k'⁻¹ • y)) := by
    rintro k _ rfl
    rfl
  rw [hσ, hσ, hv, key _ (g⁻¹ * h) (by rw [mul_inv_rev, inv_inv]), Φ.map_mul]

/-- Moving an equivariant operator by any {lean}`g` gives it back. -/
private theorem apply_apply_inv_smul_eq (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (g : G) (s : Cₛ^n⟮I; V, E⟯) (x : M) :
    Ψ g x (P (σ g s) (g⁻¹ • x)) = P s x :=
  (hP g (σ g s) s (fun y ↦ by rw [hσ, Φ.apply_inv_apply]) x).symm

variable [MeasurableSpace G] {ν : Measure G}

omit [NormedSpace 𝕜 V] [∀ x, NormedSpace 𝕜 (E x)] [VectorBundle 𝕜 V E] in
/-- *The Haar average is unique.* Two operators {lean}`Q₁` and {lean}`Q₂` whose values, read through
every continuous linear functional, are the averages
$`\int \varphi(\Psi(g, x)(P(\sigma(g, s))(g^{-1} \cdot x))) \, d\nu(g)` of the moved operators are
equal. -/
theorem eq_of_forall_apply_eq_integral {Q₁ Q₂ : Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; W, F⟯}
    (hQ₁ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q₁ s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (hQ₂ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q₂ s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν) :
    Q₁ = Q₂ := by
  ext s x
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ (hQ₁ s x φ).trans (hQ₂ s x φ).symm

/-- *The Haar average is equivariant.* Let {lean}`ν` be a left-invariant measure on {lean}`G`, such
as a Haar measure, and let {lean}`Q` be the Haar average of an operator {lean}`P` between the $`C^n`
sections of {lean}`E` and {lean}`F`:
$`\varphi(Q(s, x)) = \int \varphi(\Psi(g, x)(P(\sigma(g, s))(g^{-1} \cdot x))) \, d\nu(g)` for every
continuous linear functional $`\varphi` on $`F_x`, where $`\sigma g` moves sections by $`g^{-1}`.
Then {lean}`Q` commutes with the actions of {lean}`G`: if {lean}`v` is {lean}`u` moved by {lean}`h`,
that is {lean}`v y = Φ h y (u (h⁻¹ • y))`, then {lean}`Q v y = Ψ h y (Q u (h⁻¹ • y))`. -/
theorem apply_eq_apply_inv_smul_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant] (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (h : G) {u v : Cₛ^n⟮I; V, E⟯} (hv : ∀ y, v y = Φ h y (u (h⁻¹ • y))) (y : M) :
    Q v y = Ψ h y (Q u (h⁻¹ • y)) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ ?_
  -- Read `φ ∘ Ψ h y` as a functional on the fibre over `h⁻¹ • y`, and move by `h * g` at once.
  have hmul (g : G) : φ (Ψ h y (Ψ g (h⁻¹ • y) (P (σ g u) (g⁻¹ • h⁻¹ • y)))) =
      φ (Ψ (h * g) y (P (σ (h⁻¹ * (h * g)) u) ((h * g)⁻¹ • y))) := by
    rw [inv_mul_cancel_left, Ψ.map_mul]
  have hu := hQ u (h⁻¹ • y) (φ.comp (Ψ h y).toContinuousLinearMap)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hmul] at hu
  rw [hu, hQ]
  rw [integral_mul_left_eq_self (fun k ↦ φ (Ψ k y (P (σ (h⁻¹ * k) u) (k⁻¹ • y)))) h]
  simp only [inv_mul_apply_eq_of_forall_apply_eq hσ hv]

/-- *Averaging fixes equivariant operators, up to the total mass.* If {lean}`P` commutes with the
actions of {lean}`G` and {lean}`Q` is its average for a measure {lean}`ν`, then
$`Q s x = \nu(G) \cdot P s x`. -/
theorem apply_eq_measureReal_smul_of_forall_apply_eq_integral
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (s : Cₛ^n⟮I; V, E⟯) (x : M) :
    Q s x = (ν.real Set.univ : 𝕜) • P s x := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ ?_
  simp only [hQ, apply_apply_inv_smul_eq hσ hP, integral_const, map_smul,
    RCLike.real_smul_eq_coe_mul, smul_eq_mul]

/-- *Averaging over a probability measure fixes equivariant operators.* If {lean}`P` commutes with
the actions of {lean}`G` and {lean}`ν` is a probability measure, such as the normalized Haar measure
of a compact group, the average of {lean}`P` is {lean}`P`. In particular averaging over the trivial
group does nothing. -/
theorem eq_of_forall_apply_eq_integral_of_isProbabilityMeasure [IsProbabilityMeasure ν]
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν) :
    Q = P := by
  ext s x
  rw [apply_eq_measureReal_smul_of_forall_apply_eq_integral hσ hP hQ, probReal_univ,
    RCLike.ofReal_one, one_smul]

end TauCeti.IsometricBundleAction
