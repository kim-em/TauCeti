/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic maps from the Riemann sphere to projective space are polynomial

Every holomorphic map $`u : \mathbb{CP}^1 \to \mathbb{CP}^n` is given by polynomials: there are
polynomials $`P_0, \ldots, P_n` of degree at most $`d`, without common zero in $`\mathbb{C}` and
with coefficient vector of $`X^d` nonzero, such that $`u z = [P_0(z) : \cdots : P_n(z)]` at every
finite point $`z` of the Riemann sphere {lean}`OnePoint ℂ`, and $`u \infty` is the point
$`[c_0 : \cdots : c_n]` of the coefficients of $`X^d`
({forward}`TauCeti.RiemannSurface.exists_polynomial_eq_mk`). Equivalently, $`u` is the map
$`[x_0 : x_1] \mapsto [F_0(x_0, x_1) : \cdots : F_n(x_0, x_1)]` of the homogeneous polynomials
$`F_j = x_1^d P_j(x_0 / x_1)` of degree $`d`, which have no common zero on
$`\mathbb{C}^2 \setminus 0`. This is the classical description of the rational curves of projective
space by their parametrizations, the first step in identifying the holomorphic spheres of
$`\mathbb{CP}^n` of low degree; for instance a map of degree $`d = 1` is the line
$`[x] \mapsto [A x]` of an injective linear map $`A : \mathbb{C}^2 \to \mathbb{C}^{n+1}`.

The proof goes through the field of meromorphic functions on the sphere.

* *Ratios are meromorphic.* For a map $`u : X \to \mathbb{CP}^n` from any Riemann surface, the ratio
  $`x \mapsto u_j(x) / u_i(x)` of two homogeneous coordinates is meromorphic at every point near
  which $`u` is holomorphic ({forward}`TauCeti.RiemannSurface.meromorphicAt_rep_div_rep`): near such
  a point $`u` has holomorphic homogeneous coordinates $`F`
  ({name}`Projectivization.exists_contMDiffAt_eventually_eq_mk`), and the ratio is $`F_j / F_i`, a
  quotient of holomorphic functions.
* *The identity theorem.* On a connected $`X`, if the coordinate $`u_i` is nonzero at one point, it
  is nonzero on a punctured neighbourhood of every point
  ({forward}`TauCeti.RiemannSurface.eventually_rep_ne_zero`). The meromorphic function $`m` of the
  ratio $`u_i / u_i` is $`1` near the point where $`u_i` does not vanish, so $`m \ne 0`; its zeros
  are therefore isolated
  ({name}`TauCeti.RiemannSurface.MeromorphicFunction.eventually_finitePart_ne_zero`), and $`m`
  vanishes wherever $`u_i` does.
* *Rationality.* On the Riemann sphere every meromorphic function is rational
  ({name}`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`), so the ratios $`u_j / u_i` are
  rational functions $`r_j`. Clearing their denominators gives polynomials $`Q_j` with
  $`u z = [Q_0(z) : \cdots : Q_n(z)]` on a punctured neighbourhood of every finite point. Dividing
  by the greatest common divisor of the $`Q_j` removes their common zeros, and continuity of $`u`
  extends the formula to every finite point. At $`\infty` the formula becomes $`u(1 / w) = [R(w)]`
  for the reflected polynomials $`R_j(w) = w^d P_j(1 / w)`, whose value at $`w = 0` is the
  coefficient vector of $`X^d`.

Conversely, polynomials $`P_0, \ldots, P_n` without common zero in $`\mathbb{C}` whose coefficient
vector of $`X^d` is nonzero define the map $`z \mapsto [P_0(z) : \cdots : P_n(z)]`,
$`\infty \mapsto [\operatorname{coeff}(P_0, d) : \cdots : \operatorname{coeff}(P_n, d)]`
({forward}`TauCeti.RiemannSurface.polynomialSphere`), and when the $`P_j` have degree at most $`d`
it is holomorphic ({forward}`TauCeti.RiemannSurface.contMDiff_polynomialSphere`): read through
{name}`OnePoint.equivProjectivization`, it is the map
$`[x_0 : x_1] \mapsto [F_0(x_0, x_1) : \cdots : F_n(x_0, x_1)]` of the homogenizations
$`F_j = x_1^d P_j(x_0 / x_1)`, which are polynomial in $`(x_0, x_1)`, homogeneous of degree $`d` and
without common zero on $`\mathbb{C}^2 \setminus 0`. This produces the explicit holomorphic spheres
of projective space, such as a parametrized nodal cubic.

## Main results

* {forward}`TauCeti.RiemannSurface.meromorphicAt_rep_div_rep`: the ratios of the homogeneous
  coordinates of a holomorphic map to projective space are meromorphic.
* {forward}`TauCeti.RiemannSurface.eventually_rep_ne_zero`: a homogeneous coordinate of a
  holomorphic map on a connected Riemann surface that is nonzero somewhere has isolated zeros.
* {forward}`TauCeti.RiemannSurface.apply_infty_eq_mk_coeff`: a map from the Riemann sphere to
  projective space that is continuous at $`\infty` and given at the finite points by polynomials of
  degree at most $`d` takes at $`\infty` the value of their coefficient vector of $`X^d`.
* {forward}`TauCeti.RiemannSurface.exists_polynomial_eq_mk`: a holomorphic map from the Riemann
  sphere to projective space is given by polynomials.
* {forward}`TauCeti.RiemannSurface.exists_injective_eq_map_of_natDegree_le_one`: when these
  polynomials have degree at most one, the map is a line $`[x] \mapsto [A x]`.
* {forward}`TauCeti.RiemannSurface.polynomialSphere`,
  {forward}`TauCeti.RiemannSurface.contMDiff_polynomialSphere`: conversely, polynomials without
  common zero and of degree at most $`d`, with nonzero coefficient vector of $`X^d`, define a
  holomorphic map from the Riemann sphere to projective space.

## References

* Rick Miranda, _Algebraic Curves and Riemann Surfaces_, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter V (holomorphic maps of a Riemann surface to
  projective space are given by meromorphic functions).
* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, Theorem 2.9 (the meromorphic functions on the Riemann sphere are the rational functions).
-/

public section

open Filter Function OnePoint Polynomial Projectivization Set Topology
open scoped LinearAlgebra.Projectivization Manifold

namespace TauCeti.RiemannSurface

variable {n : ℕ}

section RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {u : X → ℙ ℂ (Fin (n + 1) → ℂ)}

/-- *The ratios of homogeneous coordinates are meromorphic.* For a map {lean}`u` from a Riemann
surface to projective space that is holomorphic near a point {lean}`x` (of class $`C^1` at
{lean}`x`), the ratio $`y \mapsto u_j(y) / u_i(y)` of two homogeneous coordinates of $`u(y)` is
meromorphic at {lean}`x`; it does not depend on the representatives chosen, and is $`0` where $`u_i`
vanishes. -/
theorem meromorphicAt_rep_div_rep {x : X} (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) 1 u x)
    (i j : Fin (n + 1)) :
    MeromorphicAt (fun y ↦ (u y).rep j / (u y).rep i) x := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiffAt_eventually_eq_mk hu
  have hd := (contMDiffAt_iff_eventually_mdifferentiableAt one_ne_zero).1 hF
  have hcoord (k : Fin (n + 1)) : MeromorphicAt (fun y ↦ F y k) x :=
    meromorphicAt_of_eventually_mdifferentiableAt <| hd.mono fun y hy ↦
      ((differentiable_apply k).differentiableAt).comp_mdifferentiableAt hy
  refine ((hcoord j).mul (hcoord i).inv).congr ?_
  filter_upwards [nhdsWithin_le_nhds hFu] with y ⟨hy, hyu⟩
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hyu, rep_div_rep_mk, div_eq_mul_inv]

/-- *Isolated zeros of a homogeneous coordinate.* If the {lean}`i`-th homogeneous coordinate of a
holomorphic map {lean}`u` from a connected Riemann surface to projective space is nonzero at one
point, then it is nonzero on a punctured neighbourhood of every point: {lean}`u` meets the
hyperplane $`x_i = 0` in a discrete set. -/
theorem eventually_rep_ne_zero [ConnectedSpace X] (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u)
    {i : Fin (n + 1)} {x₀ : X} (hx₀ : (u x₀).rep i ≠ 0) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, (u y).rep i ≠ 0 := by
  have hk (y : X) := meromorphicAt_rep_div_rep (hu.contMDiff (n := 1) y) i i
  set m := MeromorphicFunction.ofMeromorphic hk
  have hev (x : X) :
      m.finitePart =ᶠ[𝓝[≠] x] fun y ↦ (u y).rep i / (u y).rep i :=
    MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hk x
  -- `m ≠ 0`, since the ratio `uᵢ / uᵢ` is `1` near `x₀`.
  have hm0 : m ≠ 0 := by
    intro h0
    have hk₀ : ∀ᶠ y in 𝓝 x₀, (u y).rep i / (u y).rep i = 1 := by
      filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_affineOpen (K := ℂ) i).mem_nhds ((mem_affineOpen_iff i _).2 hx₀))] with y hy
      exact div_self ((mem_affineOpen_iff i _).1 hy)
    have : (𝓝[≠] x₀).NeBot := (chartAt ℂ x₀).nhdsNE_neBot (mem_chart_source ℂ x₀)
    obtain ⟨y, hy, hy₁⟩ := ((hev x₀).and (nhdsWithin_le_nhds hk₀)).exists
    beta_reduce at hy
    rw [h0, MeromorphicFunction.finitePart_zero, Pi.zero_apply, hy₁] at hy
    exact zero_ne_one hy
  -- The nonzero meromorphic function `m` has isolated zeros, and it vanishes wherever `uᵢ` does.
  filter_upwards [hev x, MeromorphicFunction.eventually_finitePart_ne_zero hm0 x] with y hy hne h
  rw [hy, h, div_zero] at hne
  exact hne rfl

end RiemannSurface

section Sphere

variable {u : OnePoint ℂ → ℙ ℂ (Fin (n + 1) → ℂ)}

/-- A holomorphic map from the Riemann sphere to projective space is given near every finite
point, off that point, by the values of polynomials. -/
private theorem exists_polynomial_eventually_eq_mk
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u) :
    ∃ Q : Fin (n + 1) → ℂ[X], ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z,
      ∃ hw : (fun j ↦ (Q j).eval w) ≠ 0, u w = mk ℂ _ hw := by
  obtain ⟨i, hi⟩ : ∃ i, (u ∞).rep i ≠ 0 := Function.ne_iff.1 (u ∞).rep_ne_zero
  -- The ratios `uⱼ / uᵢ` are rational functions `r j`; clear their denominators.
  set g : Fin (n + 1) → MeromorphicFunction (OnePoint ℂ) :=
    fun j ↦ MeromorphicFunction.ofMeromorphic fun x ↦
      meromorphicAt_rep_div_rep (hu.contMDiff (n := 1) x) i j
  set r : Fin (n + 1) → RatFunc ℂ := fun j ↦ MeromorphicFunction.ratFuncEquiv.symm (g j)
  set D : ℂ[X] := ∏ j, (r j).denom
  have hdvd (j : Fin (n + 1)) : (r j).denom ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose c hc using hdvd
  refine ⟨fun j ↦ (r j).num * c j, fun z ↦ ?_⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ (r j).denom_ne_zero
  have hDz : ∀ᶠ w in 𝓝[≠] z, D.eval w ≠ 0 :=
    eventually_codiscrete_iff_forall_eventually_nhdsNE.1 (eventually_eval_ne_zero_codiscrete hD) z
  have hrep : ∀ᶠ w : ℂ in 𝓝[≠] z, (u w).rep i ≠ 0 :=
    (OnePoint.tendsto_coe_nhdsNE z).eventually (eventually_rep_ne_zero hu hi _)
  have hval (j : Fin (n + 1)) :
      ∀ᶠ w : ℂ in 𝓝[≠] z, (g j).finitePart w = (u w).rep j / (u w).rep i :=
    (OnePoint.tendsto_coe_nhdsNE z).eventually
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ _)
  filter_upwards [hDz, hrep, eventually_all.2 hval] with w hDw hiw hjw
  have key (j : Fin (n + 1)) :
      ((r j).num * c j).eval w = D.eval w * ((u w).rep j / (u w).rep i) := by
    have hdw : (r j).denom.eval w ≠ 0 := fun h ↦ hDw (by rw [hc j, eval_mul, h, zero_mul])
    have hcw : (c j).eval w ≠ 0 := fun h ↦ hDw (by rw [hc j, eval_mul, h, mul_zero])
    have hgj : g j w = ↑((r j).eval (RingHom.id ℂ) w) := by
      rw [← MeromorphicFunction.ratFuncEquiv_apply_coe (r j) hdw]
      simp [r]
    rw [← hjw j, MeromorphicFunction.finitePart_of_eq_coe hgj, hc j]
    simp [RatFunc.eval]
    field_simp
  have hQ : (fun j ↦ ((r j).num * c j).eval w) ≠ 0 := fun h ↦ by
    have := congr_fun h i
    rw [key, div_self hiw, mul_one] at this
    exact hDw this
  refine ⟨hQ, ?_⟩
  conv_lhs => rw [← (u w).mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨(u w).rep i / D.eval w, funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, key]
  field_simp

/-- A map from the Riemann sphere to projective space that is continuous at $`\infty` and given at
every finite point by polynomials of degree at most {lean}`d` takes at $`\infty` the value of their
coefficient vector of $`X^d`, when it is nonzero: near $`\infty`, in the coordinate $`w = 1 / z`,
the map is given by the reflected polynomials $`w^d P_j(1 / w)`, whose value at $`w = 0` is that
coefficient vector. -/
theorem apply_infty_eq_mk_coeff (hu : ContinuousAt u ∞) {P : Fin (n + 1) → ℂ[X]} {d : ℕ}
    (hdeg : ∀ j, (P j).natDegree ≤ d) (hc : (fun j ↦ (P j).coeff d) ≠ 0)
    (hPz : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0) (hfin : ∀ z : ℂ, u z = mk ℂ _ (hPz z)) :
    u ∞ = mk ℂ _ hc := by
  set R : ℂ → Fin (n + 1) → ℂ := fun w j ↦ (reflect d (P j)).eval w
  have hRinv (w : ℂ) (hw : w ≠ 0) : (fun j ↦ (P j).eval w⁻¹) = (w⁻¹) ^ d • R w := by
    have : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
    funext j
    -- Reflecting `Pⱼ` in degree `d` gives `Pⱼ(1 / w) = w⁻¹ ^ d Rⱼ(w)`.
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ d (P j) (hdeg j)
    simpa [R, eval₂_id, mul_comm] using this.symm
  have hR0 : R 0 = fun j ↦ (P j).coeff d := by
    funext j
    simp [R, ← coeff_zero_eq_eval_zero, coeff_reflect]
  have hR (w : ℂ) : R w ≠ 0 := by
    rcases eq_or_ne w 0 with rfl | hw
    · rwa [hR0]
    · intro h
      exact hPz w⁻¹ (by rw [hRinv w hw, h, smul_zero])
  have hRcont : Continuous fun w ↦ mk ℂ (R w) (hR w) :=
    continuous_mk (continuous_pi fun j ↦ (reflect d (P j)).continuous) hR
  have hinf : Tendsto (fun w : ℂ ↦ ((w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) :=
    tendsto_coe_infty_of_tendsto_cobounded tendsto_inv₀_nhdsNE_zero
  simp_rw [← hR0]
  refine tendsto_nhds_unique (hu.tendsto.comp hinf)
    ((hRcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  rw [comp_apply, hfin, eq_comm, mk_eq_mk_iff']
  exact ⟨(w⁻¹) ^ d, (hRinv w hw).symm⟩

/-- *Holomorphic maps from the Riemann sphere to projective space are polynomial.* A holomorphic map
$`u : \mathbb{CP}^1 \to \mathbb{CP}^n`, with $`\mathbb{CP}^1` the Riemann sphere {lean}`OnePoint ℂ`,
is given by polynomials $`P_0, \ldots, P_n` of degree at most $`d` whose coefficient vector of
$`X^d` is nonzero and which have no common zero in $`\mathbb{C}`:
$`u z = [P_0(z) : \cdots : P_n(z)]` at every finite point $`z`, and
$`u(\infty) = [\operatorname{coeff}(P_0, d) : \cdots : \operatorname{coeff}(P_n, d)]`. In
homogeneous coordinates, {lean}`u` is the map of the homogeneous polynomials $`x_1^d P_j(x_0 / x_1)`
of degree $`d`, which have no common zero on $`\mathbb{C}^2 \setminus 0`. -/
theorem exists_polynomial_eq_mk (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u) :
    ∃ (d : ℕ) (P : Fin (n + 1) → ℂ[X]), (∀ j, (P j).natDegree ≤ d) ∧
      (∃ h : (fun j ↦ (P j).coeff d) ≠ 0, u ∞ = mk ℂ _ h) ∧
      ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0, u z = mk ℂ _ h := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_eventually_eq_mk hu
  -- Divide by the greatest common divisor to remove the common zeros.
  obtain ⟨P, hQP, hP⟩ := Finset.extract_gcd Q Finset.univ_nonempty
  have hPz (z : ℂ) : (fun j ↦ (P j).eval z) ≠ 0 := fun h ↦ by
    have hdvd : X - C z ∣ Finset.univ.gcd P :=
      Finset.dvd_gcd fun j _ ↦ dvd_iff_isRoot.2 (congr_fun h j)
    rw [hP] at hdvd
    exact not_isUnit_X_sub_C z (isUnit_of_dvd_one hdvd)
  have hcont : Continuous fun w : ℂ ↦ mk ℂ (fun j ↦ (P j).eval w) (hPz w) :=
    continuous_mk (continuous_pi fun j ↦ (P j).continuous) hPz
  have hfin (z : ℂ) : u z = mk ℂ (fun j ↦ (P j).eval z) (hPz z) := by
    refine tendsto_nhds_unique (l := 𝓝[≠] z) ((hu.continuous.tendsto _).comp
      ((OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds))
      ((hcont.tendsto z).mono_left nhdsWithin_le_nhds |>.congr' ?_)
    filter_upwards [hQ z] with w ⟨hw, huw⟩
    rw [comp_apply, huw, eq_comm, mk_eq_mk_iff']
    exact ⟨(Finset.univ.gcd Q).eval w, funext fun j ↦ by simp [hQP j (Finset.mem_univ j)]⟩
  set d := Finset.univ.sup fun j ↦ (P j).natDegree
  have hdeg (j : Fin (n + 1)) : (P j).natDegree ≤ d :=
    Finset.le_sup (f := fun j ↦ (P j).natDegree) (Finset.mem_univ j)
  -- Some polynomial has degree exactly `d`, so the coefficient vector of `X^d` is nonzero.
  have hcoeff : (fun j ↦ (P j).coeff d) ≠ 0 := by
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun j ↦ (P j).natDegree
    replace hj₀ : d = (P j₀).natDegree := hj₀
    rcases eq_or_ne d 0 with h | h
    · simpa [h, coeff_zero_eq_eval_zero] using hPz 0
    · intro hc
      have hj₀' : P j₀ ≠ 0 := fun h' ↦ h (by rw [hj₀, h', natDegree_zero])
      apply leadingCoeff_ne_zero.2 hj₀'
      rw [leadingCoeff, ← hj₀]
      exact congr_fun hc j₀
  exact ⟨d, P, hdeg,
    ⟨hcoeff, apply_infty_eq_mk_coeff hu.continuous.continuousAt hdeg hcoeff hPz hfin⟩,
    fun z ↦ ⟨hPz z, hfin z⟩⟩

/-- *Maps of degree one are lines.* If a map {lean}`u` from the Riemann sphere to projective space
is given, as in {name}`TauCeti.RiemannSurface.exists_polynomial_eq_mk`, by polynomials
$`P_0, \ldots, P_n` of degree at most $`1` with nonzero coefficient vector of {name}`X`, then it is
the line $`[x] \mapsto [A x]` of the injective linear map $`A : \mathbb{C}^2 \to \mathbb{C}^{n+1}`
sending $`(x_0, x_1)` to $`x_0 b + x_1 a`, where $`a` and $`b` are the coefficient vectors of $`1`
and of {name}`X`, read through the identification {name}`OnePoint.equivProjectivization` of the
Riemann sphere with {lean}`ℙ ℂ (Fin 2 → ℂ)`. -/
theorem exists_injective_eq_map_of_natDegree_le_one {P : Fin (n + 1) → ℂ[X]}
    (hdeg : ∀ j, (P j).natDegree ≤ 1) (hc : (fun j ↦ (P j).coeff 1) ≠ 0)
    (hinf : u ∞ = mk ℂ _ hc)
    (hz : ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0, u z = mk ℂ _ h) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (hA : Injective A),
      (∀ x, A x = fun j ↦ x 0 * (P j).coeff 1 + x 1 * (P j).coeff 0) ∧
      ∀ x, u x = Projectivization.map A hA (equivProjectivization ℂ x) := by
  obtain ⟨A, hA⟩ : ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ,
      ∀ x, A x = fun j ↦ x 0 * (P j).coeff 1 + x 1 * (P j).coeff 0 :=
    ⟨(LinearMap.proj 0).smulRight (fun j ↦ (P j).coeff 1) +
      (LinearMap.proj 1).smulRight (fun j ↦ (P j).coeff 0), fun x ↦ by ext j; simp⟩
  have heval (t : ℂ) : (fun j ↦ (P j).eval t) = A ![t, 1] := by
    ext j
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hdeg j)]
    simp only [hA, eval_add, eval_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx ↦ ?_
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · -- The second coordinate vanishes, so `x 0 • b = 0` with `b ≠ 0`.
      have h0 : x 0 = 0 := by
        by_contra h0
        refine hc (_root_.funext fun j ↦ ?_)
        have := congr_fun hx j
        simp only [hA, h1, zero_mul, add_zero, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left h0
      ext k
      fin_cases k <;> simp [h0, h1]
    · -- Otherwise `A x` is a nonzero multiple of the values `P (x 0 / x 1)`, which do not vanish.
      obtain ⟨hne, -⟩ := hz (x 0 / x 1)
      refine absurd (_root_.funext fun j ↦ ?_) hne
      have := congr_fun hx j
      simp only [hA, Pi.zero_apply] at this
      rw [show (P j).eval (x 0 / x 1) = A ![x 0 / x 1, 1] j from congr_fun (heval _) j, hA]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      field_simp
      linear_combination this
  refine ⟨A, hinj, hA, fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [hinf, equivProjectivization_apply_infinity, map_mk]
    congr 1
    ext j
    simp [hA]
  | coe t =>
    obtain ⟨hne, hut⟩ := hz t
    rw [hut, equivProjectivization_apply_coe, map_mk]
    congr 1
    exact heval t

end Sphere

/-! ### Polynomial spheres -/

section Polynomial

open scoped ContDiff

/-- The *polynomial sphere* of polynomials $`P_0, \ldots, P_n` without common zero in $`\mathbb{C}`
and with nonzero coefficient vector of $`X^d`: the map from the Riemann sphere to projective space
sending a finite point $`z` to $`[P_0(z) : \cdots : P_n(z)]` and $`\infty` to
$`[\operatorname{coeff}(P_0, d) : \cdots : \operatorname{coeff}(P_n, d)]`. When the $`P_j` have
degree at most {lean}`d` it is holomorphic
({forward}`TauCeti.RiemannSurface.contMDiff_polynomialSphere`). Conversely, every holomorphic map is
given at $`\infty` and at the finite points in this way
({name}`TauCeti.RiemannSurface.exists_polynomial_eq_mk`). -/
noncomputable def polynomialSphere (P : Fin (n + 1) → ℂ[X]) (d : ℕ)
    (hc : (fun j ↦ (P j).coeff d) ≠ 0) (hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0) :
    OnePoint ℂ → ℙ ℂ (Fin (n + 1) → ℂ) :=
  fun x ↦ x.elim (mk ℂ _ hc) fun z ↦ mk ℂ _ (hP z)

variable {P : Fin (n + 1) → ℂ[X]} {d : ℕ} {hc : (fun j ↦ (P j).coeff d) ≠ 0}
  {hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0}

@[simp]
theorem polynomialSphere_infty : polynomialSphere P d hc hP ∞ = mk ℂ _ hc :=
  (rfl)

@[simp]
theorem polynomialSphere_coe (z : ℂ) : polynomialSphere P d hc hP z = mk ℂ _ (hP z) :=
  (rfl)

/-- At a vector {lean}`v` with {lean}`v 1 = 0`, the homogenizations $`x_1^d P_j(x_0 / x_1)` take the
values {lean}`v 0 ^ d` times the coefficient vector of $`X^d`
({name}`Polynomial.aeval_homogenize_of_eq_zero`). -/
private theorem eval_homogenize_eq_smul_coeff {v : Fin 2 → ℂ} (h1 : v 1 = 0) :
    (fun j ↦ MvPolynomial.eval v ((P j).homogenize d)) = v 0 ^ d • fun j ↦ (P j).coeff d :=
  funext fun j ↦ by
    simpa [mul_comm] using aeval_homogenize_of_eq_zero (P j) d v h1

/-- At a vector {lean}`v` with {lean}`v 1 ≠ 0`, the homogenizations $`x_1^d P_j(x_0 / x_1)` of
polynomials of degree at most {lean}`d` take the values {lean}`v 1 ^ d` times the values
$`P_j(v(1)^{-1} \cdot v(0))`. -/
private theorem eval_homogenize_eq_smul_eval (hdeg : ∀ j, (P j).natDegree ≤ d) {v : Fin 2 → ℂ}
    (h1 : v 1 ≠ 0) :
    (fun j ↦ MvPolynomial.eval v ((P j).homogenize d)) =
      v 1 ^ d • fun j ↦ (P j).eval ((v 1)⁻¹ * v 0) := by
  funext j
  rw [eval_homogenize (hdeg j) v h1, Pi.smul_apply, smul_eq_mul, mul_comm, div_eq_inv_mul]

/-- A nonzero vector {lean}`v` has {lean}`v 1 ≠ 0`, where the homogenizations are a nonzero multiple
of the values $`P_j(v(1)^{-1} \cdot v(0))`, or $`v 0 \ne 0 = v 1`, where they are a nonzero multiple
of the coefficient vector of $`X^d`; so they have no common zero on $`\mathbb{C}^2 \setminus 0`. -/
private theorem eval_homogenize_ne_zero (hdeg : ∀ j, (P j).natDegree ≤ d)
    (hc : (fun j ↦ (P j).coeff d) ≠ 0) (hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) : (fun j ↦ MvPolynomial.eval v ((P j).homogenize d)) ≠ 0 := by
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    rw [eval_homogenize_eq_smul_coeff h1]
    exact smul_ne_zero (pow_ne_zero _ h0) hc
  · rw [eval_homogenize_eq_smul_eval hdeg h1]
    exact smul_ne_zero (pow_ne_zero _ h1) (hP _)

/-- *Polynomial spheres are holomorphic.* If the polynomials $`P_0, \ldots, P_n` have degree at most
{lean}`d`, no common zero in $`\mathbb{C}` and nonzero coefficient vector of $`X^d`, then the map
$`z \mapsto [P_0(z) : \cdots : P_n(z)]`,
$`\infty \mapsto [\operatorname{coeff}(P_0, d) : \cdots : \operatorname{coeff}(P_n, d)]` from the
Riemann sphere to projective space is analytic, that is holomorphic. -/
theorem contMDiff_polynomialSphere (hdeg : ∀ j, (P j).natDegree ≤ d) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω (polynomialSphere P d hc hP) := by
  -- Read through `OnePoint.equivProjectivization`, the sphere is the map of the homogenizations.
  have hf : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (polynomialSphere P d hc hP ∘ (equivProjectivization ℂ).symm) := by
    refine Projectivization.contMDiff_of_contDiffOn
      (F := fun v j ↦ MvPolynomial.eval v ((P j).homogenize d))
      (contDiff_pi.2 fun j ↦
        (AnalyticOnNhd.eval_mvPolynomial ((P j).homogenize d)).contDiff).contDiffOn
      (fun v hv ↦ eval_homogenize_ne_zero hdeg hc hP hv) fun v hv ↦ ?_
    rw [comp_apply, equivProjectivization_symm_apply_mk, eq_comm]
    split_ifs with h1
    · rw [polynomialSphere_infty, mk_eq_mk_iff']
      exact ⟨v 0 ^ d, (eval_homogenize_eq_smul_coeff h1).symm⟩
    · rw [polynomialSphere_coe, mk_eq_mk_iff']
      exact ⟨v 1 ^ d, (eval_homogenize_eq_smul_eval hdeg h1).symm⟩
  have h := hf.comp contMDiff_equivProjectivization
  simpa [Function.comp_def] using h

end Polynomial

end TauCeti.RiemannSurface
