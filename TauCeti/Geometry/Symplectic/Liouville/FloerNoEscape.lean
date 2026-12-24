/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.ReProdIm
import scripts.DocRoles

set_option doc.verso true

/-!
# No escape for Floer cylinders of Hamiltonians linear or radial at infinity

Let $`M` be a completion of the Liouville domain $`W \subseteq M` for the symplectic form
$`\omega = d\alpha`, with radial coordinate $`r`, given by {name}`TauCeti.liouvilleRadialCoordinate`
applied to $`Z` and $`W`, on its cylindrical end, and let $`R \ge 1`. Symplectic homology is built
from Floer cylinders $`u : \mathbb{R} \times (\mathbb{R} / \mathbb{Z}) \to M` of Hamiltonians which
are linear at infinity, $`K = a r + b` on $`\{r > R\}`, and from the continuation cylinders between
them, along which the slope $`a` varies with the point $`w = s + i t` of the cylinder. Here a
cylinder is a map $`u : \mathbb{C} \to M` periodic of period $`I`, and it solves the Floer equation

$`\partial_t u = J_w(u) \partial_s u + X_{K_w}(u)`,

with the convention $`\iota_{X_K} \omega = dK`, at the points which it maps into $`\{r > R\}`. If
the almost complex structures $`J_w` are of contact type and tamed by $`\omega` on $`\{r > R\}`, and
the slope does not decrease in $`s`, then a Floer cylinder whose two ends lie in $`\{r \le R\}` lies
entirely in $`\{r \le R\}`
({forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`), and so
does a Floer cylinder whose ends converge to loops in $`\{r \le R\}`, such as $`1`-periodic orbits
of the Hamiltonians at its ends
({forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`).
This is the a priori bound which confines the Floer and continuation cylinders of Hamiltonians
linear at infinity to the compact set $`\{r \le R\}`, the input needed before compactness for Floer
cylinders can be applied in the construction of symplectic homology.

On $`\{r > R\}` the Hamiltonian vector field of $`K_w` is $`a(w) X_r`
({name}`TauCeti.IsLiouvilleCompletion.hamiltonianVectorField_eq_smul_of_eventuallyEq`), with
$`\alpha(X_r) = -r`
({name}`TauCeti.IsLiouvilleCompletion.apply_hamiltonianVectorField_liouvilleRadialCoordinate`) and
$`\iota_{X_r} d\alpha = \iota_{X_r} \omega = dr`. So the bound is the maximum principle
{name}`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`, by which
$`\Delta(r \circ u) = \omega(\partial_s u, J \partial_s u) + \partial_s a \, r(u) \ge 0` there.

The monotonicity of the slope is where the direction of continuation maps enters: where the slope
decreases in $`s`, the term $`\partial_s a \, r(u)` is negative and $`r \circ u` need not be
subharmonic, so continuation cylinders are only confined to a compact set when they go from a
smaller slope to a larger one.

The Hamiltonian need not be linear in $`r`. If $`K_w = \varphi \circ r + b(w)` on $`\{r > R\}` for a
single $`C^2` profile $`\varphi`, for instance one that bends from a small slope near $`\partial W`
to a steeper one, a Floer cylinder whose ends lie in $`\{r \le R\}` lies in $`\{r \le R\}`
({forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`),
and so does one whose ends converge to loops in $`\{r \le R\}`
({forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp`).
Here the slope along the cylinder is $`\varphi'(r \circ u)`, whose variation
$`\varphi''(r \circ u) \partial_s(r \circ u)` has no sign, so $`r \circ u` is not subharmonic. It is
a subsolution of $`\Delta + V\cdot\nabla` for the drift $`V = -\varphi''(r \circ u) r(u)` in the
direction of $`s`, to which the weak maximum principle still applies (in the namespace
TauCeti.Pseudoholomorphic,
{name (full := TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends)}`comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends`).
With $`R = 1` such cylinders lie in $`W` itself, whatever $`\varphi` does outside $`W`.

## Main results

* {forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`: a Floer
  cylinder of Hamiltonians linear at infinity, with slope nondecreasing in $`s`, whose ends lie in
  $`\{r \le R\}`, lies in $`\{r \le R\}`.
* {forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`:
  the same for a Floer cylinder whose ends converge to loops in $`\{r \le R\}`.
* {forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`,
  {forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp`:
  the same two statements for Hamiltonians $`\varphi \circ r + b(w)` with an arbitrary $`C^2`
  profile $`\varphi`.
* {forward}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul`:
  the common core, for any Hamiltonians whose vector fields on $`\{r > R\}` along the cylinder are
  multiples $`c(w) X_r` with $`k \partial_s(r \circ u) \le \partial_s c` for a $`k` bounded on
  bands.

## References

* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (the maximum principle for Floer cylinders of Hamiltonians linear at infinity).
-/

public section

open Set Complex Filter
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M} {K : ℂ → M → ℝ} {a b : ℂ → ℝ}

/-- *No escape for Floer cylinders whose Hamiltonian vector fields are radial.* Let $`r` be the
radial coordinate of a completion of the Liouville domain {lean}`W`, let $`R \ge 1`, and let $`J_w`
be a family of almost complex structures which on $`\{r > R\}` are of contact type,
$`dr \circ J_w = -\alpha`, and tamed by {lean}`ω`. Let $`u : \mathbb{C} \to M` be periodic of period
{name}`I`, a cylinder, with $`r \circ u` continuous, and suppose that at the points $`w` which it
maps into $`\{r > R\}`, {lean}`u` is $`C^2` and solves the Floer equation
$`\partial_t u = J_w(u) \partial_s u + X_{K_w}(u)`, where $`X_{K_w}(u w) = c(w) X_r(u w)` for a
slope {lean}`c` differentiable at $`w` whose variation in $`s` is bounded below,
$`k(w) \partial_s(r \circ u)(w) \le \partial_s c(w)`, by a function {lean}`k` bounded on each band
$`|\mathfrak{R} w| \le S`. If {lean}`u` maps the two ends $`|\mathfrak{R} z| \ge T` of the cylinder
into $`\{r \le R\}`, then it maps the whole cylinder into $`\{r \le R\}`.

This covers Hamiltonians $`K_w = \varphi_w \circ r + b(w)` whose profile depends on $`w`, with
$`c(w) = \varphi_w'(r(u w))` and $`k(w) = \varphi_w''(r(u w))`, provided
$`\partial_s \varphi_w' \ge 0` (continuation from smaller to larger slopes) and $`\varphi_w''` is
bounded along {lean}`u` on each band. -/
theorem liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ}
    (hR : 1 ≤ R) {c k : ℂ → ℝ}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hX : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ω.hamiltonianVectorField (K z) (u z) =
      c z • ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) (u z))
    (hc : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ c z)
    (hk : ∀ S : ℝ, ∃ β : ℝ, ∀ z : ℂ, |z.re| ≤ S → R < liouvilleRadialCoordinate Z W (u z) →
      |k z| ≤ β)
    (hcs : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      k z * fderiv ℝ (liouvilleRadialCoordinate Z W ∘ u) z 1 ≤ fderiv ℝ c z 1)
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  have hW (x : M) (hx : R < r x) : x ∉ W := h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hx
  refine Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends
    (zero_le_one.trans hR) hper hf hu (fun w hw ↦ (hF w hw).trans (by rw [hX w hw])) hc hk hcs
    (fun x hx ↦ (h.contMDiffAt_liouvilleRadialCoordinate hZ (hW x hx)).of_le (by simp))
    (fun x _ ↦ ((isSmoothForm_def _ _).1 α.isSmoothForm x).of_le (by simp)) hJ
    (fun x hx ↦ h.apply_hamiltonianVectorField_liouvilleRadialCoordinate hZ (hW x hx))
    (fun x _ v ↦ ?_) (fun w x hx v ↦ ?_) hends z
  · -- `ι_{X_r} dα = ι_{X_r} ω = dr`.
    rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      h.isNondegenerate.eval₂_hamiltonianVectorField]
  · rw [h.mextDeriv_eq]
    simpa only [SmoothBundleForm.eval₂_apply] using htame w x hx v

/-- *No escape for Floer cylinders of Hamiltonians linear at infinity.* Let $`r` be the radial
coordinate of a completion of the Liouville domain {lean}`W`, let $`R \ge 1`, and let $`K_w` be a
family of Hamiltonians depending on the point $`w` of the cylinder, linear at infinity in the sense
that $`K_w = a(w) r + b(w)` on $`\{r > R\}`. Let $`J_w` be a family of almost complex structures
which on $`\{r > R\}` are of contact type, $`dr \circ J_w = -\alpha`, and tamed by {lean}`ω`.

Let $`u : \mathbb{C} \to M` be periodic of period {name}`I`, a cylinder, with $`r \circ u`
continuous. Suppose that at the points $`w` which it maps into $`\{r > R\}`, {lean}`u` is $`C^2` and
solves the Floer equation $`\partial_t u = J_w(u) \partial_s u + X_{K_w}(u)`, and the slope
{lean}`a` is differentiable at $`w` and nondecreasing in $`s`, $`\partial_s a(w) \ge 0`. If
{lean}`u` maps the two ends $`|\mathfrak{R} z| \ge T` of the cylinder into $`\{r \le R\}`, then it
maps the whole cylinder into $`\{r \le R\}`. -/
theorem liouvilleRadialCoordinate_le_of_le_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ} (hR : 1 ≤ R)
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  -- On `{r > R}` the Hamiltonian vector field of `K_w` is `a(w) X_r`.
  have hX (w : ℂ) (hw : R < r (u w)) :
      ω.hamiltonianVectorField (K w) (u w) = a w • ω.hamiltonianVectorField r (u w) := by
    rw [h.hamiltonianVectorField_eq_smul_of_lt hZ hR (φ := fun ρ ↦ a w * ρ + b w) (hK w) hw
      (by fun_prop)]
    congr 1
    exact (((hasDerivAt_id _).const_mul (a w)).add_const (b w)).deriv.trans (mul_one _)
  exact liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul (k := 0) h hZ hR hJ htame
    hper hf hu hF hX ha (fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩) (fun w hw ↦ by simpa using has w hw)
    hends z

/-- If, as $`s \to -\infty` and $`s \to +\infty`, the loops $`t \mapsto u(s + i t)` of a cylinder
converge, jointly in $`s` and $`t \in [0, 1]`, to loops {lean}`p` and {lean}`q` lying in
$`\{r \le R\}`, then for every $`R' > R` the two ends $`|\mathfrak{R} w| \ge T` of the cylinder lie
in $`\{r \le R'\}` for some $`T`. -/
private theorem exists_le_cylinder_ends_of_tendsto (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R R' : ℝ} (hR' : R < R') {p q : ℝ → M}
    (hper : Function.Periodic u Complex.I)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) :
    ∃ T : ℝ, ∀ w : ℂ, T ≤ |w.re| → liouvilleRadialCoordinate Z W (u w) ≤ R' := by
  -- On long enough ends the strip `ℝ × [0, 1]` lies in the open set `{r < R'}`.
  obtain ⟨T, hT⟩ := exists_forall_mem_of_tendsto_strip_ends
    (U := {x | liouvilleRadialCoordinate Z W x < R'})
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const)
    (fun t ht ↦ (hp t ht).trans_lt hR') (fun t ht ↦ (hq t ht).trans_lt hR') hup huq
  -- By periodicity the bound on the ends of the strip holds on the whole ends.
  refine ⟨T, fun w hw ↦ ?_⟩
  obtain ⟨w', hre, him, hw'⟩ := hper.exists_re_eq_and_im_mem_Ico_and_apply_eq w
  rw [← hw']
  exact (hT w' (hre ▸ hw) him.1 him.2.le).le

/-- *No escape for Floer cylinders whose ends converge to loops in $`\{r \le R\}`.* Under the
hypotheses of
{name}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`, suppose
instead that as $`s \to -\infty` and $`s \to +\infty` the loops $`t \mapsto u(s + i t)` converge,
jointly in $`s` and $`t \in [0, 1]`, to loops {lean}`p` and {lean}`q` lying in $`\{r \le R\}`, such
as $`1`-periodic orbits of the Hamiltonians at the two ends. Then {lean}`u` maps the whole cylinder
into $`\{r \le R\}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → M}
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hends⟩ := exists_le_cylinder_ends_of_tendsto h hZ hR' hper hp hq hup huq
  have hgt (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      R < liouvilleRadialCoordinate Z W x := hR'.trans hx
  exact liouvilleRadialCoordinate_le_of_le_cylinder_ends h hZ (hR.trans hR'.le)
    (fun w x hx ↦ hK w x (hgt x hx)) (fun w x hx ↦ hJ w x (hgt x hx))
    (fun w x hx ↦ htame w x (hgt x hx)) hper hf (fun w hw ↦ hu w (hgt _ hw))
    (fun w hw ↦ hF w (hgt _ hw)) (fun w hw ↦ ha w (hgt _ hw)) (fun w hw ↦ has w (hgt _ hw))
    hends z

/-- *No escape for Floer cylinders of radial Hamiltonians.* Let $`r` be the radial coordinate of a
completion of the Liouville domain {lean}`W`, let $`R \ge 1`, and let $`K_w` be a family of
Hamiltonians which on $`\{r > R\}` are, up to a constant depending on the point $`w` of the
cylinder, one $`C^2` function of the radial coordinate: $`K_w = \varphi \circ r + b(w)`. Here
$`\varphi : \mathbb{R} \to \mathbb{R}` is any $`C^2` function (only its values on $`(R, \infty)`
enter {lean}`K`); it need not be linear, monotone, convex or concave. Let $`J_w` be a family of
almost complex structures which on $`\{r > R\}` are of contact type, $`dr \circ J_w = -\alpha`, and
tamed by {lean}`ω`.

Let $`u : \mathbb{C} \to M` be periodic of period {name}`I`, a cylinder, with $`r \circ u`
continuous. Suppose that at the points $`w` which it maps into $`\{r > R\}`, {lean}`u` is $`C^2` and
solves the Floer equation $`\partial_t u = J_w(u) \partial_s u + X_{K_w}(u)`. If {lean}`u` maps the
two ends $`|\mathfrak{R} z| \ge T` of the cylinder into $`\{r \le R\}`, then it maps the whole
cylinder into $`\{r \le R\}`. For $`R = 1` the cylinder lies in {lean}`W`. -/
theorem liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ}
    (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = φ (liouvilleRadialCoordinate Z W x) + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  -- On `{r > R}` the Hamiltonian vector field of `K_w` is `φ'(r) X_r`.
  have hX (w : ℂ) (hw : R < r (u w)) : ω.hamiltonianVectorField (K w) (u w) =
      (deriv φ ∘ r ∘ u) w • ω.hamiltonianVectorField r (u w) := by
    simpa only [Function.comp_apply, deriv_add_const] using
      h.hamiltonianVectorField_eq_smul_of_lt hZ hR (φ := fun ρ ↦ φ ρ + b w) (hK w) hw
        ((hφ.differentiable (by norm_num) _).add_const _)
  -- So the slope along `u` is `φ' ∘ r ∘ u`, whose variation in `s` is `φ''(r ∘ u) ∂ₛ(r ∘ u)`.
  have hc (w : ℂ) (hw : R < r (u w)) :
      HasFDerivAt (deriv φ ∘ r ∘ u) (deriv (deriv φ) (r (u w)) • fderiv ℝ (r ∘ u) w) w := by
    have hfd : DifferentiableAt ℝ (r ∘ u) w := (contMDiffAt_iff_contDiffAt.1
      (((h.contMDiffAt_liouvilleRadialCoordinate hZ
        (h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hw)).of_le (by simp)).comp
          w (hu w hw))).differentiableAt (n := 2) two_ne_zero
    exact ((hφ'.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt w hfd.hasFDerivAt
  -- The drift coefficient `φ'' ∘ r ∘ u` is continuous and periodic, so bounded on every band.
  have hkper : Function.Periodic (deriv (deriv φ) ∘ r ∘ u) Complex.I := fun w ↦ by
    simp [hper w]
  refine liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul
    (k := deriv (deriv φ) ∘ r ∘ u) h hZ hR hJ htame hper hf hu hF hX
    (fun w hw ↦ (hc w hw).differentiableAt) (fun S ↦ ?_)
    (fun w hw ↦ by rw [(hc w hw).fderiv]; simp [r]) hends z
  obtain ⟨β, hβ⟩ := hkper.exists_bound_of_continuousOn_reProdIm_univ isCompact_Icc
    ((hφ'.continuous_deriv le_rfl).comp hf).continuousOn
  exact ⟨β, fun w hw _ ↦ by simpa using hβ w ⟨abs_le.1 hw, mem_univ _⟩⟩

/-- *No escape for Floer cylinders of radial Hamiltonians whose ends converge to loops in
$`\{r \le R\}`.* Under the hypotheses of
{name}`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`,
suppose instead that as $`s \to -\infty` and $`s \to +\infty` the loops $`t \mapsto u(s + i t)`
converge, jointly in $`s` and $`t \in [0, 1]`, to loops {lean}`p` and {lean}`q` lying in
$`\{r \le R\}`, such as $`1`-periodic orbits of the Hamiltonian. Then {lean}`u` maps the whole
cylinder into $`\{r \le R\}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p q : ℝ → M}
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = φ (liouvilleRadialCoordinate Z W x) + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hends⟩ := exists_le_cylinder_ends_of_tendsto h hZ hR' hper hp hq hup huq
  have hgt (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      R < liouvilleRadialCoordinate Z W x := hR'.trans hx
  exact liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp h hZ (hR.trans hR'.le) hφ
    (fun w x hx ↦ hK w x (hgt x hx)) (fun w x hx ↦ hJ w x (hgt x hx))
    (fun w x hx ↦ htame w x (hgt x hx)) hper hf (fun w hw ↦ hu w (hgt _ hw))
    (fun w hw ↦ hF w (hgt _ hw)) hends z

end IsLiouvilleCompletion

end TauCeti
