/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.SmallHamiltonian
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import TauCeti.Geometry.Symplectic.Hamiltonian.Transport
import TauCeti.Geometry.Symplectic.Standard.L2
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer strips of a small Hamiltonian on the zero section are gradient lines

Let $`V` be a finite-dimensional real inner product space and consider the cotangent model
$`V \times V` with its standard symplectic form $`\omega_0 = \Sigma dq_i \land dp_i` and complex
structure $`J(q, p) = (-p, q)`. For a function $`h : V \to \mathbb{R}` put $`H(q, p) = h(q)`. A
Floer strip of $`H` with boundary on the zero section $`p = 0` is a map $`u` of the strip
$`\mathbb{R} \times [0, 1]` solving $`\partial s u + J (\partial t u - X_H(u)) = 0` with $`u(s, 0)`
and $`u(s, 1)` on the zero section. These are the strips counted by the Floer differential of the
zero section and its image under the time-one flow of $`X_H`, the graph of $`-dh`.

This file shows that when $`h` is $`C^3`-small relative to the derivative of the strip, every such
strip is a reparametrized Morse trajectory of $`h`. Let $`h` be $`C^3` with Hessian and third
derivative bounded by $`\|d\nabla h\| \le a < \pi` and $`\|d^2\nabla h\| \le c`, and let $`u` be
$`C^3` with $`\|du\| \le M` for the Euclidean norm of $`V \times V`, where $`c M < 2 (\pi - a)^2`.
Then:

* $`u` does not depend on $`t`, $`u(s, t) = u(s, 0)`
  ({forward}`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`);
* its position $`q(s)`, the first component of $`u(s, 0)`, is an upward gradient line of $`h`,
  $`q' = \nabla h(q)`
  ({forward}`TauCeti.hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`);
* for the negative gradient flow $`\varphi` of $`h`, $`u(s, t) = (\varphi_{-s}(q_0), 0)` with
  $`q_0` the first component of $`u(0, 0)`
  ({forward}`TauCeti.eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv`);
* $`u` converges to $`(x, 0)` as $`s \to -\infty` and to $`(y, 0)` as $`s \to +\infty` exactly when
  $`q_0` lies in the stable set of $`x` and the unstable set of $`y` for $`\varphi`
  ({forward}`TauCeti.tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet_of_snd_eq_zero`).

Conversely every map $`(s, t) \mapsto (\varphi_{-s}(q_0), 0)` solves the Floer equation with
boundary on the zero section
({name}`TauCeti.isComplexLinearMap_perturbedFDeriv_comp_fst_and_snd_eq_zero_iff`). So the $`C^3`
Floer strips of $`H` on the zero section with derivative at most $`M` are exactly the maps
$`(s, t) \mapsto (\varphi_{-s}(q_0), 0)` that are $`C^3` and have Euclidean derivative at most $`M`
on the strip, and those running from $`x` to $`y` are parametrized by $`W^s(x) \cap W^u(y)`. For
$`\varepsilon h` the bounds $`a` and $`c` are multiplied by $`|\varepsilon|`, so for a fixed $`M`
the smallness conditions hold once $`\varepsilon` is small enough.

The analytic statement is
{name}`TauCeti.SymplecticForm.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic`,
for a symplectic vector space whose inner product is $`\omega(\cdot, J \cdot)`. The product
$`V \times V` carries the supremum norm, so that statement is applied on the Euclidean product
{forward_lean}`WithLp 2 (V × V)`, to which $`\omega_0`, $`J` and $`H` are transported along the
identity map. There $`\omega_0(\cdot, J \cdot)` is the inner product, the zero section is isotropic,
and the gradient $`(\nabla h(q), 0)` of $`H` is tangent to it. The Hamiltonian vector field
$`X_H(q, p) = (0, -\nabla h(q))` has derivatives bounded by those of $`\nabla h`.

## References

* A. Floer, _Witten's complex and infinite dimensional Morse theory_, J. Differential Geom.
  *30* (1989), 207–221.
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 10.
-/

public section

open Real Set Filter Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The Euclidean cotangent model -/

/-- The identity map from $`V \times V` to the Euclidean product {lean}`WithLp 2 (V × V)`. -/
private noncomputable abbrev toL2 : (V × V) ≃L[ℝ] WithLp 2 (V × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm

omit [FiniteDimensional ℝ V] in
private theorem isSymplectomorphism_toL2 :
    IsSymplectomorphism stdSymplecticForm stdSymplecticFormL2 (toL2 (V := V)).toLinearEquiv :=
  isSymplectomorphism_iff_transport_eq.mpr stdSymplecticFormL2_eq_transport.symm

/-- The Hamiltonian vector field of a Hamiltonian on $`V \times V`, transported to the Euclidean
product. -/
private theorem hamiltonianVectorField_ωL2 (K : V × V → ℝ) (x : V × V) :
    stdSymplecticFormL2.hamiltonianVectorField (fun y ↦ K (WithLp.ofLp y)) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (stdSymplecticForm.hamiltonianVectorField K x) := by
  simpa [Function.comp_def] using (isSymplectomorphism_toL2.map_hamiltonianVectorField K x).symm

/-- The Hamiltonian vector field of $`H(q, p) = h(q)` on the Euclidean product is
$`(0, -\nabla h(q))`. -/
private theorem hamiltonianVectorField_ωL2_fst (h : V → ℝ) :
    stdSymplecticFormL2.hamiltonianVectorField (fun y : WithLp 2 (V × V) ↦ h y.fst) =
      fun y ↦ WithLp.toLp 2 (0, -∇ h y.fst) := by
  funext y
  rw [← WithLp.toLp_ofLp (p := 2) y]
  exact (hamiltonianVectorField_ωL2 (fun y ↦ h y.1) _).trans
    (congrArg _ stdSymplecticForm_hamiltonianVectorField_comp_fst)

/-- The Floer equation of a map to $`V \times V` is the Floer equation of the transported map to the
Euclidean product. -/
private theorem isComplexLinearMap_perturbedFDeriv_ωL2_iff (Ks Kt : ℝ × ℝ → V × V → ℝ)
    (u : ℝ × ℝ → V × V) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.productL2 V)
        (stdSymplecticFormL2.perturbedFDeriv (fun w y ↦ Ks w (WithLp.ofLp y))
          (fun w y ↦ Kt w (WithLp.ofLp y)) (fun w ↦ WithLp.toLp 2 (u w)) z :
            ℝ × ℝ →ₗ[ℝ] WithLp 2 (V × V)) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        (stdSymplecticForm.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V × V) := by
  rw [AlmostComplexStructure.productL2_eq_transport]
  -- `K ∘ toL2.symm` is `K ∘ WithLp.ofLp`, by definition.
  exact isSymplectomorphism_toL2.isComplexLinearMap_perturbedFDeriv_comp_iff _ Ks Kt u z

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem toLp_zero_neg (x : V) : WithLp.toLp 2 ((0 : V), -x) = -WithLp.toLp 2 (0, x) := by
  rw [← WithLp.toLp_neg, Prod.neg_mk, neg_zero]

/-- The first two derivatives of the Hamiltonian vector field of $`H(q, p) = h(q)` on the Euclidean
product: $`dX_H(y) v = (0, -d\nabla h(q) v_q)` and $`d^2X_H(y) v w = (0, -d^2\nabla h(q) v_q w_q)`.
-/
private theorem fderiv_hamiltonianVectorField_ωL2_fst_apply {h : V → ℝ} (hh : ContDiff ℝ 3 h)
    (y v w : WithLp 2 (V × V)) :
    fderiv ℝ (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst) y v =
        WithLp.toLp 2 (0, -fderiv ℝ (∇ h) y.fst v.fst) ∧
      fderiv ℝ (fderiv ℝ
          (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) y v w =
        WithLp.toLp 2 (0, -fderiv ℝ (fderiv ℝ (∇ h)) y.fst v.fst w.fst) := by
  have hg : ContDiff ℝ 2 (∇ h) := hh.gradient_right (by norm_num)
  -- Shortcut instances: the norm on bilinear maps of `WithLp 2 (V × V)` is not found otherwise.
  let : NormedAddCommGroup (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  let : NormedSpace ℝ (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  -- `X_H = ι ∘ ∇h ∘ π` for the linear maps `π = fst` and `ι = -inr`.
  set π' : WithLp 2 (V × V) →L[ℝ] V := WithLp.fstL 2 ℝ V V
  set ι : V →L[ℝ] WithLp 2 (V × V) :=
    (toL2 (V := V) : (V × V) →L[ℝ] WithLp 2 (V × V)).comp
      ((ContinuousLinearMap.inr ℝ V V).comp (-ContinuousLinearMap.id ℝ V))
  have hX : stdSymplecticFormL2.hamiltonianVectorField (fun y : WithLp 2 (V × V) ↦ h y.fst) =
      fun y ↦ ι (∇ h (π' y)) := by
    rw [hamiltonianVectorField_ωL2_fst]
    funext y
    simp [ι, π', toLp_zero_neg]
  -- The derivative of `κ ∘ f ∘ π` is `κ ∘ df ∘ π`.
  have hcomp : ∀ {A B : Type _} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] (κ : A →L[ℝ] B) {f : V → A}, Differentiable ℝ f →
      fderiv ℝ (fun y ↦ κ (f (π' y))) = fun y ↦ (κ.comp (fderiv ℝ f (π' y))).comp π' := by
    intro A B _ _ _ _ κ f hf
    funext y
    exact (κ.hasFDerivAt.comp y ((hf (π' y)).hasFDerivAt.comp y π'.hasFDerivAt)).fderiv
  -- So `dX_H = Φ ∘ d∇h ∘ π` for the linear map `Φ A = ι ∘ A ∘ π`.
  set Φ : (V →L[ℝ] V) →L[ℝ] (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) :=
    (ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) V (WithLp 2 (V × V)) ι).comp
      ((ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) V V).flip π')
  have hdX : fderiv ℝ (fun y ↦ ι (∇ h (π' y))) = fun y ↦ Φ (fderiv ℝ (∇ h) (π' y)) :=
    hcomp ι (hg.differentiable (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [hX, hdX]
    simp [Φ, ι, π', toLp_zero_neg]
  · rw [hX, hdX, hcomp Φ ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))]
    simp [Φ, ι, π', toLp_zero_neg]

/-- The first derivative of the Hamiltonian vector field of $`H(q, p) = h(q)` on the Euclidean
product is bounded by that of $`\nabla h`. -/
private theorem norm_fderiv_hamiltonianVectorField_ωL2_fst_le {h : V → ℝ} (hh : ContDiff ℝ 3 h)
    (y : WithLp 2 (V × V)) :
    ‖fderiv ℝ (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst) y‖ ≤
      ‖fderiv ℝ (∇ h) y.fst‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [(fderiv_hamiltonianVectorField_ωL2_fst_apply hh y v v).1, WithLp.norm_toLp_snd, norm_neg]
    exact ((fderiv ℝ (∇ h) y.fst).le_opNorm v.fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (x := v)) (norm_nonneg _))

/-- The second derivative of the Hamiltonian vector field of $`H(q, p) = h(q)` on the Euclidean
product is bounded by that of $`\nabla h`. -/
private theorem norm_fderiv_fderiv_hamiltonianVectorField_ωL2_fst_apply_le {h : V → ℝ}
    (hh : ContDiff ℝ 3 h) (y v w : WithLp 2 (V × V)) :
    ‖fderiv ℝ (fderiv ℝ
        (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) y v w‖ ≤
      ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v‖ * ‖w‖ := by
  rw [(fderiv_hamiltonianVectorField_ωL2_fst_apply hh y v w).2, WithLp.norm_toLp_snd, norm_neg]
  calc ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst v.fst w.fst‖
      ≤ ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v.fst‖ * ‖w.fst‖ :=
        (fderiv ℝ (fderiv ℝ (∇ h)) y.fst).le_opNorm₂ v.fst w.fst
    _ ≤ ‖fderiv ℝ (fderiv ℝ (∇ h)) y.fst‖ * ‖v‖ * ‖w‖ := by
        gcongr
        · exact WithLp.norm_fst_le (x := v)
        · exact WithLp.norm_fst_le (x := w)

/-! ### Small strips on the zero section -/

variable {h : V → ℝ} {u : ℝ × ℝ → V × V} {a c M : ℝ}

/-- The hypotheses of the strip theorem, transported to the Euclidean product: the
time-independence and the gradient equation of the transported strip. -/
private theorem eqOn_and_hasDerivAt_toLp (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn (fun w ↦ WithLp.toLp 2 (u w)) (fun z ↦ WithLp.toLp 2 (u (z.1, 0)))
        {z | z.2 ∈ Icc (0 : ℝ) 1} ∧
      ∀ s, HasDerivAt (fun s ↦ WithLp.toLp 2 (u (s, 0)))
        (WithLp.toLp 2 (∇ h (u (s, 0)).1, 0)) s := by
  have hH : ContDiff ℝ 3 (fun y : WithLp 2 (V × V) ↦ h y.fst) :=
    hh.comp (WithLp.fstL 2 ℝ V V).contDiff
  have hu' : ContDiff ℝ 3 (fun w ↦ WithLp.toLp 2 (u w)) := WithLp.contDiff_toLp.comp hu
  have hHL : ∀ x ∈ zeroSectionL2 V, ∇ (fun y : WithLp 2 (V × V) ↦ h y.fst) x ∈ zeroSectionL2 V :=
    fun x _ ↦ by simp [gradient_comp_fst]
  have ha' : ∀ x,
      ‖fderiv ℝ (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)
        x‖ ≤ a :=
    fun x ↦ (norm_fderiv_hamiltonianVectorField_ωL2_fst_le hh x).trans (ha _)
  -- Shortcut instances: the norm on bilinear maps of `WithLp 2 (V × V)` is not found otherwise.
  let : NormedAddCommGroup (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  let : NormedSpace ℝ (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) := inferInstance
  have hc0 : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg _).trans (hc 0)
  have hc' : ∀ x, ‖fderiv ℝ (fderiv ℝ
      (stdSymplecticFormL2.hamiltonianVectorField fun y : WithLp 2 (V × V) ↦ h y.fst)) x‖ ≤ c :=
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hc0 fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        (norm_fderiv_fderiv_hamiltonianVectorField_ωL2_fst_apply_le hh x v w).trans
          (by gcongr; exact hc _)
  have hfl' : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.productL2 V)
        (stdSymplecticFormL2.perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.fst)
          (fun w ↦ WithLp.toLp 2 (u w)) z : ℝ × ℝ →ₗ[ℝ] WithLp 2 (V × V)) :=
    fun z hz ↦ (isComplexLinearMap_perturbedFDeriv_ωL2_iff (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u
      z).mpr (hfl z hz)
  have hb0 : ∀ s, WithLp.toLp 2 (u (s, 0)) ∈ zeroSectionL2 V := fun s ↦ by
    simpa using hu0 s
  have hb1 : ∀ s, WithLp.toLp 2 (u (s, 1)) ∈ zeroSectionL2 V := fun s ↦ by
    simpa using hu1 s
  refine ⟨eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic
    stdSymplecticFormL2_apply_productL2 isIsotropic_zeroSectionL2 hH hHL ha' hc' haπ hcM hu' hb0
    hb1 hfl' hM, fun s ↦ ?_⟩
  have hd := hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_isIsotropic
    stdSymplecticFormL2_apply_productL2 isIsotropic_zeroSectionL2 hH hHL ha' hc' haπ hcM hu' hb0
    hb1 hfl' hM s
  rwa [gradient_comp_fst] at hd

/-- *Small Floer strips on the zero section are time-independent.* Let $`h : V \to \mathbb{R}` be
$`C^3` with $`\|d\nabla h\| \le a < \pi` and $`\|d^2\nabla h\| \le c`, and put $`H(q, p) = h(q)` on
the cotangent model $`V \times V`. Let {lean}`u` be a $`C^3` map which on the strip
$`\mathbb{R} \times [0, 1]` solves the Floer equation
$`\partial s u + J (\partial t u - X_H(u)) = 0`, with boundary values $`u(s, 0)` and $`u(s, 1)` on
the zero section and with derivative bounded by {lean}`M` for the Euclidean norm of $`V \times V`.
If $`c M < 2 (\pi - a)^2`, then $`u(s, t) = u(s, 0)` on the strip. -/
theorem eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn u (fun z ↦ u (z.1, 0)) {z | z.2 ∈ Icc (0 : ℝ) 1} := fun _ hz ↦
  congrArg WithLp.ofLp ((eqOn_and_hasDerivAt_toLp hh ha hc haπ hcM hu hu0 hu1 hfl hM).1 hz)

/-- *Small Floer strips on the zero section are gradient lines.* Under the hypotheses of
{name}`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`, the position
$`q(s) = \operatorname{fst}(u(s, 0))` of the strip is an upward gradient line of {lean}`h`,
$`q' = \nabla h(q)`. -/
theorem hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero
    (hh : ContDiff ℝ 3 h) (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a)
    (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c) (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2)
    (hu : ContDiff ℝ 3 u) (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M)
    (s : ℝ) :
    HasDerivAt (fun s ↦ (u (s, 0)).1) (∇ h (u (s, 0)).1) s := by
  have hd := (eqOn_and_hasDerivAt_toLp hh ha hc haπ hcM hu hu0 hu1 hfl hM).2 s
  simpa [Function.comp_def] using (WithLp.fstL 2 ℝ V V).hasFDerivAt.comp_hasDerivAt s hd

/-- *Small Floer strips on the zero section are Morse trajectories.* Under the hypotheses of
{name}`TauCeti.eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero`, let $`\varphi`
be the negative gradient flow of {lean}`h`. Then $`u(s, t) = (\varphi_{-s}(q_0), 0)` on the strip,
where $`q_0` is the position of $`u(0, 0)`. The Lipschitz bound {lean}`hf` only serves to define
$`\varphi`. -/
theorem eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv {K : ℝ≥0}
    (hf : LipschitzWith K (∇ h)) (hh : ContDiff ℝ 3 h) (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a)
    (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c) (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2)
    (hu : ContDiff ℝ 3 u) (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M) :
    EqOn u (fun z ↦ (negativeGradientFlow h hf (-z.1) (u (0, 0)).1, 0))
      {z | z.2 ∈ Icc (0 : ℝ) 1} := by
  -- The boundary curve `γ(s) = u(s, 0)` is a time-independent Floer strip on the zero section.
  have hd : ∀ s, HasDerivAt (fun s ↦ u (s, 0)) (∇ h (u (s, 0)).1, 0) s := fun s ↦ by
    have hq := hasDerivAt_gradient_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero hh ha hc
      haπ hcM hu hu0 hu1 hfl hM s
    have hp : HasDerivAt (fun s ↦ (u (s, 0)).2) 0 s := by
      simpa [hu0] using hasDerivAt_const s (0 : V)
    exact hq.prodMk hp
  have hγ := (isComplexLinearMap_perturbedFDeriv_comp_fst_and_snd_eq_zero_iff hf).mp
    ⟨fun s ↦ (hd s).differentiableAt,
      fun z ↦ (isComplexLinearMap_perturbedFDeriv_comp_fst_iff_hasDerivAt
        (hd z.1).differentiableAt).mpr (hd z.1), hu0⟩
  intro z hz
  rw [eqOn_comp_fst_of_isComplexLinearMap_perturbedFDeriv_of_snd_eq_zero hh ha hc haπ hcM hu hu0
    hu1 hfl hM hz]
  exact hγ z.1

/-- *The ends of a small Floer strip on the zero section.* Under the hypotheses of
{name}`TauCeti.eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv`, for every
$`t \in [0, 1]` the strip converges to $`(x, 0)` as $`s \to -\infty` and to $`(y, 0)` as
$`s \to +\infty` exactly when the position $`q_0` of $`u(0, 0)` lies in the stable set of {lean}`x`
and in the unstable set of {lean}`y` for the negative gradient flow of {lean}`h`. -/
theorem tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet_of_snd_eq_zero
    {K : ℝ≥0} (hf : LipschitzWith K (∇ h)) (hh : ContDiff ℝ 3 h)
    (ha : ∀ q, ‖fderiv ℝ (∇ h) q‖ ≤ a) (hc : ∀ q, ‖fderiv ℝ (fderiv ℝ (∇ h)) q‖ ≤ c)
    (haπ : a < π) (hcM : c * M < 2 * (π - a) ^ 2) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ s, (u (s, 0)).2 = 0) (hu1 : ∀ s, (u (s, 1)).2 = 0)
    (hfl : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product V)
        ((stdSymplecticForm (V := V)).perturbedFDeriv (fun _ _ ↦ 0) (fun _ y ↦ h y.1) u z :
          ℝ × ℝ →ₗ[ℝ] V × V))
    (hM : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (u w)) z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : V) :
    (Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x, 0)) ∧ Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (y, 0))) ↔
      (u (0, 0)).1 ∈ Flow.stableSet (negativeGradientFlow h hf) x ∩
        Flow.unstableSet (negativeGradientFlow h hf) y := by
  have hu' := eqOn_negativeGradientFlow_of_isComplexLinearMap_perturbedFDeriv hf hh ha hc haπ hcM
    hu hu0 hu1 hfl hM
  set γ : ℝ → V × V := fun s ↦ (negativeGradientFlow h hf (-s) (u (0, 0)).1, 0)
  have hγu : (fun s ↦ u (s, t)) = γ := funext fun s ↦ hu' (x := (s, t)) ht
  have hγ0 : (γ 0).1 = (u (0, 0)).1 := by simp [γ]
  rw [hγu, ← hγ0]
  exact tendsto_atBot_and_tendsto_atTop_iff_mem_stableSet_inter_unstableSet hf
    (fun s ↦ by rw [hγ0]) x y

end TauCeti
