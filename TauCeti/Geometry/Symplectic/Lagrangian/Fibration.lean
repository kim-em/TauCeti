/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrangian fibrations

Let $`\sigma` be a fiberwise nondegenerate two-form on a manifold $`M`. A *Lagrangian fibration*
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration`) is a smooth submersion
$`\pi : M \to B` whose fibres are Lagrangian: at every point $`x` the vertical space $`\ker d\pi_x`,
the tangent space of the fibre through $`x`, is a Lagrangian subspace of $`(T_x M, \sigma_x)`. A
*regular Lagrangian torus fibration*
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) is moreover proper
with connected fibres. This is the global setting of the Liouville–Arnold theorem: for a symplectic
form its fibres are tori
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration`), and the torus
bundle $`T\cdot B / \Lambda` of a closed coframe is the model example
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic")}`TauCeti.CotangentBundle.LatticeQuotient.isLagrangianTorusFibration_proj`).

With the conventions $`\iota_{X_f} \sigma = df` and $`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`, the
functions pulled back from the base generate the vertical motions:

* for a Lagrangian fibration $`\dim M = 2 \dim B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.two_mul_finrank)}`IsLagrangianFibration.two_mul_finrank`);
* so a differentiable section of a Lagrangian fibration, an immersion of the base, is a Lagrangian
  map as soon as it is isotropic
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.isLagrangianMap_iff_isIsotropicMap)}`IsLagrangianFibration.isLagrangianMap_iff_isIsotropicMap`),
  that is, for a smooth section, as soon as it pulls $`\sigma` back to zero
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.isLagrangianMap_iff_mpullback_eq_zero)}`IsLagrangianFibration.isLagrangianMap_iff_mpullback_eq_zero`);
* the Hamiltonian vector field of a pulled-back function $`g \circ \pi` is vertical, tangent to the
  fibres
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.hamiltonianVectorField_comp_mem_ker_mfderiv)}`IsLagrangianFibration.hamiltonianVectorField_comp_mem_ker_mfderiv`),
  because $`d(g \circ \pi)` vanishes on $`\ker d\pi`, so $`X_{g \circ \pi}` lies in the symplectic
  complement of $`\ker d\pi`, which is $`\ker d\pi` itself;
* consequently pulled-back functions Poisson-commute
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.poissonBracket_comp_eq_zero)}`IsLagrangianFibration.poissonBracket_comp_eq_zero`):
  the coordinates of a chart of $`B`, pulled back to $`M`, form an involutive family with
  independent differentials;
* every maximal integral curve of such a vertical field stays in one fibre, so for a proper $`\pi`
  the Hamiltonian vector field of every smooth pulled-back function is complete
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.isCompleteVectorField_hamiltonianVectorField_comp)}`IsLagrangianFibration.isCompleteVectorField_hamiltonianVectorField_comp`).

* for a proper $`\pi`, the flow of $`g \circ \pi` moves a point $`x` in a way that depends only on
  the differential of $`g` at $`\pi x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq)}`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`),
  since along the fibre through $`x` its Hamiltonian vector field is determined by
  $`d(g \circ \pi) = dg_{\pi x} \circ d\pi`.

Both notions are invariant under symplectomorphisms: if a diffeomorphism $`\psi : M \to M_2` pulls
$`\sigma_2` back to $`\sigma`, then $`\pi_2 \circ \psi` is a (regular torus) Lagrangian fibration of
$`(M, \sigma)` whenever $`\pi_2` is one of $`(M_2, \sigma_2)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration.comp_diffeomorph)}`IsLagrangianFibration.comp_diffeomorph`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.comp_diffeomorph)}`IsLagrangianTorusFibration.comp_diffeomorph`).

These vertical Hamiltonian flows generate the fibrewise action of $`T\cdot B` from which the period
lattice $`\Lambda \subseteq T\cdot B` of the fibration is built; for a regular Lagrangian torus
fibration the action of $`T^*_b B` on the fibre over $`b` and its stabilizer, the period lattice
$`\Lambda_b`, are constructed in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

variable (hσ J) in
/-- A *Lagrangian fibration* is a smooth submersion $`\pi : M \to B` whose fibres are Lagrangian: at
every point the vertical space $`\ker d\pi_x` is a Lagrangian subspace of $`(T_x M, \sigma_x)`. -/
structure IsLagrangianFibration (π : M → B) : Prop where
  /-- The projection of a Lagrangian fibration is a smooth submersion. -/
  isSubmersion : Manifold.IsSubmersion I J ∞ π
  /-- The vertical spaces of a Lagrangian fibration are Lagrangian. -/
  isLagrangian_ker_mfderiv : ∀ x, (hσ.symplecticFormAt x).IsLagrangian (mfderiv I J π x).ker

variable (hσ J) in
/-- A *regular Lagrangian torus fibration* is a proper Lagrangian fibration with connected fibres.
Its fibres are then compact, connected and nonempty, and for a symplectic form each of them is a
torus
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`).
-/
structure IsLagrangianTorusFibration (π : M → B) : Prop extends IsLagrangianFibration J hσ π where
  /-- The projection of a regular Lagrangian torus fibration is proper. -/
  isProperMap : IsProperMap π
  /-- The fibres of a regular Lagrangian torus fibration are connected, in particular nonempty. -/
  isConnected_preimage_singleton : ∀ b, IsConnected (π ⁻¹' {b})

namespace IsLagrangianFibration

variable (h : hσ.IsLagrangianFibration J π)
include h

/-- The projection of a Lagrangian fibration is smooth. -/
theorem contMDiff : ContMDiff I J ∞ π :=
  h.isSubmersion.contMDiff

/-- The projection of a Lagrangian fibration is differentiable. -/
theorem mdifferentiableAt (x : M) : MDifferentiableAt I J π x :=
  h.contMDiff.contMDiffAt.mdifferentiableAt (by simp)

/-- The derivative of the projection of a Lagrangian fibration is surjective. -/
theorem surjective_mfderiv (x : M) : Surjective (mfderiv I J π x) :=
  h.isSubmersion.surjective_mfderiv (by simp) x

/-- *A Lagrangian fibration halves the dimension*: the base of a Lagrangian fibration of a
nonempty manifold has half its dimension, $`2 \dim B = \dim M`. -/
theorem two_mul_finrank [FiniteDimensional ℝ E] [Nonempty M] :
    2 * finrank ℝ F = finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hL := (h.isLagrangian_ker_mfderiv x).two_mul_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv I J π x).toLinearMap
  rw [LinearMap.range_eq_top.2 (h.surjective_mfderiv x), finrank_top] at hrn
  -- Both tangent spaces are their model spaces.
  change finrank ℝ F + finrank ℝ (mfderiv I J π x).ker = finrank ℝ E at hrn
  change 2 * finrank ℝ (mfderiv I J π x).ker = finrank ℝ E at hL
  omega

/-- The dimension of {lean}`M` is twice the number of coordinates $`\operatorname{Fin}(\dim B)` on
the base. This is {name}`two_mul_finrank`, in the form taken by the Liouville–Arnold theorem for
$`\dim B` functions.
-/
theorem two_mul_card_fin_finrank [FiniteDimensional ℝ E] [Nonempty M] :
    2 * Fintype.card (Fin (finrank ℝ F)) = finrank ℝ E := by
  rw [Fintype.card_fin, h.two_mul_finrank]

/-- *A section of a Lagrangian fibration is Lagrangian as soon as it is isotropic.* A differentiable
section {lean}`s` of the projection {lean}`π` of a Lagrangian fibration is an immersion of the base,
which has half the dimension of {lean}`M`, so its tangent images are Lagrangian as soon as they are
isotropic. -/
theorem isLagrangianMap_iff_isIsotropicMap [FiniteDimensional ℝ E] {s : B → M}
    (hs : ∀ b, π (s b) = b) (hsm : MDifferentiable J I s) :
    hσ.IsLagrangianMap J s ↔ hσ.IsIsotropicMap J s := by
  refine ⟨fun hL ↦ hL.isIsotropicMap, fun hiso ↦ isLagrangianMap_iff_forall.2 fun b ↦ ?_⟩
  have : Nonempty M := ⟨s b⟩
  -- `π` is a left inverse of `s`, so `ds` is injective.
  exact isLagrangianMap_iff_forall.1 (hiso.isLagrangianMap_of_finrank
    (fun b ↦ mfderiv_injective_of_leftInverse (h.mdifferentiableAt (s b)) (hsm b) hs)
    h.two_mul_finrank) b

/-- *A smooth section of a Lagrangian fibration is Lagrangian exactly when it pulls the
symplectic form back to zero.* -/
theorem isLagrangianMap_iff_mpullback_eq_zero [FiniteDimensional ℝ E] [IsManifold J ∞ B]
    {s : B → M} (hs : ∀ b, π (s b) = b) (hsm : ContMDiff J I ∞ s) :
    hσ.IsLagrangianMap J s ↔ SmoothForm.mpullback s hsm σ = 0 := by
  rw [h.isLagrangianMap_iff_isIsotropicMap hs (hsm.mdifferentiable (by simp)),
    isIsotropicMap_iff_mpullback_eq_zero hsm]

/-- *Hamiltonian vector fields of pulled-back functions are vertical.* If {lean}`g` is
differentiable at {lean}`π x`, the Hamiltonian vector of $`g \circ \pi` at {lean}`x` is tangent to
the fibre: it lies in $`\ker d\pi_x`.
-/
theorem hamiltonianVectorField_comp_mem_ker_mfderiv [FiniteDimensional ℝ E] {g : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) :
    σ.hamiltonianVectorField (g ∘ π) x ∈ (mfderiv I J π x).ker :=
  -- `d(g ∘ π)` vanishes on `ker dπ`, which is Lagrangian and hence coisotropic.
  hσ.hamiltonianVectorField_mem_of_forall_mvfderiv_eq_zero
    (h.isLagrangian_ker_mfderiv x).isCoisotropic fun v hv ↦ by
      have hv' : mfderiv I J π x v = 0 := LinearMap.mem_ker.1 hv
      rw [mvfderiv_comp_apply x hg (h.mdifferentiableAt x), hv', map_zero]

/-- The projection of a Lagrangian fibration kills the Hamiltonian vector field of a pulled-back
function. -/
theorem mfderiv_hamiltonianVectorField_comp_eq_zero [FiniteDimensional ℝ E] {g : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) :
    mfderiv I J π x (σ.hamiltonianVectorField (g ∘ π) x) = 0 :=
  LinearMap.mem_ker.1 (h.hamiltonianVectorField_comp_mem_ker_mfderiv hg)

/-- *Pulled-back functions Poisson-commute.* For a Lagrangian fibration {lean}`π` and functions
{lean}`g`, {lean}`k` on the base, differentiable at {lean}`π x`, the Poisson bracket
$`\{g \circ \pi, k \circ \pi\}` vanishes at {lean}`x`. -/
theorem poissonBracket_comp_eq_zero [FiniteDimensional ℝ E] {g k : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) (hk : MDifferentiableAt J 𝓘(ℝ) k (π x)) :
    σ.poissonBracket (g ∘ π) (k ∘ π) x = 0 := by
  rw [σ.poissonBracket_eq_mvfderiv, mvfderiv_comp_apply x hg (h.mdifferentiableAt x),
    h.mfderiv_hamiltonianVectorField_comp_eq_zero hk, map_zero]

/-- The components of a family $`\kappa \circ \pi` of functions pulled back from the base
Poisson-commute at {lean}`x` when {lean}`κ` is differentiable at {lean}`π x`. -/
theorem poissonBracket_comp_apply_eq_zero [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {κ : B → ι → ℝ} {x : M} (hκ : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) κ (π x)) (i j : ι) :
    σ.poissonBracket ((κ ∘ π) · i) ((κ ∘ π) · j) x = 0 :=
  h.poissonBracket_comp_eq_zero (mdifferentiableAt_pi_space.1 hκ i)
    (mdifferentiableAt_pi_space.1 hκ j)

/-- *Pulled-back functions Poisson-commute everywhere.* For $`\kappa : B \to \mathbb{R}^{\iota}`
differentiable on the base, the components of $`\kappa \circ \pi` Poisson-commute at every point of
{lean}`M`. -/
theorem poissonBracket_comp_apply_eq_zero_of_mdifferentiable [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {κ : B → ι → ℝ} (hκ : MDifferentiable J 𝓘(ℝ, ι → ℝ) κ)
    (i j : ι) (x : M) :
    σ.poissonBracket ((κ ∘ π) · i) ((κ ∘ π) · j) x = 0 :=
  h.poissonBracket_comp_apply_eq_zero (hκ (π x)) i j

/-- The Hamiltonian vector field of a $`C^2` pulled-back function $`g \circ \pi` is $`C^1`. -/
theorem contMDiff_hamiltonianVectorField_comp [FiniteDimensional ℝ E] {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    ContMDiff I I.tangent 1 (T% (σ.hamiltonianVectorField (g ∘ π))) :=
  hσ.contMDiff_hamiltonianVectorField (by simp)
    (by rw [one_add_one_eq_two]; exact hg.comp (h.contMDiff.of_le (by simp)))

/-- *Vertical Hamiltonian flows stay in their fibre.* Along the maximal integral curve through
{lean}`x` of the Hamiltonian vector field of a $`C^2` pulled-back function $`g \circ \pi`, the
projection {lean}`π` is constant. -/
theorem apply_maximalIntegralCurve_hamiltonianVectorField_comp [FiniteDimensional ℝ E]
    [T2Space M] [BoundarylessManifold I M] [IsManifold J 1 B] {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : M} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x) :
    π (maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x t) = π x := by
  have hv := h.contMDiff_hamiltonianVectorField_comp hg
  have h0 := zero_mem_maximalIntegralCurveInterval_of_mem ht
  conv_rhs => rw [← maximalIntegralCurve_zero (v := σ.hamiltonianVectorField (g ∘ π)) (x := x)]
  exact (isMIntegralCurveOn_maximalIntegralCurve hv).apply_eq_of_mfderiv_apply_eq_zero
    isOpen_maximalIntegralCurveInterval isPreconnected_maximalIntegralCurveInterval
    (fun _ _ ↦ h.mdifferentiableAt _)
    (fun _ _ ↦ h.mfderiv_hamiltonianVectorField_comp_eq_zero ((hg _).mdifferentiableAt (by simp)))
    h0 ht

/-- *Vertical Hamiltonian flows of a proper Lagrangian fibration are complete.* If the projection
{lean}`π` is proper, the Hamiltonian vector field of every $`C^2` pulled-back function
$`g \circ \pi` is complete: its integral curves stay in the compact fibres of {lean}`π`. -/
theorem isCompleteVectorField_hamiltonianVectorField_comp [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold J 1 B] (hπ : IsProperMap π) {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    IsCompleteVectorField (σ.hamiltonianVectorField (g ∘ π)) :=
  isCompleteVectorField_of_isProperMap (h.contMDiff_hamiltonianVectorField_comp hg) hπ
    fun _ _ ht ↦ h.apply_maximalIntegralCurve_hamiltonianVectorField_comp hg ht

/-- *Vertical Hamiltonian flows depend only on the differential at the base point.* Let {lean}`π` be
proper. If two $`C^2` functions {lean}`g` and {lean}`g'` on the base have the same differential at
{lean}`π x`, the Hamiltonian flows of $`g \circ \pi` and $`g' \circ \pi` move {lean}`x` alike: both
flow lines stay in the fibre through {lean}`x`, along which
$`d(g \circ \pi) = dg_{\pi x} \circ d\pi` and $`d(g' \circ \pi)` agree, so the two fields agree
there. -/
theorem flowOf_hamiltonianVectorField_comp_eq [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold J 1 B] (hπ : IsProperMap π) {g g' : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) (hg' : ContMDiff J 𝓘(ℝ) 2 g') {x : M}
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  have hc := h.isCompleteVectorField_hamiltonianVectorField_comp hπ hg
  set γ := maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x
  have hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ π)) :=
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ (h.contMDiff_hamiltonianVectorField_comp hg)
      (hc.maximalIntegralCurveInterval_eq_univ x)
  -- The flow line of `g ∘ π` through `x` is also an integral curve of `g' ∘ π`.
  have hγ' : IsMIntegralCurve γ (σ.hamiltonianVectorField (g' ∘ π)) := by
    intro s
    have hπγ : π (γ s) = π x := h.apply_maximalIntegralCurve_hamiltonianVectorField_comp hg
      (hc.mem_maximalIntegralCurveInterval x s)
    rw [← hamiltonianVectorField_comp_eq_of_mvfderiv_eq (h.mdifferentiableAt _)
      ((hg _).mdifferentiableAt (by simp)) ((hg' _).mdifferentiableAt (by simp))
      (by rw [hπγ]; exact hgg')]
    exact hγ s
  have h0 : γ 0 = x := maximalIntegralCurve_zero
  have h1 := hγ'.maximalIntegralCurve_eq (h.contMDiff_hamiltonianVectorField_comp hg') t
  rw [h0] at h1
  rw [flowOf_apply, flowOf_apply, h1]

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate} {π₂ : M₂ → B}

omit h in
/-- *Transport by symplectomorphisms.* If a diffeomorphism $`\psi : M \to M_2` pulls {lean}`σ₂` back
to {lean}`σ` and {lean}`π₂` is a Lagrangian fibration of $`(M_2, \sigma_2)`, then
$`\pi_2 \circ \psi` is a Lagrangian fibration of $`(M, \sigma)`: the differential of {lean}`ψ` is a
linear symplectomorphism carrying the vertical spaces of $`\pi_2 \circ \psi` onto those of
{lean}`π₂`. -/
theorem comp_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold J ∞ B] (h : hσ₂.IsLagrangianFibration J π₂) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    hσ.IsLagrangianFibration J (π₂ ∘ ψ) where
  isSubmersion := h.isSubmersion.comp_diffeomorph ψ (by simp)
  isLagrangian_ker_mfderiv x := by
    set e := ψ.mfderivToContinuousLinearEquiv (by simp) x
    have hcomp : mfderiv I J (π₂ ∘ ψ) x = (mfderiv I₂ J π₂ (ψ x)).comp (e : _ →L[ℝ] _) := by
      rw [Diffeomorph.mfderivToContinuousLinearEquiv_coe]
      exact mfderiv_comp x (h.mdifferentiableAt (ψ x)) (ψ.mdifferentiable (by simp) x)
    -- The vertical space of `π₂` at `ψ x` is the image under `dψ_x` of that of `π₂ ∘ ψ` at `x`.
    have hker : (mfderiv I₂ J π₂ (ψ x)).ker =
        (mfderiv I J (π₂ ∘ ψ) x).ker.map e.toLinearEquiv.toLinearMap := by
      refine (Submodule.map_comap_eq_of_surjective e.surjective _).symm.trans (congrArg _ ?_)
      rw [← LinearMap.ker_comp]
      exact congrArg (fun f : _ →L[ℝ] _ ↦ f.toLinearMap.ker) hcomp.symm
    have hL := h.isLagrangian_ker_mfderiv (ψ x)
    rwa [← hσ.symplecticFormAt_transport ψ hψ x, hker,
      SymplecticForm.isLagrangian_map_transport_iff] at hL

end Transport

end IsLagrangianFibration

namespace IsLagrangianTorusFibration

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate} {π₂ : M₂ → B}

/-- *Transport by symplectomorphisms.* If a diffeomorphism $`\psi : M \to M_2` pulls {lean}`σ₂` back
to {lean}`σ` and {lean}`π₂` is a regular Lagrangian torus fibration of $`(M_2, \sigma_2)`, then so
is $`\pi_2 \circ \psi` for $`(M, \sigma)`. -/
theorem comp_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold J ∞ B] (h : hσ₂.IsLagrangianTorusFibration J π₂) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    hσ.IsLagrangianTorusFibration J (π₂ ∘ ψ) where
  toIsLagrangianFibration := h.toIsLagrangianFibration.comp_diffeomorph ψ hψ
  isProperMap := h.isProperMap.comp ψ.toHomeomorph.isProperMap
  isConnected_preimage_singleton b := by
    rw [Set.preimage_comp, ← ψ.coe_toHomeomorph, ← ψ.toHomeomorph.image_symm]
    exact (h.isConnected_preimage_singleton b).image _ ψ.toHomeomorph.symm.continuous.continuousOn

end Transport

variable (h : hσ.IsLagrangianTorusFibration J π)
include h

/-- The fibres of a regular Lagrangian torus fibration are compact. -/
theorem isCompact_preimage_singleton (b : B) : IsCompact (π ⁻¹' {b}) :=
  h.isProperMap.isCompact_preimage isCompact_singleton

/-- The projection of a regular Lagrangian torus fibration is surjective, since its fibres are
connected, hence nonempty. -/
theorem surjective : Surjective π := fun b ↦
  (h.isConnected_preimage_singleton b).nonempty

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
