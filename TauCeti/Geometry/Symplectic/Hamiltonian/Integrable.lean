/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Open
public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.RegularValue.Factorization
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# First integrals and completely integrable systems

Let $`\sigma` be a nondegenerate two-form on a manifold $`M`, with the conventions
$`\iota_{X_f} \sigma = df` and $`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`. A function $`g` is a *first
integral* of a Hamiltonian $`f` when $`\{g, f\} = 0`
({forward}`TauCeti.SmoothTwoForm.IsFirstIntegral`), that is when $`g` is stationary along the
Hamiltonian vector field $`X_f`. A first integral which is differentiable at every point of an
integral curve of $`X_f` is constant along that curve
({forward}`TauCeti.SmoothTwoForm.IsFirstIntegral.apply_eq_of_isMIntegralCurve`). More generally a
function $`g` evolves along an integral curve $`\gamma` of $`X_f` by
$`\frac{d}{dt} g(\gamma(t)) = \{g, f\}(\gamma(t))`
({forward}`TauCeti.SmoothTwoForm.hasDerivAt_comp_of_isMIntegralCurveAt`). Conversely, when $`M` is a
boundaryless Banach manifold on which every flat map of $`\sigma` is invertible, local integral
curves of $`X_f` pass through every point when $`f` is $`C^2`, so the first integrals of $`f` are
exactly the differentiable functions constant along every integral curve of $`X_f` on an open
interval
({forward}`TauCeti.SmoothTwoForm.isFirstIntegral_iff_forall_isMIntegralCurveOn_of_isInvertible`).
This holds in particular for a nondegenerate form on a finite-dimensional manifold
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isFirstIntegral_iff_forall_isMIntegralCurveOn`).
Being a first integral is a symmetric relation, by antisymmetry of the Poisson bracket. By
*Poisson's theorem*, when $`\sigma` is moreover closed the Poisson bracket of two $`C^2` first
integrals of a $`C^2` Hamiltonian is again a first integral
({forward}`TauCeti.SmoothTwoForm.IsFirstIntegral.poissonBracket_of_isInvertible`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isFirstIntegral_poissonBracket`); this is the Jacobi
identity of the Poisson bracket.

A *completely integrable system* on a $`2n`-dimensional manifold is given by its *momentum map*, a
smooth map $`F : M \to (\iota \to \mathbb{R})` whose $`n` components $`F_i`, the *integrals* of the
system, are pairwise in involution, $`\{F_i, F_j\} = 0`, and have differentials $`dF_i` independent
on a dense set of points ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem`). Smoothness and
involution alone make $`F` a momentum map ({name}`TauCeti.SmoothTwoForm.IsMomentumMap`,
{forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.isMomentumMap`). Independence at $`x` means that
$`dF_x : T_x M \to \mathbb{R}^n` is surjective, that is $`x` is a regular point of $`F`. The regular
points form an open set, so they form a dense open set
({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.isOpen_setOf_isRegularPoint`).

At a regular point $`x`, the kernel of $`dF_x`, the tangent space of the common level of the $`F_i`,
is Lagrangian ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangian_ker_mfderiv`). A
function $`f` Poisson-commutes at $`x` with every $`F_i` exactly when its differential vanishes on
this kernel ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.ker_mfderiv_le_ker_iff`): a
Hamiltonian belongs to the system exactly when, at regular points, its differential is a combination
of the $`dF_i`. Such a function is then locally a function of the integrals: near a regular point
$`x`, a $`C^n` function $`f` Poisson-commuting with every $`F_i` is $`\psi \circ F` with $`\psi` of
class $`C^n` at $`F(x)`
({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.exists_eventuallyEq_comp`). On an open set of
regular points whose fibres under $`F` are connected, it is a single such function of $`F`
({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.exists_eqOn_comp`); on disconnected fibres it
may take different values on different components. At every point, the functions
$`\mathcal{l} \circ F`, for $`\mathcal{l}` a linear functional on $`\mathbb{R}^{\iota}`, pairwise
Poisson-commute ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.poissonBracket_comp_eq_zero`).

Integrability does not depend on coordinates: it is preserved by pulling back along a local
diffeomorphism which pulls the form back to the form, such as a symplectomorphism
({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.comp_isLocalDiffeomorph`), and by
reparametrizing the values of $`F` by a smooth map with surjective derivatives between spaces of the
same dimension ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.comp_left`).

The energy $`(q^2 + p^2) / 2` of the harmonic oscillator on the plane is an integrable system with a
single critical point ({forward}`TauCeti.isIntegrableSystem_harmonicOscillator`).

## Main definitions

* {forward_lean}`TauCeti.SmoothTwoForm.IsFirstIntegral σ f g`: $`g` is a first integral of the
  Hamiltonian $`f`.
* {forward_lean}`TauCeti.SmoothTwoForm.IsIntegrableSystem σ F`: $`F` is the momentum map of a
  completely integrable system.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 40 and 49.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
* Á. Pelayo and S. Vu Ngoc, _Symplectic theory of completely integrable Hamiltonian systems_,
  Bull. Amer. Math. Soc. (N.S.) 48 (2011), 409–455 (the momentum map of an integrable system).
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004 (the momentum mapping of an integrable system).
-/

public section

open Function Module
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {f g k : M → ℝ}

/-! ### First integrals -/

/-- A function {lean}`g` is a *first integral* of the Hamiltonian {lean}`f` when the Poisson bracket
$`\{g, f\}` vanishes everywhere. This says that {lean}`g` is stationary along the Hamiltonian vector
field of {lean}`f` ({forward}`TauCeti.SmoothTwoForm.isFirstIntegral_iff_mvfderiv`), so that
{lean}`g` is constant along every integral curve of the Hamiltonian vector field of {lean}`f` on
which {lean}`g` is differentiable
({forward}`TauCeti.SmoothTwoForm.IsFirstIntegral.apply_eq_of_isMIntegralCurveOn`). -/
def IsFirstIntegral (σ : SmoothTwoForm I M) (f g : M → ℝ) : Prop :=
  ∀ x, σ.poissonBracket g f x = 0

theorem isFirstIntegral_iff : σ.IsFirstIntegral f g ↔ ∀ x, σ.poissonBracket g f x = 0 :=
  Iff.rfl

/-- Being a first integral is symmetric: {lean}`g` is a first integral of {lean}`f` exactly when
{lean}`f` is a first integral of {lean}`g`. -/
theorem isFirstIntegral_comm : σ.IsFirstIntegral f g ↔ σ.IsFirstIntegral g f := by
  simp only [isFirstIntegral_iff, ← neg_poissonBracket σ g f, neg_eq_zero]

alias ⟨IsFirstIntegral.symm, _⟩ := isFirstIntegral_comm

/-- A Hamiltonian is a first integral of itself. -/
@[simp]
theorem isFirstIntegral_self (f : M → ℝ) : σ.IsFirstIntegral f f :=
  fun x ↦ poissonBracket_self σ f x

/-- A constant function is a first integral of every Hamiltonian. -/
@[simp]
theorem isFirstIntegral_const (f : M → ℝ) (c : ℝ) : σ.IsFirstIntegral f fun _ ↦ c :=
  fun x ↦ poissonBracket_const_left σ c f x

/-- The sum of a first integral and a differentiable first integral is a first integral. -/
theorem IsFirstIntegral.add (hg : σ.IsFirstIntegral f g) (hk : σ.IsFirstIntegral f k)
    (hk' : MDifferentiable I 𝓘(ℝ) k) : σ.IsFirstIntegral f (g + k) := fun x ↦ by
  by_cases hgx : MDifferentiableAt I 𝓘(ℝ) g x
  · rw [poissonBracket_add_left hgx (hk' x), hg x, hk x, add_zero]
  · -- `g + k` is not differentiable at `x`, so its Hamiltonian vector field vanishes there.
    have h : ¬MDifferentiableAt I 𝓘(ℝ) (g + k) x := fun h ↦ hgx (by simpa using h.sub (hk' x))
    rw [poissonBracket_def, hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt h,
      SmoothBundleForm.eval₂_zero_left]

/-- The negative of a first integral is a first integral. -/
theorem IsFirstIntegral.neg (hg : σ.IsFirstIntegral f g) : σ.IsFirstIntegral f (-g) := fun x ↦ by
  rw [poissonBracket_neg_left, hg x, neg_zero]

/-- A constant multiple of a first integral is a first integral. -/
theorem IsFirstIntegral.const_smul (hg : σ.IsFirstIntegral f g) (c : ℝ) :
    σ.IsFirstIntegral f (c • g) := fun x ↦ by
  rw [poissonBracket_const_smul_left, hg x, smul_zero]

/-- *Poisson's theorem.* On a Banach manifold, if {lean}`σ` is closed and every flat map of
{lean}`σ` is invertible, the Poisson bracket $`\{g, k\}` of two first integrals {lean}`g` and
{lean}`k` of {lean}`f` is a first integral of {lean}`f`, for $`C^2` functions {lean}`f`, {lean}`g`
and {lean}`k`. -/
theorem IsFirstIntegral.poissonBracket_of_isInvertible [CompleteSpace E]
    (hg : σ.IsFirstIntegral f g) (hk : σ.IsFirstIntegral f k)
    (hflat : ∀ x, (σ.flat x).IsInvertible) (hσ : σ.IsClosed) (hf' : ContMDiff I 𝓘(ℝ) 2 f)
    (hg' : ContMDiff I 𝓘(ℝ) 2 g) (hk' : ContMDiff I 𝓘(ℝ) 2 k) :
    σ.IsFirstIntegral f (σ.poissonBracket g k) := fun x ↦ by
  -- `{{g, k}, f} = {g, {k, f}} + {{g, f}, k}`, and `{k, f}` and `{g, f}` vanish identically.
  have h := poissonBracket_poissonBracket_of_isInvertible hflat hσ hg' hk' hf' x
  rw [show σ.poissonBracket k f = fun _ ↦ 0 from funext hk,
    show σ.poissonBracket g f = fun _ ↦ 0 from funext hg, poissonBracket_const_right,
    poissonBracket_const_left] at h
  linarith

/-- *Poisson's theorem.* For a nondegenerate closed form on a finite-dimensional manifold, the
Poisson bracket $`\{g, k\}` of two first integrals {lean}`g` and {lean}`k` of {lean}`f` is a first
integral of {lean}`f`, for $`C^2` functions {lean}`f`, {lean}`g` and {lean}`k`. -/
theorem IsNondegenerate.isFirstIntegral_poissonBracket [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hσc : σ.IsClosed) (hg : σ.IsFirstIntegral f g)
    (hk : σ.IsFirstIntegral f k) (hf' : ContMDiff I 𝓘(ℝ) 2 f) (hg' : ContMDiff I 𝓘(ℝ) 2 g)
    (hk' : ContMDiff I 𝓘(ℝ) 2 k) : σ.IsFirstIntegral f (σ.poissonBracket g k) :=
  hg.poissonBracket_of_isInvertible hk hσ.isInvertible_flat hσc hf' hg' hk'

/-- A first integral of {lean}`f` is a function stationary along the Hamiltonian vector field of
{lean}`f`. -/
theorem isFirstIntegral_iff_mvfderiv :
    σ.IsFirstIntegral f g ↔ ∀ x, mvfderiv I g x (σ.hamiltonianVectorField f x) = 0 := by
  simp only [isFirstIntegral_iff, σ.poissonBracket_eq_mvfderiv]

/-- *Conservation of first integrals.* A first integral {lean}`g` of {lean}`f`, differentiable along
an integral curve of the Hamiltonian vector field of {lean}`f` on an interval of times (or any
preconnected set of times), is constant along that curve. -/
theorem IsFirstIntegral.apply_eq_of_isMIntegralCurveOn (hg : σ.IsFirstIntegral f g) {γ : ℝ → M}
    {s : Set ℝ} (hs' : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField f) s)
    (hgγ : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) g (γ t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g (γ t) = g (γ t₀) :=
  hγ.apply_eq_of_mvfderiv_apply_eq_zero hs' hgγ
    (fun u _ ↦ isFirstIntegral_iff_mvfderiv.1 hg (γ u)) ht₀ ht

/-- *Conservation of first integrals* along a global integral curve: a first integral of {lean}`f`,
differentiable along an integral curve of the Hamiltonian vector field of {lean}`f`, is constant
along that curve. -/
theorem IsFirstIntegral.apply_eq_of_isMIntegralCurve (hg : σ.IsFirstIntegral f g) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField f))
    (hgγ : ∀ t, MDifferentiableAt I 𝓘(ℝ) g (γ t)) (s t : ℝ) :
    g (γ t) = g (γ s) :=
  hg.apply_eq_of_isMIntegralCurveOn isPreconnected_univ (hγ.isMIntegralCurveOn _)
    (fun t _ ↦ hgγ t) (Set.mem_univ s) (Set.mem_univ t)

/-- *Evolution of an observable.* Along an integral curve {lean}`γ` of the Hamiltonian vector field
of {lean}`f`, a function {lean}`g` differentiable at {lean}`γ t` evolves by the Poisson bracket:
$`\frac{d}{dt} g(\gamma(t)) = \{g, f\}(\gamma(t))`. -/
theorem hasDerivAt_comp_of_isMIntegralCurveAt {γ : ℝ → M} {t : ℝ}
    (hγ : IsMIntegralCurveAt γ (σ.hamiltonianVectorField f) t)
    (hg : MDifferentiableAt I 𝓘(ℝ) g (γ t)) :
    HasDerivAt (g ∘ γ) (σ.poissonBracket g f (γ t)) t := by
  rw [σ.poissonBracket_eq_mvfderiv]
  exact Manifold.hasDerivAt_comp_curve hg hγ.hasMFDerivAt

/-- *First integrals are the functions constant along Hamiltonian trajectories.* On a boundaryless
Banach manifold on which every flat map of {lean}`σ` is invertible, a differentiable function
{lean}`g` is a first integral of a $`C^2` Hamiltonian {lean}`f` exactly when {lean}`g` is constant
along every integral curve of the Hamiltonian vector field of {lean}`f` on an open interval. -/
theorem isFirstIntegral_iff_forall_isMIntegralCurveOn_of_isInvertible [CompleteSpace E]
    [BoundarylessManifold I M] (hσ : ∀ x, (σ.flat x).IsInvertible)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : MDifferentiable I 𝓘(ℝ) g) :
    σ.IsFirstIntegral f g ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ (σ.hamiltonianVectorField f) (Set.Ioo a b) →
        ∀ t₀ ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, g (γ t) = g (γ t₀) := by
  rw [isFirstIntegral_iff_mvfderiv]
  exact forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn
    (contMDiff_hamiltonianVectorField_of_isInvertible hσ (n := 1) (by simp) hf) hg

/-- *First integrals are the functions constant along Hamiltonian trajectories.* On a
finite-dimensional boundaryless manifold with a nondegenerate form, a differentiable function
{lean}`g` is a first integral of a $`C^2` Hamiltonian {lean}`f` exactly when {lean}`g` is constant
along every integral curve of the Hamiltonian vector field of {lean}`f` on an open interval. -/
theorem IsNondegenerate.isFirstIntegral_iff_forall_isMIntegralCurveOn [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (hσ : σ.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : MDifferentiable I 𝓘(ℝ) g) :
    σ.IsFirstIntegral f g ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ (σ.hamiltonianVectorField f) (Set.Ioo a b) →
        ∀ t₀ ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, g (γ t) = g (γ t₀) :=
  isFirstIntegral_iff_forall_isMIntegralCurveOn_of_isInvertible hσ.isInvertible_flat hf hg

/-! ### Completely integrable systems -/

variable {ι : Type*} [Fintype ι] {F : M → ι → ℝ} {x : M}

/-- A smooth map $`F : M \to (\iota \to \mathbb{R})` is a *completely integrable system* for the
two-form {lean}`σ` on a manifold of dimension twice the number of components of {lean}`F`, when the
components $`F_i` Poisson-commute pairwise and their differentials are independent on a dense set:
the regular points of {lean}`F`, at which $`dF_x` is surjective, are dense. They then form a dense
open set ({forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.isOpen_setOf_isRegularPoint`). The
definition is meant for a nondegenerate form; the results about it assume nondegeneracy.

The map {lean}`F` is the *momentum map* of the system, and its components $`F_i` are its
*integrals*. The first two conditions say that {lean}`F` is a momentum map
({name}`TauCeti.SmoothTwoForm.IsMomentumMap`,
{forward}`TauCeti.SmoothTwoForm.IsIntegrableSystem.isMomentumMap`).
-/
structure IsIntegrableSystem [FiniteDimensional ℝ E] (σ : SmoothTwoForm I M) (F : M → ι → ℝ) :
    Prop where
  /-- The momentum map of an integrable system is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F
  /-- The integrals of an integrable system Poisson-commute pairwise. -/
  poissonBracket_eq_zero : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0
  /-- The integrals of an integrable system have independent differentials on a dense set. -/
  dense_setOf_isRegularPoint : Dense {x | IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x}
  /-- An integrable system has half as many integrals as the dimension of the manifold. -/
  two_mul_card_eq_finrank : 2 * Fintype.card ι = finrank ℝ E

namespace IsIntegrableSystem

variable [FiniteDimensional ℝ E] (h : σ.IsIntegrableSystem F)
include h

/-- The map {lean}`F` of an integrable system is a momentum map: it is smooth, and its integrals
Poisson-commute pairwise. -/
theorem isMomentumMap : σ.IsMomentumMap F :=
  ⟨h.contMDiff, h.poissonBracket_eq_zero⟩

/-- Each integral of an integrable system is a first integral of every other. -/
theorem isFirstIntegral (i j : ι) : σ.IsFirstIntegral (F · i) (F · j) :=
  h.poissonBracket_eq_zero j i

/-- *The regular points of an integrable system form an open set*, which is dense by
definition. -/
theorem isOpen_setOf_isRegularPoint : IsOpen {x | IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x} :=
  TauCeti.isOpen_setOf_isRegularPoint h.contMDiff (by simp)

/-- *Linear combinations of the integrals of an integrable system Poisson-commute*: for continuous
linear functionals {lean}`ℓ` and {lean}`ℓ'` on $`\mathbb{R}^{\iota}`, the functions
$`\mathcal{l} \circ F` and $`\mathcal{l}' \circ F` Poisson-commute everywhere. -/
theorem poissonBracket_comp_eq_zero (ℓ ℓ' : (ι → ℝ) →L[ℝ] ℝ) (x : M) :
    σ.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0 :=
  SmoothTwoForm.poissonBracket_comp_eq_zero ((h.contMDiff x).mdifferentiableAt (by simp))
    (h.poissonBracket_eq_zero · · x) ℓ.differentiableAt ℓ'.differentiableAt

variable (hσ : σ.IsNondegenerate)
include hσ

/-- *Regular common levels of an integrable system are Lagrangian.* At a regular point {lean}`x` the
kernel of $`dF_x` is a Lagrangian subspace of $`T_x M`. -/
theorem isLagrangian_ker_mfderiv (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) :
    (hσ.symplecticFormAt x).IsLagrangian (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker :=
  (hσ.isLagrangian_ker_mfderiv_iff hx (h.poissonBracket_eq_zero · · x)).2
    h.two_mul_card_eq_finrank

/-- *The functions in involution with an integrable system.* At a regular point {lean}`x`, a
function {lean}`f` Poisson-commutes with every integral $`F_i` exactly when its differential
vanishes on the kernel of $`dF_x`, that is when $`df_x` is a linear combination of the $`dF_i`. -/
theorem ker_mfderiv_le_ker_iff (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) (f : M → ℝ) :
    (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker ≤ (mvfderiv I f x).ker ↔
      ∀ i, σ.poissonBracket (F · i) f x = 0 := by
  rw [hσ.ker_mfderiv_eq_span_hamiltonianVectorField hx (h.poissonBracket_eq_zero · · x)
    h.two_mul_card_eq_finrank, Submodule.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    σ.poissonBracket_eq_neg_mvfderiv, neg_eq_zero]

/-- A Hamiltonian {lean}`f` of which every integral $`F_i` is a first integral has, at each regular
point {lean}`x`, a differential vanishing on the kernel of $`dF_x`. -/
theorem ker_mfderiv_le_ker_of_isFirstIntegral (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x)
    (hf : ∀ i, σ.IsFirstIntegral f (F · i)) :
    (mfderiv I 𝓘(ℝ, ι → ℝ) F x).ker ≤ (mvfderiv I f x).ker :=
  (h.ker_mfderiv_le_ker_iff hσ hx f).2 fun i ↦ hf i x

section Boundaryless

variable [I.Boundaryless] {n : ℕ∞ω}

/-- *Functions in involution with an integrable system are locally functions of its integrals.* On a
boundaryless manifold, let {lean}`x` be a regular point of an integrable system {lean}`F`, and let
{lean}`f` be $`C^n` at {lean}`x`, with $`0 < n \le \infty`. If near {lean}`x` the function {lean}`f`
Poisson-commutes with every integral $`F_i`, then near {lean}`x` it is $`\psi \circ F` for a
function $`\psi` of the values of the integrals which is $`C^n` at {lean}`F x`. -/
theorem exists_eventuallyEq_comp (hx : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x) (hn : n ≠ 0)
    (hn' : n ≤ ∞) (hf : ContMDiffAt I 𝓘(ℝ) n f x)
    (hfF : ∀ᶠ y in 𝓝 x, ∀ i, σ.poissonBracket (F · i) f y = 0) :
    ∃ ψ : (ι → ℝ) → ℝ, ContDiffAt ℝ n ψ (F x) ∧ f =ᶠ[𝓝 x] ψ ∘ F := by
  refine hx.exists_eventuallyEq_comp_of_ker_mfderiv_le ((h.contMDiff x).of_le hn') hf hn ?_
  filter_upwards [h.isOpen_setOf_isRegularPoint.mem_nhds hx, hfF] with y hy hyf
  simpa only [TauCeti.ker_mvfderiv] using (h.ker_mfderiv_le_ker_iff hσ hy f).2 hyf

/-- *Functions in involution with an integrable system are functions of its integrals on sets with
connected fibres.* On a boundaryless manifold, let {lean}`U` be an open set of regular points of an
integrable system {lean}`F` such that each fibre {forward_lean}`U ∩ F ⁻¹' {c}` is preconnected, and
let {lean}`f` be $`C^n` on {lean}`U`, with $`0 < n \le \infty`. If {lean}`f` Poisson-commutes on
{lean}`U` with every integral $`F_i`, then on {lean}`U` it is $`\psi \circ F` for a single function
$`\psi` which is $`C^n` at every value of {lean}`F` on {lean}`U`. -/
theorem exists_eqOn_comp {U : Set M} (hU : IsOpen U)
    (hreg : ∀ y ∈ U, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) (hn : n ≠ 0) (hn' : n ≤ ∞)
    (hf : ContMDiffOn I 𝓘(ℝ) n f U)
    (hfF : ∀ y ∈ U, ∀ i, σ.poissonBracket (F · i) f y = 0)
    (hconn : ∀ c, IsPreconnected (U ∩ F ⁻¹' {c})) :
    ∃ ψ : (ι → ℝ) → ℝ, Set.EqOn f (ψ ∘ F) U ∧ ∀ y ∈ U, ContDiffAt ℝ n ψ (F y) :=
  exists_eqOn_comp_of_ker_mfderiv_le hU hreg ((h.contMDiff.of_le hn').contMDiffOn) hf hn
    (fun y hy ↦ by
      simpa only [TauCeti.ker_mvfderiv] using
        (h.ker_mfderiv_le_ker_iff hσ (hreg y hy) f).2 (hfF y hy)) hconn

end Boundaryless

end IsIntegrableSystem

/-! ### Invariance of integrability -/

namespace IsIntegrableSystem

variable [FiniteDimensional ℝ E]

section LocalDiffeomorph

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {σ₂ : SmoothTwoForm I₂ M₂} {G : M₂ → ι → ℝ}
  {φ : M → M₂}

/-- *Integrable systems are invariant under canonical transformations.* Let {lean}`φ` be a local
diffeomorphism, such as a symplectomorphism, pulling a nondegenerate form {lean}`σ₂` back to
{lean}`σ`. Then $`G \circ \varphi` is an integrable system for {lean}`σ` whenever {lean}`G` is one
for {lean}`σ₂`. The manifold {lean}`M` is assumed nonempty, so that {lean}`φ` relates the dimensions
of the two manifolds. -/
theorem comp_isLocalDiffeomorph [Nonempty M] (h : σ₂.IsIntegrableSystem G)
    (hσ₂ : σ₂.IsNondegenerate) (hφ : IsLocalDiffeomorph I I₂ ∞ φ)
    (hφσ : SmoothForm.mpullback φ hφ.contMDiff σ₂ = σ) : σ.IsIntegrableSystem (G ∘ φ) where
  contMDiff := h.contMDiff.comp hφ.contMDiff
  poissonBracket_eq_zero i j x := by
    have hinv := hφ.isInvertible_mfderiv (by simp)
    -- `σ = φ^* σ₂` is nondegenerate, since `φ` has invertible differentials.
    have hσ : σ.IsNondegenerate := hφσ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph hφ
    have hG (l : ι) : MDifferentiableAt I₂ 𝓘(ℝ) (G · l) (φ x) :=
      (((ContinuousLinearMap.proj l : (ι → ℝ) →L[ℝ] ℝ).contMDiff.comp h.contMDiff)
        (φ x)).mdifferentiableAt (by simp)
    exact (hσ.poissonBracket_comp hσ₂ hφ.contMDiff hφσ (hinv x).surjective (hG i) (hG j)).trans
      (h.poissonBracket_eq_zero i j (φ x))
  dense_setOf_isRegularPoint := by
    -- A point is regular for `G ∘ φ` exactly when its image is regular for `G`.
    have hreg : {x | IsRegularPoint I 𝓘(ℝ, ι → ℝ) (G ∘ φ) x} =
        φ ⁻¹' {y | IsRegularPoint I₂ 𝓘(ℝ, ι → ℝ) G y} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, isRegularPoint_iff,
        mfderiv_comp x ((h.contMDiff (φ x)).mdifferentiableAt (by simp))
          (hφ.mdifferentiable (by simp) x), ContinuousLinearMap.coe_comp]
      exact ⟨fun hs ↦ hs.of_comp, fun hs ↦ hs.comp (hφ.isInvertible_mfderiv (by simp) x).surjective⟩
    rw [hreg]
    exact h.dense_setOf_isRegularPoint.preimage hφ.isOpenMap
  two_mul_card_eq_finrank := by
    rw [h.two_mul_card_eq_finrank]
    exact ((hφ.mfderivToContinuousLinearEquiv (by simp)
      (Classical.arbitrary M)).toLinearEquiv.finrank_eq).symm

end LocalDiffeomorph

variable {κ : Type*} [Fintype κ] {ψ : (ι → ℝ) → κ → ℝ}

/-- *Integrable systems are invariant under reparametrization.* If {lean}`ψ` is smooth at the values
of an integrable system {lean}`F`, with surjective derivatives there, between spaces of the same
dimension, then $`\psi \circ F` is an integrable system. -/
theorem comp_left (h : σ.IsIntegrableSystem F) (hψ : ∀ x, ContDiffAt ℝ ∞ ψ (F x))
    (hψF : ∀ x, Surjective (fderiv ℝ ψ (F x))) (hκ : Fintype.card κ = Fintype.card ι) :
    σ.IsIntegrableSystem (ψ ∘ F) where
  contMDiff := (h.isMomentumMap.comp_left hψ).contMDiff
  poissonBracket_eq_zero := (h.isMomentumMap.comp_left hψ).poissonBracket_eq_zero
  dense_setOf_isRegularPoint := by
    refine h.dense_setOf_isRegularPoint.mono fun x hx ↦ ?_
    have hψx : DifferentiableAt ℝ ψ (F x) := (hψ x).differentiableAt (by simp)
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_ofPred_eq, isRegularPoint_iff, mfderiv_comp x hψx.mdifferentiableAt
      (h.contMDiff x |>.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    refine Surjective.comp ?_ (isRegularPoint_iff.1 hx)
    rw [mfderiv_eq_fderiv]
    exact hψF x
  two_mul_card_eq_finrank := hκ ▸ h.two_mul_card_eq_finrank

end IsIntegrableSystem

end SmoothTwoForm

/-! ### Example: the harmonic oscillator -/

/-- *The harmonic oscillator is completely integrable.* On the plane $`\mathbb{R} \times \mathbb{R}`
with its standard symplectic form, the energy $`(q^2 + p^2) / 2` of the harmonic oscillator is an
integrable system with one integral. Its only critical point is the origin, so its regular points
are dense. -/
theorem isIntegrableSystem_harmonicOscillator :
    (stdSymplecticForm (V := ℝ)).constSmooth.IsIntegrableSystem
      fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ (z.1 ^ 2 + z.2 ^ 2) / 2 where
  contMDiff := contMDiff_iff_contDiff.2 (contDiff_pi.2 fun _ ↦ by fun_prop)
  -- With a single integral, involutivity is the vanishing of `{F₀, F₀}`.
  poissonBracket_eq_zero _ _ x := SmoothTwoForm.poissonBracket_self _ _ x
  dense_setOf_isRegularPoint := by
    refine (dense_compl_singleton (0 : ℝ × ℝ)).mono fun z hz ↦ ?_
    rw [Set.mem_compl_singleton_iff] at hz
    set r := z.1 ^ 2 + z.2 ^ 2
    have hr : r ≠ 0 := by
      intro h0
      apply hz
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    -- The derivative at `z = (q, p)` is `v ↦ q v₁ + p v₂`, which takes the value `w` at the
    -- multiple `(w / r) • z` of `z`.
    let L : ℝ × ℝ →L[ℝ] Fin 1 → ℝ :=
      ContinuousLinearMap.pi fun _ ↦ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL : HasFDerivAt (fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) L z := by
      refine hasFDerivAt_pi.2 fun _ ↦ ?_
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z) (E := ℝ) (F := ℝ)).pow 2
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z) (E := ℝ) (F := ℝ)).pow 2
      simp only [div_eq_mul_inv]
      convert (h1.add h2).mul_const (2⁻¹ : ℝ) using 1
      ext <;> simp
    rw [Set.mem_ofPred_eq, isRegularPoint_iff_surjective_fderiv, hL.fderiv]
    intro w
    refine ⟨(w 0 / r) • z, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    simp only [L, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    field_simp
    ring
  two_mul_card_eq_finrank := by simp

/-- *The energy of the harmonic oscillator is proper.* The map $`(q, p) \mapsto (q^2 + p^2) / 2` on
the plane, the integrable system of {name}`TauCeti.isIntegrableSystem_harmonicOscillator`, is a
proper map: it grows like the square of the norm. -/
theorem isProperMap_harmonicOscillator :
    IsProperMap fun z : ℝ × ℝ ↦ fun _ : Fin 1 ↦ (z.1 ^ 2 + z.2 ^ 2) / 2 := by
  refine isProperMap_iff_tendsto_cocompact.2 ⟨by fun_prop, ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := Fin 1 → ℝ), ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono (fun z ↦ ?_)
    (((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_div_const
      two_pos)
  -- The sup norm satisfies `‖z‖² = max (q², p²) ≤ q² + p²`.
  rw [Function.comp_apply, pi_norm_const, Real.norm_of_nonneg (by positivity), Prod.norm_def]
  gcongr
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]

end TauCeti
