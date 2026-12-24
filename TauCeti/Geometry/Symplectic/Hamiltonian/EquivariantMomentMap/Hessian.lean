/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson
public import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse–Bott data of the components of the moment map of a compact linear symplectic action

Let a compact Lie group $`G` act smoothly and linearly on a finite-dimensional real symplectic
vector space $`(V, \omega)` by linear symplectomorphisms, for instance the isotropy representation
of a compact group of symplectomorphisms at a fixed point. Its quadratic moment map
({name}`TauCeti.SymplecticForm.linearActionMomentMap`) has the components

$`\mu^{\xi}(v) = \tfrac{1}{2} \omega(\xi_V v, v)`,

where $`\xi_V \in sp(V, \omega)` is the linear fundamental vector field of $`\xi`. This file proves
that every component is a Morse–Bott function with even index and even coindex:

* the Hessian of $`\mu^{\xi}` at every point is the quadratic form $`v \mapsto \omega(\xi_V v, v)`
  ({forward}`TauCeti.SymplecticForm.hessianQuadraticForm_linearActionMomentMap_apply`);
* its null space is the kernel of $`\xi_V`, which is also the critical set of $`\mu^{\xi}`, so at
  each critical point the null space of the Hessian is the tangent space of the critical set
  ({forward}`TauCeti.SymplecticForm.radical_hessianQuadraticForm_linearActionMomentMap_apply`,
  {forward}`TauCeti.SymplecticForm.fderiv_linearActionMomentMap_apply_eq_zero_iff`);
* its Morse index and its coindex, the positive index of inertia of the Hessian, are even
  ({forward}`TauCeti.SymplecticForm.even_morseIndex_linearActionMomentMap_apply`,
  {forward}`TauCeti.SymplecticForm.even_sigPos_hessianQuadraticForm_linearActionMomentMap_apply`).

The evenness is linear algebra. Compactness of $`G` gives a complex structure $`J` compatible with
$`\omega` for which every element of $`G` is complex linear
({name}`TauCeti.SymplecticForm.exists_compatible_forall_isComplexLinearMap`), and then every
$`\xi_V` is complex linear too, as the derivative of complex-linear maps
({forward}`TauCeti.SymplecticForm.exists_compatible_forall_isComplexLinearMap_fundamentalLinearMap`).
An element $`A` of $`sp(V, \omega)` which is complex linear for a compatible $`J` is diagonal in a
Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)` with $`p_k = J q_k`, rotating each plane
$`\operatorname{span}(q_k, p_k)` with an angular frequency $`\nu_k`. Its quadratic Hamiltonian
$`\tfrac{1}{2} \omega(A v, v)` is then the combination $`\sum_k \nu_k I_k` of the elliptic blocks
$`I_k = (x_k^2 + y_k^2) / 2`
({name}`TauCeti.SymplecticForm.exists_isDarbouxBasis_hamiltonianEndEquiv_symm_eq_sum_smul_elliptic`,
in {module}`TauCeti.Geometry.Symplectic.Hamiltonian.Williamson`), in which every frequency
contributes two squares of the same sign. So its indices of inertia are twice the numbers of
negative and of positive frequencies
({name}`TauCeti.SymplecticForm.even_sigNeg_hamiltonianEndEquiv_symm`,
{name}`TauCeti.SymplecticForm.even_sigPos_hamiltonianEndEquiv_symm`).

The Hessian, the critical set and the null space are computed for the quadratic Hamiltonian
$`\mu_A(v) = \tfrac{1}{2} \omega(A v, v)` of an arbitrary $`A \in sp(V, \omega)`
({forward}`TauCeti.SymplecticForm.hessianQuadraticForm_linearMomentMap_apply`,
{forward}`TauCeti.SymplecticForm.fderiv_linearMomentMap_apply_eq_zero_iff`,
{forward}`TauCeti.SymplecticForm.radical_hessianQuadraticForm_linearMomentMap`), and transferred to
$`\mu^{\xi}`, which is $`\mu_A` for $`A = \xi_V`.

The frequencies need not be distinct, and no diagonalization of the whole group is used; only the
single element $`\xi_V` is put in normal form. Without compactness the conclusion fails: the
hyperbolic Hamiltonian $`q p` on the plane is the component of the moment map of the linear action
of $`\mathbb{R}` by $`(q, p) \mapsto (e^t q, e^{-t} p)`, and has Morse index one.

By the equivariant Darboux theorem the isotropy representation is the local model of a compact
symplectic action near a fixed point, so these are the local Morse–Bott data of the components of
its moment map there.

## Main results

* {forward}`TauCeti.SymplecticForm.hessianQuadraticForm_linearMomentMap_apply`,
  {forward}`TauCeti.SymplecticForm.hessianQuadraticForm_linearMomentMap`: the Hessian of $`\mu_A`
  for $`A \in sp(V, \omega)`.
* {forward}`TauCeti.SymplecticForm.fderiv_linearMomentMap_apply_eq_zero_iff`,
  {forward}`TauCeti.SymplecticForm.radical_hessianQuadraticForm_linearMomentMap`: the critical set
  of $`\mu_A` and the null space of its Hessian are both the kernel of $`A`.
* {forward}`TauCeti.SymplecticForm.exists_compatible_forall_isComplexLinearMap_fundamentalLinearMap`:
  for a compact group, every $`\xi_V` is complex linear for one compatible complex structure.
* {forward}`TauCeti.SymplecticForm.hessianQuadraticForm_linearActionMomentMap_apply`: the Hessian of
  $`\mu^{\xi}`.
* {forward}`TauCeti.SymplecticForm.fderiv_linearActionMomentMap_apply_eq_zero_iff`: the critical set
  of $`\mu^{\xi}` is the kernel of $`\xi_V`.
* {forward}`TauCeti.SymplecticForm.radical_hessianQuadraticForm_linearActionMomentMap_apply`: the
  null space of the Hessian is the kernel of $`\xi_V`.
* {forward}`TauCeti.SymplecticForm.even_morseIndex_linearActionMomentMap_apply`,
  {forward}`TauCeti.SymplecticForm.even_sigPos_hessianQuadraticForm_linearActionMomentMap_apply`:
  for a compact group, the index and the coindex of $`\mu^{\xi}` are even.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the components of the moment map are Morse–Bott with even indices).
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513, Section 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 27.1.
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti.SymplecticForm

/-! ### Quadratic Hamiltonians of the symplectic Lie algebra -/

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- *The Hessian of a quadratic Hamiltonian of $`sp(V, \omega)`.* At every point, the Hessian of
$`\mu_A(v) = \tfrac{1}{2} \omega(A v, v)` is the quadratic form $`v \mapsto \omega(A v, v)`. -/
theorem hessianQuadraticForm_linearMomentMap_apply (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (x v : V) :
    hessianQuadraticForm (fun y ↦ ω.linearMomentMap y A) x v = ω ((A : Module.End ℝ V) v) v := by
  -- `μ_A` is `z ↦ B z z` for the continuous bilinear form `B u w = ½ ω(A u, w)`.
  let B : V →L[ℝ] V →L[ℝ] ℝ := (2⁻¹ : ℝ) • ω.toBilinForm.toContinuousBilinearMap.comp
    (LinearMap.toContinuousLinearMap (A : Module.End ℝ V))
  have hB : (fun y ↦ ω.linearMomentMap y A) = fun z ↦ B z z := by
    funext z
    simp [B, div_eq_inv_mul]
  rw [hessianQuadraticForm_apply, hB, ContinuousLinearMap.fderiv_fderiv_apply_self]
  simp only [B, add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.toContinuousBilinearMap_apply]
  ring

/-- The Hessian of $`\mu_A(v) = \tfrac{1}{2} \omega(A v, v)` is twice the quadratic Hamiltonian
$`\mu_A` of {lean}`A`.
-/
theorem hessianQuadraticForm_linearMomentMap (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (x : V) :
    hessianQuadraticForm (fun y ↦ ω.linearMomentMap y A) x =
      (2 : ℝ) • ω.hamiltonianEndEquiv.symm A := by
  ext v
  rw [hessianQuadraticForm_linearMomentMap_apply, smul_apply,
    hamiltonianEndEquiv_symm_apply_apply, linearMomentMap_apply, smul_eq_mul]
  ring

/-- *The critical set of a quadratic Hamiltonian of $`sp(V, \omega)`.* The point {lean}`x` is a
critical point of $`\mu_A(v) = \tfrac{1}{2} \omega(A v, v)` exactly when
{lean}`(A : Module.End ℝ V) x = 0`. -/
theorem fderiv_linearMomentMap_apply_eq_zero_iff (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (x : V) :
    fderiv ℝ (fun y ↦ ω.linearMomentMap y A) x = 0 ↔ (A : Module.End ℝ V) x = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [fderiv_linearMomentMap_apply, zero_apply]
  exact ⟨fun h ↦ ω.nondegenerate.1 _ h, fun h w ↦ by simp [h]⟩

/-- *The null space of the Hessian of a quadratic Hamiltonian of $`sp(V, \omega)`* is the kernel of
{lean}`A`. By {name}`TauCeti.SymplecticForm.fderiv_linearMomentMap_apply_eq_zero_iff` this kernel is
the critical set of $`\mu_A`, so $`\mu_A` is a Morse–Bott function: at each critical point the null
space of the Hessian is the tangent space of the critical set. -/
theorem radical_hessianQuadraticForm_linearMomentMap (A : skewAdjointLieSubalgebra ω.toBilinForm)
    (x : V) :
    (hessianQuadraticForm (fun y ↦ ω.linearMomentMap y A) x).radical =
      LinearMap.ker (A : Module.End ℝ V) := by
  rw [hessianQuadraticForm_linearMomentMap,
    QuadraticMap.radical_smul (isUnit_iff_ne_zero.2 two_ne_zero), ← ker_hamiltonianEnd,
    ← coe_hamiltonianEndEquiv_apply, LinearEquiv.apply_symm_apply]

end Linear

/-! ### Linear actions of Lie groups -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]
  {ω : SymplecticForm V}

/-- *Infinitesimal generators of complex-linear actions are complex linear.* If every element of
{lean}`G` acts on {lean}`V` complex linearly for a complex structure {lean}`J`, then so does every
fundamental vector field $`\xi_V`, the derivative at the identity of the action. -/
theorem isComplexLinearMap_fundamentalLinearMap [FiniteDimensional ℝ V]
    {J : AlmostComplexStructure V}
    (hJ : ∀ (g : G) (v : V), J (g • v) = g • J v) (ξ : GroupLieAlgebra I G) :
    IsComplexLinearMap J J (fundamentalLinearMap I G V ξ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_
  have hv := (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := 𝓘(ℝ, V)) (n := 1) v)
    |>.mdifferentiableAt one_ne_zero (x := (1 : G))
  -- The orbit map of `J v` is `J` composed with the orbit map of `v`.
  have horbit : (fun g : G ↦ g • J v) = LinearMap.toContinuousLinearMap J.toLinearMap ∘
      fun g : G ↦ g • v :=
    funext fun g ↦ (hJ g v).symm
  rw [fundamentalLinearMap_apply, fundamentalLinearMap_apply, horbit,
    ContinuousLinearMap.mvfderiv_comp_apply _ hv, LinearMap.coe_toContinuousLinearMap']

/-- *Compact linear symplectic actions have complex-linear generators.* For a linear action of a
compact Lie group {lean}`G` on {lean}`V` by linear symplectomorphisms of {lean}`ω`, there is a
complex structure $`J` compatible with {lean}`ω` for which every fundamental vector field $`\xi_V`
is complex linear. -/
theorem exists_compatible_forall_isComplexLinearMap_fundamentalLinearMap [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] [CompactSpace G] (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) :
    ∃ J : AlmostComplexStructure V, ω.Compatible J ∧
      ∀ ξ : GroupLieAlgebra I G, IsComplexLinearMap J J (fundamentalLinearMap I G V ξ) := by
  -- The action as a continuous representation of `G` by continuous linear maps.
  have : ContinuousSMul G V := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) 1
  let π := (ContinuousRep.ofDistribMulAction G ℝ V).toContRepresentation
  obtain ⟨J, hJ, hπJ⟩ := exists_compatible_forall_isComplexLinearMap ω π
    (ContinuousRep.ofDistribMulAction G ℝ V).continuous_toContRepresentation
    fun g u w ↦ by simpa [π] using hω g u w
  refine ⟨J, hJ, isComplexLinearMap_fundamentalLinearMap fun g v ↦ ?_⟩
  simpa [π] using ((isComplexLinearMap_iff_apply _ _ _).1 (hπJ g) v).symm

variable (I G ω)

/-- *The Hessian of a component of the quadratic moment map.* At every point, the Hessian of
$`\mu^{\xi}(v) = \tfrac{1}{2} \omega(\xi_V v, v)` is the quadratic form
$`v \mapsto \omega(\xi_V v, v)`. -/
theorem hessianQuadraticForm_linearActionMomentMap_apply [FiniteDimensional ℝ V]
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x v : V) :
    hessianQuadraticForm (fun y ↦ linearActionMomentMap I G ω y ξ) x v =
      ω (fundamentalLinearMap I G V ξ v) v := by
  simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
  exact hessianQuadraticForm_linearMomentMap_apply ω _ x v

/-- *The critical set of a component of the quadratic moment map.* The point {lean}`x` is a critical
point of $`\mu^{\xi}(v) = \tfrac{1}{2} \omega(\xi_V v, v)` exactly when $`\xi_V x = 0`. -/
theorem fderiv_linearActionMomentMap_apply_eq_zero_iff [FiniteDimensional ℝ V]
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x : V) :
    fderiv ℝ (fun y ↦ linearActionMomentMap I G ω y ξ) x = 0 ↔
      fundamentalLinearMap I G V ξ x = 0 := by
  simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
  exact fderiv_linearMomentMap_apply_eq_zero_iff ω _ x

/-- *The null space of the Hessian of a component of the quadratic moment map* is the kernel of
$`\xi_V`. By {name}`TauCeti.SymplecticForm.fderiv_linearActionMomentMap_apply_eq_zero_iff` this
kernel is the critical set of $`\mu^{\xi}`, so $`\mu^{\xi}` is a Morse–Bott function: at each
critical point the null space of the Hessian is the tangent space of the critical set. -/
theorem radical_hessianQuadraticForm_linearActionMomentMap_apply [FiniteDimensional ℝ V]
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x : V) :
    (hessianQuadraticForm (fun y ↦ linearActionMomentMap I G ω y ξ) x).radical =
      LinearMap.ker (fundamentalLinearMap I G V ξ) := by
  simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
  exact radical_hessianQuadraticForm_linearMomentMap ω _ x

/-- *The Morse index of a component of the moment map of a compact action is even.* For a linear
action of a compact Lie group by linear symplectomorphisms, the Morse index of
$`\mu^{\xi}(v) = \tfrac{1}{2} \omega(\xi_V v, v)` is even at every point. -/
theorem even_morseIndex_linearActionMomentMap_apply [IsTopologicalGroup G] [CompactSpace G]
    (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w) (ξ : GroupLieAlgebra I G) (x : V) :
    Even (morseIndex (fun y ↦ linearActionMomentMap I G ω y ξ) x) := by
  -- In infinite dimensions the index of inertia is `0`.
  by_cases hV : FiniteDimensional ℝ V
  swap
  · rw [morseIndex_def, QuadraticForm.sigNeg_eq_zero_of_not_finite _ hV]
    exact .zero
  obtain ⟨J, hJ, hξ⟩ := exists_compatible_forall_isComplexLinearMap_fundamentalLinearMap (I := I) hω
  simp only [linearActionMomentMap_apply_eq_linearMomentMap ω hω]
  rw [morseIndex_def, hessianQuadraticForm_linearMomentMap,
    QuadraticForm.sigNeg_smul_of_pos _ two_pos]
  exact even_sigNeg_hamiltonianEndEquiv_symm hJ _ (hξ ξ)

/-- *The coindex of a component of the moment map of a compact action is even.* For a linear action
of a compact Lie group by linear symplectomorphisms, the positive index of inertia of the Hessian of
$`\mu^{\xi}(v) = \tfrac{1}{2} \omega(\xi_V v, v)`, the Morse index of $`-\mu^{\xi}`, is even at
every point. -/
theorem even_sigPos_hessianQuadraticForm_linearActionMomentMap_apply [IsTopologicalGroup G]
    [CompactSpace G] (hω : ∀ (g : G) (u w : V), ω (g • u) (g • w) = ω u w)
    (ξ : GroupLieAlgebra I G) (x : V) :
    Even (sigPos (hessianQuadraticForm (fun y ↦ linearActionMomentMap I G ω y ξ) x)) := by
  -- The coindex of `μ^ξ` is the Morse index of `-μ^ξ = μ^(-ξ)`.
  have h : (fun y ↦ linearActionMomentMap I G ω y (-ξ)) =
      -fun y ↦ linearActionMomentMap I G ω y ξ :=
    funext fun y ↦ map_neg (linearActionMomentMap I G ω y) ξ
  rw [← sigNeg_neg, ← hessianQuadraticForm_neg, ← h, ← morseIndex_def]
  exact even_morseIndex_linearActionMomentMap_apply I G ω hω (-ξ) x

end TauCeti.SymplecticForm
