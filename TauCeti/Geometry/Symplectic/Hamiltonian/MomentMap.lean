/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Geometry.Manifold.VectorField.InfinitesimalAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import Mathlib.Algebra.Lie.Cochain

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Moment maps of infinitesimal actions

Let $`\sigma` be a two-form on a manifold $`M` and let $`a : Z \mapsto Z_M` be an infinitesimal
action of a real Lie algebra $`\mathfrak{g}` on $`M` ({name}`TauCeti.InfinitesimalAction`). A
*moment map* of $`a` is a map $`\mu : M \to \mathfrak{g}^*` whose components
$`\mu_Z = \langle\mu, Z\rangle` are smooth functions with Hamiltonian vector fields $`Z_M`, in the
convention $`\iota_{X_f} \sigma = df`:

$`\iota_{Z_M} \sigma = d\langle\mu, Z\rangle` for every $`Z \in \mathfrak{g}`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap`). No equivariance is required, so this is the
infinitesimal notion; for the fundamental vector fields of a group action, coadjoint equivariance is
a separate condition.

This file proves the basic laws of moment maps:

* a moment map stays a moment map after adding a constant $`\nu \in \mathfrak{g}^*`, after
  restricting the action along a Lie algebra homomorphism $`\mathfrak{h} \to \mathfrak{g}`
  (composing with the dual map), and, negated, for the opposite form $`-\sigma`;
* every constant map is a moment map of the zero action
  ({forward}`TauCeti.SmoothTwoForm.isMomentMap_zero_const`), the infinitesimal action of a trivial
  group action;
* a moment map pulls back to a moment map along a smooth map relating two actions, so equivariant
  symplectomorphisms transport moment maps ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`),
  and the moment maps $`\mu` and $`\nu` of actions of one Lie algebra on two manifolds add up to the
  moment map $`(x, y) \mapsto \mu x + \nu y` of the diagonal action on the product
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.prod`);
* on a preconnected manifold any two moment maps of the same action differ by a constant, so the
  moment maps of an action are exactly the constant shifts of any one of them
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_iff_exists_eq_add`). On an arbitrary
  manifold they are exactly the shifts by locally constant maps $`M \to \mathfrak{g}^*`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_iff_exists_locallyConstant_eq_add`), and
  connectedness cannot be dropped: for $`\mathfrak{g} \ne 0`, every moment map is a constant shift
  of a given one exactly when the manifold is preconnected
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.forall_isMomentMap_exists_eq_add_iff_preconnectedSpace`).
  On two disjoint copies of a manifold, the map equal to $`\mu` on the first copy and to
  $`\mu + \nu` with $`\nu \ne 0` on the second is a moment map but no constant shift of $`\mu`;
* the sign in $`\iota_{Z_M} \sigma = d\langle\mu, Z\rangle` cannot be reversed: $`-\mu` is a moment
  map of the same action only when $`\sigma` annihilates every $`Z_M`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_neg_iff_forall_eval₂_eq_zero`), so only
  for the zero action when $`\sigma` is nondegenerate
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_neg_iff_forall_eq_zero`), and only for a
  constant $`\mu` on a preconnected manifold
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_neg_iff_forall_eq`). Equivalently, $`\mu`
  is a moment map for $`-\sigma` exactly when $`-\mu` is one for $`\sigma`
  ({forward}`TauCeti.SmoothTwoForm.isMomentMap_neg_iff`);
* a moment map is compared with a model Hamiltonian $`Q` on a symplectic vector space $`(V, \omega)`
  through a map $`f : M \to V` pulling $`\omega` back to $`\sigma`: where $`f` sends $`Z_M` to $`X`
  and $`dQ = \omega(X, \cdot)`, the component $`\mu_Z` and $`Q \circ f` have the same differential
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_sub_comp_eq_zero`);
* for a nondegenerate form on a finite-dimensional manifold, $`Z_M` is the Hamiltonian vector field
  of $`\mu_Z`, the Poisson bracket with $`\mu_Z` is the derivative along $`Z_M`, so
  $`\{\mu_Z, \mu_{Z'}\}` is $`\sigma(Z_M, Z'_M)`, and *Noether's theorem* holds: the derivative of a
  function along $`Z_M` vanishes exactly when it Poisson-commutes with $`\mu_Z`;
* for a closed nondegenerate form, $`\{\mu_Z, \mu_{Z'}\}` has Hamiltonian vector field
  $`([Z, Z'])_M`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.hamiltonianVectorField_poissonBracket`).

The *differential* $`d\mu_x : T_x M \to \mathfrak{g}^*` of a moment map
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential`) satisfies
$`\langle d\mu_x(v), Z\rangle = \sigma(Z_M x, v)`. Hence its kernel is the $`\sigma`-orthogonal
$`(\mathfrak{g} \cdot x)^{\sigma}` of the orbit tangent space
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential`) and, where $`\sigma` is
nondegenerate on a finite-dimensional manifold, its image is the annihilator $`\mathfrak{g}_x^0` of
the isotropy algebra ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_differential`). So $`d\mu_x`
is surjective exactly when $`\mathfrak{g}_x = 0`, that is, when the action is locally free at $`x`,
and the rank of $`d\mu_x` is the dimension of the orbit tangent space. These identities describe the
tangent spaces of the levels of a moment map, the starting point of symplectic reduction; the levels
themselves are closed ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isClosed_preimage_singleton`).
Along a Hamiltonian vector field $`X` of a function $`f` the differential is
$`\langle d\mu_x(X x), Z\rangle = -df_x(Z_M x)`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential_apply_of_isHamiltonianVectorField`), so
$`X` is tangent to the level at $`x` exactly when $`df_x` vanishes on every $`Z_M x`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_ker_differential_iff_of_isHamiltonianVectorField`).
Hence the moment map is conserved along the integral curves of $`X` on which $`df` vanishes on every
$`Z_M`, as it does for an invariant $`f`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isMIntegralCurveOn`). For a nondegenerate
form and a subspace $`S` of $`\mathfrak{g}`, the $`\sigma_x`-orthogonal of the orbit directions
$`S \cdot x` consists of the $`v` with $`d\mu_x(v)` vanishing on $`S`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_orthogonal_map_eval_iff`). Differentials of moment
maps related along maps $`i : Z \to M` and $`p : Z \to Q` by $`\nu' \circ p = \nu \circ i` agree:
$`d\nu'_{p(z)} \circ dp_z = d\nu_{i(z)} \circ di_z`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential_mfderiv_eq_of_comp_eq`).

The failure of a moment map to be infinitesimally equivariant is measured by its *cocycle*, the Lie
algebra $`2`-cochain $`c(Z, Z') = \sigma(Z_M, Z'_M) - \mu_{[Z, Z']}` on $`\mathfrak{g}` at each
point, with values in the trivial module $`\mathbb{R}`
({forward}`TauCeti.SmoothTwoForm.momentCocycle`). For a nondegenerate form it is
$`\{\mu_Z, \mu_{Z'}\} - \mu_{[Z, Z']}`. A constant shift $`\mu + \nu` changes it by the coboundary
$`d \nu`, and it is compatible with restriction of the action. For a closed form,
$`d(\sigma(Z_M, Z'_M)) = d\mu_{[Z, Z']}`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mvfderiv_eval₂`), so the cocycle is constant on a
preconnected manifold ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.momentCocycle_eq`), and it is a
Lie algebra $`2`-cocycle
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.momentCocycle_mem_twoCocycle`). The cocycle vanishes at
$`x` exactly when $`\sigma(Z_M x, Z'_M x) = \mu(x)([Z, Z'])` for all $`Z, Z'`
({forward}`TauCeti.SmoothTwoForm.momentCocycle_eq_zero_iff`). Then the isotropy algebra
$`\mathfrak{g}_x` lies in the coadjoint stabilizer of $`\mu(x)`, whether or not $`\mu` is a moment
map ({forward}`TauCeti.SmoothTwoForm.isotropy_le_lieAnnihilator_of_momentCocycle_eq_zero`), and for
a moment map $`d\mu_x(Z_M x) = [Z, \mu(x)]`. For a nondegenerate form, if moreover $`\mu(x)` is
coadjoint-fixed, the components of $`\mu` pairwise Poisson-commute at $`x`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero`). More generally, where the
cocycle vanishes the moment map is a Poisson map to $`\mathfrak{g}^*` with its positive Lie–Poisson
structure: functions $`f` and $`g` whose differentials at $`x` are
$`\langle d\mu_x(\cdot), Z\rangle` and $`\langle d\mu_x(\cdot), Z'\rangle` have Hamiltonian vectors
$`Z_M x` and $`Z'_M x`, and $`\{f, g\}(x) = \mu(x)([Z, Z'])`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_apply_lie_of_mvfderiv_eq`).

The first example is the linear action of the symplectic Lie algebra $`sp(V, \omega)`, the
skew-adjoint endomorphisms of a finite-dimensional symplectic vector space $`(V, \omega)`, by the
vector fields $`x \mapsto A x`. Its moment map is $`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)`
({forward}`TauCeti.SymplecticForm.isMomentMap_linearMomentMap`), and it is infinitesimally
equivariant: $`\{\mu_A, \mu_B\} = \mu_{[A, B]}`
({forward}`TauCeti.SymplecticForm.poissonBracket_linearMomentMap`).

The second example is the action of an abelian Lie algebra $`\mathfrak{g}` on $`(V, \omega)` by the
translations generated by a linear map $`\tau : \mathfrak{g} \to V`. Its moment map is
$`\mu_Z(x) = \omega(\tau Z, x)`
({forward}`TauCeti.SymplecticForm.isMomentMap_translationMomentMap`), and every moment map of this
action has the *Heisenberg cocycle* $`c(Z, Z') = \omega(\tau Z, \tau Z')`
({forward}`TauCeti.SymplecticForm.momentCocycle_translation`), so none is infinitesimally
equivariant unless $`\omega` vanishes on the image of $`\tau`.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap` σ a μ: $`\mu` is a moment map of the infinitesimal
  action $`a` for $`\sigma`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential`: the differential
  $`d\mu_x : T_x M \to \mathfrak{g}^*`.
* {forward}`TauCeti.SmoothTwoForm.momentCocycle` σ a μ x: the cocycle
  $`\sigma(Z_M, Z'_M) - \mu_{[Z, Z']}` at $`x`, a $`2`-cochain of $`\mathfrak{g}` with trivial
  coefficients.
* {forward}`TauCeti.SymplecticForm.linearMomentMap` ω: the moment map
  $`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)` of the linear action of $`sp(V, \omega)`. Its components
  are quadratic forms with polarization $`\omega(A x, y)`
  ({forward}`TauCeti.SymplecticForm.linearMomentMap_add`), so the moment equation holds along every
  line without any topology on $`V`
  ({forward}`TauCeti.SymplecticForm.hasDerivAt_linearMomentMap_add_smul`).
* {forward}`TauCeti.SymplecticForm.translationMomentMap` ω τ: the moment map
  $`\mu_Z(x) = \omega(\tau Z, x)` of a translation action.

## References

* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 22, and Lecture 23 (the kernel and image of the differential of a moment
  map, in the proof of the Marsden–Weinstein–Meyer theorem).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 5.2 (moment maps, and the cocycle measuring their failure to be equivariant).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ μ' : M → Module.Dual ℝ 𝔤}

/-- $`\mu : M \to \mathfrak{g}^*` is a *moment map* of the infinitesimal action $`a : Z \mapsto Z_M`
for the two-form {lean}`σ` when every component $`\mu_Z = (x \mapsto \mu(x)(Z))` is smooth and has
Hamiltonian vector field $`Z_M`: $`\iota_{Z_M} \sigma = d \mu_Z`. -/
structure IsMomentMap (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (μ : M → Module.Dual ℝ 𝔤) : Prop where
  /-- Each component of a moment map is smooth. -/
  contMDiff : ∀ Z, ContMDiff I 𝓘(ℝ) ∞ fun x ↦ μ x Z
  /-- The generated vector field $`Z_M` is a Hamiltonian vector field of the component $`\mu_Z`. -/
  isHamiltonianVectorField : ∀ Z, σ.IsHamiltonianVectorField (fun x ↦ μ x Z) (a Z)

/-- The defining conditions of a moment map, componentwise. -/
theorem isMomentMap_iff :
    σ.IsMomentMap a μ ↔ ∀ Z, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ μ x Z) ∧
      σ.IsHamiltonianVectorField (fun x ↦ μ x Z) (a Z) :=
  ⟨fun h Z ↦ ⟨h.contMDiff Z, h.isHamiltonianVectorField Z⟩,
    fun h ↦ ⟨fun Z ↦ (h Z).1, fun Z ↦ (h Z).2⟩⟩

/-- *Constant moment maps of the zero action.* Every constant map $`M \to \mathfrak{g}^*` is a
moment map of the zero infinitesimal action, for every two-form, since its components have zero
differential. The zero action is the infinitesimal action of a trivial group action
({name (scope := "TauCeti.Geometry.Lie.FundamentalVectorField")}`TauCeti.InfinitesimalAction.fundamental_eq_zero_of_forall_smul_eq`).
-/
theorem isMomentMap_zero_const (ν : Module.Dual ℝ 𝔤) : σ.IsMomentMap 0 fun _ ↦ ν where
  contMDiff _ := contMDiff_const
  isHamiltonianVectorField Z := by
    rw [InfinitesimalAction.zero_apply]
    exact σ.isHamiltonianVectorField_const (ν Z)

namespace IsMomentMap

/-- The defining identity of a moment map: $`\sigma(Z_M x, v) = d \mu_Z (v)`. -/
theorem eval₂_apply (h : σ.IsMomentMap a μ) (Z : 𝔤) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (a Z x) v = mvfderiv I (fun y ↦ μ y Z) x v :=
  isHamiltonianVectorField_iff.1 (h.isHamiltonianVectorField Z) x v

/-- The components of a moment map are differentiable. -/
theorem mdifferentiableAt (h : σ.IsMomentMap a μ) (Z : 𝔤) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x :=
  (h.contMDiff Z).mdifferentiableAt (by simp)

/-- *A moment map is continuous* into the dual $`\mathfrak{g}^*` of a finite-dimensional Lie
algebra, with its module topology: in a basis $`b` of {lean}`𝔤`,
$`\mu(x) = \sum_i \mu(x)(b_i) \cdot b^*_i` has smooth coefficients. -/
protected theorem continuous [FiniteDimensional ℝ 𝔤] [TopologicalSpace (Module.Dual ℝ 𝔤)]
    [IsModuleTopology ℝ (Module.Dual ℝ 𝔤)] (h : σ.IsMomentMap a μ) : Continuous μ := by
  have := IsModuleTopology.toContinuousAdd ℝ (Module.Dual ℝ 𝔤)
  let b := Module.finBasis ℝ 𝔤
  have hμ : μ = fun x ↦ ∑ i, μ x (b i) • b.coord i :=
    funext fun x ↦ (b.sum_dual_apply_smul_coord (μ x)).symm
  rw [hμ]
  exact continuous_finsetSum _ fun i _ ↦ (h.contMDiff (b i)).continuous.smul continuous_const

/-- *The levels of a moment map are closed.* The level $`\mu^{-1}(c)` is the intersection of the
levels $`\mu_Z^{-1}(c Z)` of the continuous components. -/
theorem isClosed_preimage_singleton (h : σ.IsMomentMap a μ) (c : Module.Dual ℝ 𝔤) :
    IsClosed (μ ⁻¹' {c}) := by
  have : μ ⁻¹' {c} = ⋂ Z, {x | μ x Z = c Z} := by
    ext x
    simp [LinearMap.ext_iff]
  rw [this]
  exact isClosed_iInter fun Z ↦ isClosed_eq (h.contMDiff Z).continuous continuous_const

/-- Adding a locally constant map $`\nu : M \to \mathfrak{g}^*` to a moment map gives a moment map
of the same action, since the components of {lean}`ν` have zero differential. On a disconnected
manifold these are more than the constant shifts of
{forward}`TauCeti.SmoothTwoForm.IsMomentMap.add_const`. -/
theorem add_locallyConstant (h : σ.IsMomentMap a μ) (ν : LocallyConstant M (Module.Dual ℝ 𝔤)) :
    σ.IsMomentMap a fun x ↦ μ x + ν x where
  contMDiff Z := by
    simp only [LinearMap.add_apply]
    exact (h.contMDiff Z).add (ν.isLocallyConstant.comp fun f ↦ f Z).contMDiff
  isHamiltonianVectorField Z := isHamiltonianVectorField_iff.2 fun x v ↦ by
    have hν : IsLocallyConstant fun y ↦ ν y Z := ν.isLocallyConstant.comp fun f ↦ f Z
    simp only [LinearMap.add_apply]
    rw [mvfderiv_fun_add (h.mdifferentiableAt Z x)
        ((hν.contMDiff (n := 1)).mdifferentiableAt one_ne_zero),
      hν.mvfderiv_eq_zero, add_zero, h.eval₂_apply]

/-- Adding a constant $`\nu \in \mathfrak{g}^*` to a moment map gives a moment map of the same
action. -/
theorem add_const (h : σ.IsMomentMap a μ) (ν : Module.Dual ℝ 𝔤) :
    σ.IsMomentMap a fun x ↦ μ x + ν :=
  h.add_locallyConstant (LocallyConstant.const M ν)

/-- The negative of a moment map for {lean}`σ` is a moment map of the same action for the opposite
form $`-\sigma`. -/
theorem neg (h : σ.IsMomentMap a μ) : (-σ).IsMomentMap a fun x ↦ -μ x where
  contMDiff Z := by
    simp only [LinearMap.neg_apply]
    exact (h.contMDiff Z).neg
  isHamiltonianVectorField Z := isHamiltonianVectorField_iff.2 fun x v ↦ by
    simp only [LinearMap.neg_apply]
    rw [mvfderiv_fun_neg, SmoothBundleForm.eval₂_neg, h.eval₂_apply, _root_.neg_apply]

/-- A real multiple $`c \cdot \mu` of a moment map for {lean}`σ` is a moment map of the same action
for the form $`c \cdot \sigma`. -/
theorem smul (h : σ.IsMomentMap a μ) (c : ℝ) : (c • σ).IsMomentMap a fun x ↦ c • μ x where
  contMDiff Z := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact contMDiff_const.mul (h.contMDiff Z)
  isHamiltonianVectorField Z := isHamiltonianVectorField_iff.2 fun x v ↦ by
    simp only [LinearMap.smul_apply]
    rw [mvfderiv_const_smul (h.mdifferentiableAt Z x) c, SmoothForm.eval₂_smul, h.eval₂_apply,
      _root_.smul_apply]

/-- *Restriction of moment maps.* Along a Lie algebra homomorphism
$`f : \mathfrak{h} \to \mathfrak{g}`, for instance the inclusion of a Lie subalgebra, a moment map
{lean}`μ` of {lean}`a` gives the moment map $`x \mapsto \mu x \circ f` of the restricted action
$`Z \mapsto (f Z)_M`. -/
theorem comp {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℝ 𝔥] (h : σ.IsMomentMap a μ)
    (f : 𝔥 →ₗ⁅ℝ⁆ 𝔤) :
    σ.IsMomentMap (a.comp f) fun x ↦ (μ x).comp (f : 𝔥 →ₗ[ℝ] 𝔤) where
  contMDiff Z := h.contMDiff (f Z)
  isHamiltonianVectorField Z := by
    simpa only [InfinitesimalAction.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap]
      using h.isHamiltonianVectorField (f Z)

/-- *Transport of moment maps.* Let a smooth map $`\varphi : M' \to M` relate an infinitesimal
action {lean}`a'` on {lean}`M'` to {lean}`a`, that is $`d\varphi(Z_{M'} x) = Z_M(\varphi(x))`. Then
$`\mu \circ \varphi` is a moment map of {lean}`a'` for the pullback $`\varphi^* \sigma`. For
instance, an equivariant symplectomorphism carries moment maps to moment maps. -/
theorem mpullback {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {a' : InfinitesimalAction 𝔤 I' M'}
    (h : σ.IsMomentMap a μ) {φ : M' → M} (hφ : ContMDiff I' I ∞ φ)
    (hφa : ∀ Z x, mfderiv I' I φ x (a' Z x) = a Z (φ x)) :
    IsMomentMap (SmoothForm.mpullback φ hφ σ) a' (μ ∘ φ) where
  contMDiff Z := (h.contMDiff Z).comp hφ
  isHamiltonianVectorField Z :=
    (h.isHamiltonianVectorField Z).mpullback hφ (fun x ↦ h.mdifferentiableAt Z (φ x)) (hφa Z)

/-- *Moment maps of products.* If {lean}`μ` and {lean}`ν` are moment maps of infinitesimal actions
of the same Lie algebra on $`(M, \sigma)` and on $`(N, \tau)`, then $`(x, y) \mapsto \mu x + \nu y`
is a moment map of the diagonal action on $`M \times N` for the product form
$`\operatorname{pr}_1^* \sigma + \operatorname{pr}_2^* \tau`. -/
theorem prod {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [CompleteSpace E] [CompleteSpace F] {τ : SmoothTwoForm J N}
    {b : InfinitesimalAction 𝔤 J N} {ν : N → Module.Dual ℝ 𝔤} (h : σ.IsMomentMap a μ)
    (h' : τ.IsMomentMap b ν) :
    (σ.prod τ).IsMomentMap (a.prod b) fun p ↦ μ p.1 + ν p.2 where
  contMDiff Z := ((h.contMDiff Z).comp contMDiff_fst).add ((h'.contMDiff Z).comp contMDiff_snd)
  isHamiltonianVectorField Z := by
    simpa only [LinearMap.add_apply, InfinitesimalAction.prod_apply] using
      (h.isHamiltonianVectorField Z).prod (h'.isHamiltonianVectorField Z) (h.mdifferentiableAt Z)
        (h'.mdifferentiableAt Z)

/-- *Moment maps along a symplectic map relating the actions.* Let $`\varphi : M \to N` be
differentiable at {lean}`x`, pull {lean}`τ` back to {lean}`σ` at {lean}`x`, and send $`Z_M(x)` to
$`Z_N(\varphi x)` for every {lean}`Z`. Then for moment maps {lean}`μ` of $`(M, \sigma)` and
{lean}`μ'` of $`(N, \tau)`, the components of $`\mu' \circ \varphi` and {lean}`μ` have the same
differential at {lean}`x`. -/
theorem mfderiv_comp_sub_eq_zero {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {τ : SmoothTwoForm I' N}
    {b : InfinitesimalAction 𝔤 I' N} {μ' : N → Module.Dual ℝ 𝔤} (h : σ.IsMomentMap a μ)
    (h' : τ.IsMomentMap b μ') {φ : M → N} {x : M} (hφ : MDifferentiableAt I I' φ x)
    (hφa : ∀ Z, mfderiv I I' φ x (a Z x) = b Z (φ x))
    (hφσ : ∀ v w : TangentSpace I x,
      τ.eval₂ (φ x) (mfderiv I I' φ x v) (mfderiv I I' φ x w) = σ.eval₂ x v w)
    (Z : 𝔤) : mfderiv I 𝓘(ℝ) (fun y ↦ μ' (φ y) Z - μ y Z) x = 0 := by
  have hcomp : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ' (φ y) Z) x :=
    (h'.mdifferentiableAt Z (φ x)).comp x hφ
  rw [← mvfderiv_eq_zero_iff, mvfderiv_fun_sub hcomp (h.mdifferentiableAt Z x), sub_eq_zero]
  ext v
  rw [← h.eval₂_apply, ← hφσ, hφa, h'.eval₂_apply]
  exact mvfderiv_comp_apply (g := fun z ↦ μ' z Z) x (h'.mdifferentiableAt Z (φ x)) hφ v

/-- Two moment maps of the same action have components differing by functions with vanishing
differential. -/
theorem mfderiv_sub_eq_zero (h : σ.IsMomentMap a μ) (h' : σ.IsMomentMap a μ') (Z : 𝔤)
    (x : M) : mfderiv I 𝓘(ℝ) (fun y ↦ μ' y Z - μ y Z) x = 0 :=
  h.mfderiv_comp_sub_eq_zero h' mdifferentiableAt_id (fun Z ↦ by rw [mfderiv_id]; rfl)
    (fun v w ↦ by rw [mfderiv_id]; rfl) Z

/-- *Comparing a moment map with a model Hamiltonian.* Let $`f : M \to V` be differentiable at
{lean}`x` and pull a symplectic form {lean}`ω₀` on {lean}`V` back to {lean}`σ` at {lean}`x`, let
{lean}`f` send $`Z_M(x)` to {lean}`X`, and let $`Q : V \to \mathbb{R}` be differentiable at
{lean}`f x` with differential $`\omega_0(X, \cdot)`. Then the component $`\mu_Z` of a moment map and
$`Q \circ f` have the same differential at {lean}`x`. -/
theorem mfderiv_sub_comp_eq_zero (h : σ.IsMomentMap a μ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ω₀ : SymplecticForm V} {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hform : ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = ω₀ (mvfderiv I f x v) (mvfderiv I f x w))
    {Z : 𝔤} {X : V} (hgen : mfderiv I 𝓘(ℝ, V) f x (a Z x) = X) {Q : V → ℝ}
    (hQ : DifferentiableAt ℝ Q (f x)) (hdQ : ∀ u, fderiv ℝ Q (f x) u = ω₀ X u) :
    MDifferentiableAt I 𝓘(ℝ) ((fun y ↦ μ y Z) - Q ∘ f) x ∧
      mfderiv I 𝓘(ℝ) ((fun y ↦ μ y Z) - Q ∘ f) x = 0 := by
  have hQf : MDifferentiableAt I 𝓘(ℝ) (Q ∘ f) x := hQ.comp_mdifferentiableAt hf
  refine ⟨(h.mdifferentiableAt Z x).sub hQf, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hμv : mvfderiv I (fun y ↦ μ y Z) x v = ω₀ X (mvfderiv I f x v) := by
    rw [← h.eval₂_apply, hform, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x (a Z x),
      NormedSpace.fromTangentSpace_apply, hgen]
  have hQv : mvfderiv I (Q ∘ f) x v = ω₀ X (mvfderiv I f x v) := by
    rw [mvfderiv_comp_apply_of_differentiableAt hQ hf, hdQ]
  have hsub := DFunLike.congr_fun (mvfderiv_sub (h.mdifferentiableAt Z x) hQf) v
  rw [sub_apply, hμv, hQv, sub_self] at hsub
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  exact hsub

/-- *Uniqueness of moment maps up to constants.* On a preconnected manifold, the moment maps of an
infinitesimal action are exactly the shifts $`x \mapsto \mu x + \nu` of any one moment map {lean}`μ`
by constants $`\nu \in \mathfrak{g}^*`. -/
theorem isMomentMap_iff_exists_eq_add [PreconnectedSpace M] (h : σ.IsMomentMap a μ) :
    σ.IsMomentMap a μ' ↔ ∃ ν : Module.Dual ℝ 𝔤, μ' = fun x ↦ μ x + ν := by
  refine ⟨fun h' ↦ ?_, fun ⟨ν, hν⟩ ↦ hν ▸ h.add_const ν⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
  refine ⟨μ' x₀ - μ x₀, funext fun x ↦ LinearMap.ext fun Z ↦ ?_⟩
  have hc : μ' x Z - μ x Z = μ' x₀ Z - μ x₀ Z :=
    MDifferentiable.apply_eq_of_mfderiv_eq_zero
      (fun y ↦ (h'.mdifferentiableAt Z y).sub (h.mdifferentiableAt Z y))
      (h.mfderiv_sub_eq_zero h' Z) x x₀
  rw [LinearMap.add_apply, LinearMap.sub_apply, ← hc]
  ring

/-- *Uniqueness of moment maps on an arbitrary manifold.* The moment maps of an infinitesimal action
are exactly the shifts $`x \mapsto \mu x + \nu x` of any one moment map {lean}`μ` by locally
constant maps $`\nu : M \to \mathfrak{g}^*`. Two moment maps have components differing by functions
with zero differential, which are constant on each connected component, and the components of a
manifold are open. On a preconnected manifold the shifts are constant
({name}`isMomentMap_iff_exists_eq_add`). -/
theorem isMomentMap_iff_exists_locallyConstant_eq_add (h : σ.IsMomentMap a μ) :
    σ.IsMomentMap a μ' ↔ ∃ ν : LocallyConstant M (Module.Dual ℝ 𝔤), μ' = fun x ↦ μ x + ν x := by
  refine ⟨fun h' ↦ ?_, fun ⟨ν, hν⟩ ↦ hν ▸ h.add_locallyConstant ν⟩
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have hc (Z : 𝔤) : IsLocallyConstant fun x ↦ μ' x Z - μ x Z :=
    MDifferentiable.isLocallyConstant_of_mfderiv_eq_zero
      (fun y ↦ (h'.mdifferentiableAt Z y).sub (h.mdifferentiableAt Z y))
      (h.mfderiv_sub_eq_zero h' Z)
  refine ⟨⟨fun x ↦ μ' x - μ x, IsLocallyConstant.of_constant_on_connected_components
    fun x y hy ↦ LinearMap.ext fun Z ↦ ?_⟩, funext fun x ↦ ?_⟩
  · simpa using (hc Z).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
      mem_connectedComponent
  · simp

/-- *Connectedness cannot be dropped from the uniqueness of moment maps.* Let {lean}`μ` be a moment
map of an action of a nonzero Lie algebra {lean}`𝔤`. Every moment map of the action is a constant
shift of {lean}`μ` exactly when {lean}`M` is preconnected. Otherwise {lean}`M` has a clopen subset
$`U` other than $`\emptyset` and {lean}`M`, and for a covector $`\nu \ne 0` the map equal to
$`\mu + \nu` on $`U` and to {lean}`μ` off $`U` is a moment map which is no constant shift of
{lean}`μ`. -/
theorem forall_isMomentMap_exists_eq_add_iff_preconnectedSpace [Nontrivial 𝔤]
    (h : σ.IsMomentMap a μ) :
    (∀ μ', σ.IsMomentMap a μ' → ∃ ν : Module.Dual ℝ 𝔤, μ' = fun x ↦ μ x + ν) ↔
      PreconnectedSpace M := by
  refine ⟨fun hμ ↦ preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_,
    fun _ μ' h' ↦ h.isMomentMap_iff_exists_eq_add.1 h'⟩
  obtain ⟨Z, hZ⟩ := exists_ne (0 : 𝔤)
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Module.Dual ℝ 𝔤, ν₀ Z ≠ 0 := by
    by_contra! h0
    exact hZ ((Module.forall_dual_apply_eq_zero_iff ℝ Z).1 h0)
  -- The shift by `ν₀` on `U` is a constant shift by some `ν`; comparing at a point of `U` and at
  -- a point off `U` gives `ν = ν₀` and `ν = 0`.
  obtain ⟨ν, hν⟩ := hμ _ (h.add_locallyConstant ((LocallyConstant.const M ν₀).indicator hU))
  have hval (x : M) : U.indicator (Function.const M ν₀) x = ν := by
    simpa [LocallyConstant.indicator_apply] using congrFun hν x
  rw [or_iff_not_imp_left, ← Ne, Set.ne_empty_iff_nonempty, Set.eq_univ_iff_forall]
  rintro ⟨x, hx⟩ y
  by_contra hy
  have hx' := hval x
  have hy' := hval y
  rw [Set.indicator_of_mem hx, Function.const_apply] at hx'
  rw [Set.indicator_of_notMem hy] at hy'
  exact hν₀ (by rw [hx', ← hy', LinearMap.zero_apply])

/-- *The opposite sign of a moment map.* If {lean}`μ` is a moment map, then $`-\mu` is a moment map
of the same action exactly when {lean}`σ` annihilates every generated vector field:
$`\sigma(Z_M x, v) = 0` for all $`Z`, $`x` and $`v`. Indeed $`\iota_{Z_M} \sigma` is both $`d \mu_Z`
and $`d (-\mu_Z) = -d \mu_Z`. -/
theorem isMomentMap_neg_iff_forall_eval₂_eq_zero (h : σ.IsMomentMap a μ) :
    (σ.IsMomentMap a fun x ↦ -μ x) ↔
      ∀ Z x (v : TangentSpace I x), SmoothBundleForm.eval₂ σ x (a Z x) v = 0 := by
  refine ⟨fun h' Z x v ↦ ?_, fun h0 ↦ ⟨fun Z ↦ ?_, fun Z ↦ isHamiltonianVectorField_iff.2 ?_⟩⟩
  · have h1 := h'.eval₂_apply Z x v
    simp only [LinearMap.neg_apply] at h1
    rw [mvfderiv_fun_neg, _root_.neg_apply, ← h.eval₂_apply] at h1
    linarith
  · simp only [LinearMap.neg_apply]
    exact (h.contMDiff Z).neg
  · intro x v
    simp only [LinearMap.neg_apply]
    rw [mvfderiv_fun_neg, _root_.neg_apply, ← h.eval₂_apply, h0, neg_zero]

/-- *For a nondegenerate form, the opposite sign of a moment map is a moment map only of the zero
action.* If {lean}`μ` is a moment map for a nondegenerate {lean}`σ`, then $`-\mu` is a moment map of
the same action exactly when every generated vector field $`Z_M` vanishes. -/
theorem isMomentMap_neg_iff_forall_eq_zero (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) :
    (σ.IsMomentMap a fun x ↦ -μ x) ↔ ∀ Z x, a Z x = 0 := by
  rw [h.isMomentMap_neg_iff_forall_eval₂_eq_zero]
  refine ⟨fun h0 Z x ↦ isNondegenerate_iff_separatingLeft.1 hσ x _ (h0 Z x), fun h0 Z x v ↦ ?_⟩
  rw [h0, SmoothBundleForm.eval₂_zero_left]

/-- *On a preconnected manifold, the opposite sign of a moment map is a moment map only of a
constant one.* If {lean}`μ` is a moment map, then $`-\mu` is a moment map of the same action exactly
when {lean}`μ` is constant. Connectedness is needed: on a disconnected manifold a locally constant
{lean}`μ` and its negative are both moment maps of the zero action. -/
theorem isMomentMap_neg_iff_forall_eq [PreconnectedSpace M] (h : σ.IsMomentMap a μ) :
    (σ.IsMomentMap a fun x ↦ -μ x) ↔ ∀ x y, μ x = μ y := by
  rw [h.isMomentMap_iff_exists_eq_add]
  refine ⟨fun ⟨ν, hν⟩ x y ↦ LinearMap.ext fun Z ↦ ?_, fun hμ ↦ ?_⟩
  · have hx := LinearMap.congr_fun (congrFun hν x) Z
    have hy := LinearMap.congr_fun (congrFun hν y) Z
    simp only [LinearMap.neg_apply, LinearMap.add_apply] at hx hy
    linarith
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
    exact ⟨-(μ x₀ + μ x₀), funext fun x ↦ by rw [hμ x x₀]; abel⟩

section Nondegenerate

variable [FiniteDimensional ℝ E]

/-- For a nondegenerate form, the vector field $`Z_M` generated by {lean}`Z` is the Hamiltonian
vector field of the component $`\mu_Z`. -/
theorem hamiltonianVectorField_eq (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) (Z : 𝔤) :
    σ.hamiltonianVectorField (fun x ↦ μ x Z) = a Z :=
  (hσ.isHamiltonianVectorField_iff_eq.1 (h.isHamiltonianVectorField Z)).symm

/-- The Poisson bracket $`\{f, \mu_Z\}` is the derivative of {lean}`f` along the generated vector
field $`Z_M`. -/
theorem poissonBracket_eq_mvfderiv (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) (f : M → ℝ)
    (Z : 𝔤) (x : M) :
    σ.poissonBracket f (fun y ↦ μ y Z) x = mvfderiv I f x (a Z x) := by
  rw [σ.poissonBracket_eq_mvfderiv, h.hamiltonianVectorField_eq hσ]

/-- The Poisson bracket $`\{\mu_Z, f\}` is minus the derivative of {lean}`f` along the generated
vector field $`Z_M`. -/
theorem poissonBracket_eq_neg_mvfderiv (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) (f : M → ℝ)
    (Z : 𝔤) (x : M) :
    σ.poissonBracket (fun y ↦ μ y Z) f x = -mvfderiv I f x (a Z x) := by
  rw [← neg_poissonBracket, h.poissonBracket_eq_mvfderiv hσ]

/-- The Poisson bracket of two components of a moment map is the form evaluated on the generated
vector fields: $`\{\mu_Z, \mu_{Z'}\} = \sigma(Z_M, Z'_M)`. -/
theorem poissonBracket_eq_eval₂ (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) (Z Z' : 𝔤)
    (x : M) :
    σ.poissonBracket (fun y ↦ μ y Z) (fun y ↦ μ y Z') x =
      SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) := by
  rw [h.poissonBracket_eq_mvfderiv hσ, h.eval₂_apply]

/-- *Noether's theorem.* The derivative of a function {lean}`f` along the generated vector field
$`Z_M` vanishes exactly when {lean}`f` Poisson-commutes with the component $`\mu_Z` of a moment map.
-/
theorem poissonBracket_eq_zero_iff (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (f : M → ℝ) (Z : 𝔤) :
    σ.poissonBracket (fun y ↦ μ y Z) f = 0 ↔ ∀ x, mvfderiv I f x (a Z x) = 0 := by
  simp only [funext_iff, Pi.zero_apply, h.poissonBracket_eq_neg_mvfderiv hσ, neg_eq_zero]

/-- For a closed nondegenerate form, the Poisson bracket $`\{\mu_Z, \mu_{Z'}\}` of two components of
a moment map has Hamiltonian vector field $`([Z, Z'])_M`, the same as the component
$`\mu_{[Z, Z']}`. -/
theorem hamiltonianVectorField_poissonBracket (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (hσc : σ.IsClosed) (Z Z' : 𝔤) :
    σ.hamiltonianVectorField (σ.poissonBracket (fun x ↦ μ x Z) (fun x ↦ μ x Z')) = a ⁅Z, Z'⁆ := by
  rw [hσ.hamiltonianVectorField_poissonBracket hσc ((h.contMDiff Z).of_le (by simp))
    ((h.contMDiff Z').of_le (by simp)), h.hamiltonianVectorField_eq hσ,
    h.hamiltonianVectorField_eq hσ, a.map_lie]

end Nondegenerate

/-! ### The differential of a moment map -/

/-- The *differential* $`d\mu_x : T_x M \to \mathfrak{g}^*` of a moment map at {lean}`x`, sending a
tangent vector $`v` to $`Z \mapsto d\mu_Z(v)`. It is linear in $`Z` because the moment map identity
computes it as $`d\mu_Z(v) = \sigma(Z_M x, v)`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.differential_apply_eq_eval₂`).
-/
def differential (h : σ.IsMomentMap a μ) (x : M) : TangentSpace I x →ₗ[ℝ] Module.Dual ℝ 𝔤 :=
  LinearMap.mk₂ ℝ (fun v Z ↦ mvfderiv I (fun y ↦ μ y Z) x v)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun v Z Z' ↦ by
      rw [← h.eval₂_apply, ← h.eval₂_apply, ← h.eval₂_apply, map_add, Pi.add_apply,
        SmoothBundleForm.eval₂_add_left])
    (fun c v Z ↦ by
      rw [← h.eval₂_apply, ← h.eval₂_apply, map_smul, Pi.smul_apply,
        SmoothBundleForm.eval₂_smul_left])

@[simp]
theorem differential_apply (h : σ.IsMomentMap a μ) (x : M) (v : TangentSpace I x) (Z : 𝔤) :
    h.differential x v Z = mvfderiv I (fun y ↦ μ y Z) x v :=
  (rfl)

/-- The *moment-map differential identity*: $`\langle d\mu_x(v), Z\rangle = \sigma(Z_M x, v)`. -/
theorem differential_apply_eq_eval₂ (h : σ.IsMomentMap a μ) (x : M) (v : TangentSpace I x)
    (Z : 𝔤) : h.differential x v Z = SmoothBundleForm.eval₂ σ x (a Z x) v :=
  (h.eval₂_apply Z x v).symm

/-- The differential of a moment map at {lean}`x` is the transpose of the orbit map
$`Z \mapsto Z_M(x)` composed with the contraction $`v \mapsto \sigma(\cdot, v)` of the form. -/
theorem differential_eq (h : σ.IsMomentMap a μ) (x : M) :
    h.differential x = (a.eval x).dualMap ∘ₗ (σ.bilinFormAt x).flip := by
  ext v Z
  simp [h.differential_apply_eq_eval₂]

/-- Two moment maps of the same action have the same differential, since both differentials are
computed by the moment-map identity $`\langle d\mu_x(v), Z\rangle = \sigma(Z_M x, v)`. -/
theorem differential_eq_differential (h : σ.IsMomentMap a μ) (h' : σ.IsMomentMap a μ') :
    h.differential = h'.differential := by
  funext x
  ext v Z
  rw [h.differential_apply_eq_eval₂, h'.differential_apply_eq_eval₂]

/-- Shifting a moment map by a constant $`\nu \in \mathfrak{g}^*` does not change its differential.
-/
@[simp]
theorem differential_add_const (h : σ.IsMomentMap a μ) (ν : Module.Dual ℝ 𝔤) :
    (h.add_const ν).differential = h.differential :=
  (h.add_const ν).differential_eq_differential h

/-- *Differentials of related moment maps.* Let $`i : Z \to M` and $`p : Z \to Q`. If {lean}`ν` and
{lean}`ν'` are moment maps on {lean}`M` and on {lean}`Q` with $`\nu' \circ p = \nu \circ i`, then
their differentials agree along {lean}`Z`: $`d\nu'_{p(z)}(dp(v)) = d\nu_{i(z)}(di(v))` for every
tangent vector {lean}`v` of {lean}`Z` at {lean}`z`. For the moment map of a symmetry descended to a
reduced space, this computes the differential of the reduced moment map; for
$`p = \operatorname{id}`, it is the chain rule $`d\nu'_z = d\nu_{i(z)} \circ di_z` for
$`\nu' = \nu \circ i`. -/
theorem differential_mfderiv_eq_of_comp_eq {E' H' Q E₀ H₀ Z : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q]
    [ChartedSpace H' Q] [IsManifold J ∞ Q] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace Z] [ChartedSpace H₀ Z]
    {η : SmoothTwoForm J Q} {b : InfinitesimalAction 𝔤 J Q} {ν : M → Module.Dual ℝ 𝔤}
    {ν' : Q → Module.Dual ℝ 𝔤} {i : Z → M} {p : Z → Q}
    (hν : σ.IsMomentMap a ν) (hν' : η.IsMomentMap b ν') (hνν' : ν' ∘ p = ν ∘ i) (z : Z)
    (hi : MDifferentiableAt I₀ I i z) (hp : MDifferentiableAt I₀ J p z) (v : TangentSpace I₀ z) :
    hν'.differential (p z) (mfderiv I₀ J p z v) = hν.differential (i z) (mfderiv I₀ I i z v) := by
  ext ξ
  have hcomp : (fun q ↦ ν' q ξ) ∘ p = (fun x ↦ ν x ξ) ∘ i :=
    funext fun y ↦ congrArg (· ξ) (congrFun hνν' y)
  rw [differential_apply, differential_apply,
    ← mvfderiv_comp_apply z (hν'.mdifferentiableAt ξ (p z)) hp, hcomp,
    mvfderiv_comp_apply z (hν.mdifferentiableAt ξ (i z)) hi]

/-- *Regular values transfer between moment maps along an inclusion of levels.* Two moment maps of
the same action have the same differential, so if the level $`\mu^{-1}(c)` lies in the level
$`\mu'^{-1}(c')` and {lean}`c'` is a regular value of {lean}`μ'`, then {lean}`c` is a regular value
of {lean}`μ`. -/
theorem forall_differential_surjective_of_forall_eq_imp (h : σ.IsMomentMap a μ)
    (h' : σ.IsMomentMap a μ') {c c' : Module.Dual ℝ 𝔤} (hlevel : ∀ x, μ x = c → μ' x = c')
    (hreg' : ∀ x, μ' x = c' → Function.Surjective (h'.differential x)) :
    ∀ x, μ x = c → Function.Surjective (h.differential x) := fun x hx ↦
  h'.differential_eq_differential h ▸ hreg' x (hlevel x hx)

/-- The differential of the moment map $`x \mapsto \mu x \circ f` of an action restricted along a
Lie algebra homomorphism $`f : \mathfrak{h} \to \mathfrak{g}` is the differential of {lean}`μ`
composed with {lean}`f`. -/
@[simp]
theorem differential_comp_apply {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℝ 𝔥]
    (h : σ.IsMomentMap a μ) (f : 𝔥 →ₗ⁅ℝ⁆ 𝔤) (x : M) (v : TangentSpace I x) :
    (h.comp f).differential x v = (h.differential x v).comp (f : 𝔥 →ₗ[ℝ] 𝔤) :=
  (rfl)

/-- The level tangent space $`\ker d\mu_x` of a moment map lies in that of its restriction along a
Lie algebra homomorphism. -/
theorem ker_differential_le_ker_differential_comp {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℝ 𝔥]
    (h : σ.IsMomentMap a μ) (f : 𝔥 →ₗ⁅ℝ⁆ 𝔤) (x : M) :
    LinearMap.ker (h.differential x) ≤ LinearMap.ker ((h.comp f).differential x) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [h.differential_comp_apply, hv, LinearMap.zero_comp]

/-- The kernel of the differential of a moment map at {lean}`x` is the {lean}`σ`-orthogonal of the
orbit tangent space: $`\ker d\mu_x = (\mathfrak{g} \cdot x)^{\sigma}`. -/
theorem ker_differential (h : σ.IsMomentMap a μ) (x : M) :
    LinearMap.ker (h.differential x) = (σ.bilinFormAt x).orthogonal (a.orbitTangent x) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.ext_iff,
    InfinitesimalAction.mem_orbitTangent_iff, forall_exists_index, forall_apply_eq_imp_iff,
    SmoothForm.bilinFormAt_apply, h.differential_apply_eq_eval₂, LinearMap.zero_apply]

/-- A tangent vector {lean}`v` lies in the $`\sigma_x`-orthogonal of the orbit directions
$`S \cdot x` of a subspace {lean}`S` of {lean}`𝔤` exactly when $`d\mu_x(v)` vanishes on {lean}`S`:
the subspace version of {name}`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential`. -/
theorem mem_orthogonal_map_eval_iff (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) {x : M}
    {S : Submodule ℝ 𝔤} {v : TangentSpace I x} :
    v ∈ (hσ.symplecticFormAt x).orthogonal (S.map (a.eval x)) ↔
      ∀ Z ∈ S, h.differential x v Z = 0 := by
  simp only [SymplecticForm.mem_orthogonal_iff, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, IsNondegenerate.symplecticFormAt_apply,
    InfinitesimalAction.eval_apply, h.differential_apply_eq_eval₂]

/-- The differential of a moment map along a Hamiltonian vector field {lean}`X` of {lean}`f`:
$`\langle d\mu_x(X x), Z\rangle = -df_x(Z_M x)`. -/
theorem differential_apply_of_isHamiltonianVectorField (h : σ.IsMomentMap a μ) {f : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X) (x : M) (Z : 𝔤) :
    h.differential x (X x) Z = -mvfderiv I f x (a Z x) := by
  rw [h.differential_apply_eq_eval₂, SmoothBundleForm.eval₂_swap,
    isHamiltonianVectorField_iff.1 hX x (a Z x)]

/-- *Noether's theorem at a point.* A Hamiltonian vector field {lean}`X` of {lean}`f` is tangent to
the level of a moment map at {lean}`x`, $`X x \in \ker d\mu_x`, exactly when the derivative of
{lean}`f` at {lean}`x` vanishes along every generated vector field $`Z_M`. -/
theorem mem_ker_differential_iff_of_isHamiltonianVectorField (h : σ.IsMomentMap a μ)
    {f : M → ℝ} {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X) (x : M) :
    X x ∈ LinearMap.ker (h.differential x) ↔ ∀ Z, mvfderiv I f x (a Z x) = 0 := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff,
    h.differential_apply_of_isHamiltonianVectorField hX, LinearMap.zero_apply, neg_eq_zero]

/-- *Noether's theorem along integral curves.* Let {lean}`X` be a Hamiltonian vector field of
{lean}`f` and let {lean}`γ` be an integral curve of {lean}`X` on a preconnected set {lean}`s` of
times. If at every time in {lean}`s` the derivative of {lean}`f` vanishes along every generated
vector field $`Z_M`, as when {lean}`f` is invariant, then the moment map is constant along {lean}`γ`
on {lean}`s`. -/
theorem apply_eq_of_isMIntegralCurveOn (h : σ.IsMomentMap a μ) {f : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X) {γ : ℝ → M}
    {s : Set ℝ} (hs : IsPreconnected s) (hγ : IsMIntegralCurveOn γ X s)
    (hf : ∀ t ∈ s, ∀ Z, mvfderiv I f (γ t) (a Z (γ t)) = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : μ (γ t) = μ (γ t₀) := by
  ext Z
  refine hγ.apply_eq_of_mvfderiv_apply_eq_zero (f := fun x ↦ μ x Z) hs
    (fun u _ ↦ h.mdifferentiableAt Z (γ u)) (fun u hu ↦ ?_) ht₀ ht
  rw [← h.differential_apply, h.differential_apply_of_isHamiltonianVectorField hX, hf u hu Z,
    neg_zero]

/-- At a point where the form is nondegenerate, the image of the differential of a moment map is
the image of the transpose of the orbit map $`Z \mapsto Z_M(x)`. -/
theorem range_differential_eq_range_dualMap [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ)
    {x : M} (hσ : (σ.bilinFormAt x).Nondegenerate) :
    LinearMap.range (h.differential x) = LinearMap.range (a.eval x).dualMap := by
  have : LinearMap.range (σ.bilinFormAt x).flip = ⊤ :=
    LinearMap.range_eq_top.2 ((σ.bilinFormAt x).flip.toDual hσ.flip).surjective
  rw [h.differential_eq, LinearMap.range_comp, this, Submodule.map_top]

/-- The image of the differential of a moment map at a point where the form is nondegenerate is
the annihilator of the isotropy algebra: $`\operatorname{im} d\mu_x = \mathfrak{g}_x^0`. -/
theorem range_differential [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) :
    LinearMap.range (h.differential x) = (a.isotropy x).toSubmodule.dualAnnihilator := by
  rw [h.range_differential_eq_range_dualMap hσ, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    InfinitesimalAction.isotropy_toSubmodule]

/-- At a point where the form is nondegenerate, the differential of a moment map is surjective
exactly when the isotropy algebra is trivial, that is, when the action is locally free there. -/
theorem differential_surjective_iff [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) :
    Function.Surjective (h.differential x) ↔ a.isotropy x = ⊥ := by
  rw [← LinearMap.range_eq_top, h.range_differential hσ, Submodule.dualAnnihilator_eq_top_iff,
    LieSubalgebra.toSubmodule_eq_bot]

/-- At a point where the form is nondegenerate, the kernel of the differential of a moment map and
the orbit tangent space have complementary dimensions:
$`\dim(\ker d\mu_x) + \dim(\mathfrak{g} \cdot x) = \dim M`. -/
theorem finrank_ker_differential_add_finrank_orbitTangent [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap a μ) {x : M} (hσ : (σ.bilinFormAt x).Nondegenerate) :
    Module.finrank ℝ (LinearMap.ker (h.differential x)) + Module.finrank ℝ (a.orbitTangent x) =
      Module.finrank ℝ (TangentSpace I x) := by
  rw [h.ker_differential, add_comm, LinearMap.BilinForm.finrank_add_finrank_orthogonal',
    hσ.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero]

/-- At a point where the form is nondegenerate, the rank of the differential of a moment map is the
dimension of the orbit tangent space:
$`\dim(\operatorname{im} d\mu_x) = \dim(\mathfrak{g} \cdot x)`. -/
theorem finrank_range_differential [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) :
    Module.finrank ℝ (LinearMap.range (h.differential x)) =
      Module.finrank ℝ (a.orbitTangent x) := by
  rw [h.range_differential_eq_range_dualMap hσ, LinearMap.finrank_range_dualMap_eq_finrank_range,
    InfinitesimalAction.orbitTangent_eq_range]

end IsMomentMap

/-- A map is a moment map for the opposite form $`-\sigma` exactly when its negative is a moment map
of the same action for {lean}`σ`. -/
theorem isMomentMap_neg_iff : (-σ).IsMomentMap a μ ↔ σ.IsMomentMap a fun x ↦ -μ x :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩

/-! ### The cocycle of a moment map -/

/-- The *cocycle* at $`x : M` of a map $`\mu : M \to \mathfrak{g}^*` for the infinitesimal action
$`a : Z \mapsto Z_M`: the Lie algebra $`2`-cochain
$`c(Z, Z') = \sigma(Z_M x, Z'_M x) - \mu(x)([Z, Z'])` on {lean}`𝔤` with values in the trivial module
$`\mathbb{R}`. For a moment map of a nondegenerate form it is $`\{\mu_Z, \mu_{Z'}\} - \mu_{[Z, Z']}`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.momentCocycle_apply_eq_poissonBracket`), so it vanishes
exactly when {lean}`μ` is infinitesimally equivariant. -/
def momentCocycle (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (μ : M → Module.Dual ℝ 𝔤) (x : M) :
    LieModule.Cohomology.twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) where
  val := ((σ.bilinFormAt x).compl₁₂ (a.eval x) (a.eval x) -
    (LieModule.toEnd ℝ 𝔤 𝔤 : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔤).compr₂ (μ x)).compr₂
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.toLinearMap
  property := LieModule.Cohomology.mem_twoCochain_iff.2 fun Z ↦ by
    simp only [LinearMap.compr₂_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
      SmoothForm.isAlt_bilinFormAt σ x _, LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply,
      lie_self, map_zero, sub_self]

@[simp]
theorem momentCocycle_apply (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (μ : M → Module.Dual ℝ 𝔤) (x : M) (Z Z' : 𝔤) :
    σ.momentCocycle a μ x Z Z' = (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm
      (SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) - μ x ⁅Z, Z'⁆) := by
  simp only [momentCocycle, ← LieModule.Cohomology.twoCochain_val_apply, LinearMap.compr₂_apply,
    LinearMap.sub_apply, LinearMap.compl₁₂_apply, InfinitesimalAction.eval_apply,
    SmoothForm.bilinFormAt_apply, LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply,
    LinearEquiv.coe_toLinearMap]

/-- The cocycle of {lean}`μ` vanishes at {lean}`x` exactly when
$`\sigma(Z_M x, Z'_M x) = \mu(x)([Z, Z'])` for all $`Z, Z'`: the pointwise
infinitesimal-equivariance condition. -/
theorem momentCocycle_eq_zero_iff {x : M} : σ.momentCocycle a μ x = 0 ↔
    ∀ Z Z' : 𝔤, SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) = μ x ⁅Z, Z'⁆ := by
  refine ⟨fun hc Z Z' ↦ ?_, fun hc ↦ DFunLike.ext _ _ fun Z ↦ LinearMap.ext fun Z' ↦ ?_⟩
  · have h0 := congr($hc Z Z')
    rwa [momentCocycle_apply, ← LieModule.Cohomology.twoCochain_val_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h0
  · rw [momentCocycle_apply, hc, sub_self, map_zero, ← LieModule.Cohomology.twoCochain_val_apply,
      ZeroMemClass.coe_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Shifting {lean}`μ` by a constant $`\nu \in \mathfrak{g}^*` changes its cocycle by the coboundary
$`d \nu`, which is $`(Z, Z') \mapsto -\nu([Z, Z'])`. -/
theorem momentCocycle_add_const (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (μ : M → Module.Dual ℝ 𝔤) (ν : Module.Dual ℝ 𝔤) (x : M) :
    σ.momentCocycle a (fun y ↦ μ y + ν) x = σ.momentCocycle a μ x +
      LieModule.Cohomology.d₁₂ ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)
        ((TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.toLinearMap ∘ₗ ν) := by
  refine DFunLike.ext _ _ fun Z ↦ LinearMap.ext fun Z' ↦ ?_
  simp only [momentCocycle_apply, LieModule.Cohomology.add_apply_apply,
    LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, LinearMap.add_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [← map_neg, ← map_add]
  congr 1
  ring

/-- Negating both the form and the map negates the cocycle. -/
theorem momentCocycle_neg (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (μ : M → Module.Dual ℝ 𝔤) (x : M) :
    (-σ).momentCocycle a (fun y ↦ -μ y) x = -σ.momentCocycle a μ x := by
  refine DFunLike.ext _ _ fun Z ↦ LinearMap.ext fun Z' ↦ ?_
  rw [← neg_one_smul ℝ (σ.momentCocycle a μ x), LieModule.Cohomology.smul_apply_apply,
    neg_one_smul, momentCocycle_apply, momentCocycle_apply, SmoothBundleForm.eval₂_neg,
    LinearMap.neg_apply, neg_sub_neg, ← neg_sub, map_neg]

/-- The cocycle of the restriction of {lean}`μ` along a Lie algebra homomorphism
$`f : \mathfrak{h} \to \mathfrak{g}` is the pullback of the cocycle of {lean}`μ` along {lean}`f`. -/
theorem momentCocycle_comp {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℝ 𝔥] (σ : SmoothTwoForm I M)
    (a : InfinitesimalAction 𝔤 I M) (μ : M → Module.Dual ℝ 𝔤) (f : 𝔥 →ₗ⁅ℝ⁆ 𝔤) (x : M)
    (Z Z' : 𝔥) :
    TrivialLieModule.equiv ℝ 𝔥 ℝ
        (σ.momentCocycle (a.comp f) (fun y ↦ (μ y).comp (f : 𝔥 →ₗ[ℝ] 𝔤)) x Z Z') =
      TrivialLieModule.equiv ℝ 𝔤 ℝ (σ.momentCocycle a μ x (f Z) (f Z')) := by
  simp

/-- The pairing $`\sigma(Z_M, Z'_M)` of two generated vector fields is a differentiable function. -/
private theorem mdifferentiableAt_eval₂ (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M)
    (Z Z' : 𝔤) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ SmoothBundleForm.eval₂ σ y (a Z y) (a Z' y)) x := by
  simpa only [SmoothBundleForm.eval₂_apply] using
    σ.mdifferentiableAt_apply_vectorField (V := fun i y ↦ ![a Z y, a Z' y] i)
      fun i ↦ by fin_cases i <;> exact (a.contMDiff _ x).mdifferentiableAt (by simp)

/-- If the cocycle of {lean}`μ` vanishes at {lean}`x`, the isotropy algebra $`\mathfrak{g}_x` is
contained in the coadjoint stabilizer of $`\mu(x)`: for $`Z_M x = 0`,
$`\mu(x)([Z, Z']) = \sigma(Z_M x, Z'_M x) = 0` for all $`Z'`. No moment map identity is needed. -/
theorem isotropy_le_lieAnnihilator_of_momentCocycle_eq_zero {x : M}
    (hc : σ.momentCocycle a μ x = 0) : a.isotropy x ≤ lieAnnihilator ℝ 𝔤 (μ x) := fun Z hZ ↦ by
  rw [mem_lieAnnihilator]
  ext Z'
  rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero, ← momentCocycle_eq_zero_iff.1 hc,
    (a.mem_isotropy_iff x).1 hZ, SmoothBundleForm.eval₂_zero_left]

namespace IsMomentMap

/-- For a nondegenerate form on a finite-dimensional manifold, the cocycle of a moment map is
$`c(Z, Z') = \{\mu_Z, \mu_{Z'}\} - \mu_{[Z, Z']}`. -/
theorem momentCocycle_apply_eq_poissonBracket [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) (Z Z' : 𝔤) (x : M) :
    σ.momentCocycle a μ x Z Z' = (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm
      (σ.poissonBracket (fun y ↦ μ y Z) (fun y ↦ μ y Z') x - μ x ⁅Z, Z'⁆) := by
  rw [momentCocycle_apply, h.poissonBracket_eq_eval₂ hσ]

/-- *Components of a moment map Poisson-commute* at a point where the cocycle of the moment map
vanishes and $`\mu(x)` is coadjoint-fixed, for instance everywhere for an infinitesimally
equivariant moment map of an abelian Lie algebra. -/
theorem poissonBracket_eq_zero [FiniteDimensional ℝ E] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) {x : M} (hc : σ.momentCocycle a μ x = 0)
    (hμ : lieAnnihilator ℝ 𝔤 (μ x) = ⊤) (Z Z' : 𝔤) :
    σ.poissonBracket (fun y ↦ μ y Z) (fun y ↦ μ y Z') x = 0 := by
  rw [h.poissonBracket_eq_eval₂ hσ, momentCocycle_eq_zero_iff.1 hc,
    apply_lie_eq_zero_of_lieAnnihilator_eq_top hμ]

/-- If the cocycle of a moment map vanishes at {lean}`x`, its differential carries the generated
vector $`Z_M x` to the coadjoint action of {lean}`Z` on $`\mu(x)`: $`d\mu_x(Z_M x) = [Z, \mu(x)]`.
-/
theorem differential_apply_of_momentCocycle_eq_zero (h : σ.IsMomentMap a μ) {x : M}
    (hc : σ.momentCocycle a μ x = 0) (Z : 𝔤) : h.differential x (a Z x) = ⁅Z, μ x⁆ := by
  ext Z'
  rw [differential_apply_eq_eval₂, momentCocycle_eq_zero_iff.1 hc, Module.Dual.lie_apply,
    ← lie_skew, map_neg]

/-- *Hamiltonian vector fields of functions of a moment map.* For a nondegenerate form on a
finite-dimensional manifold, if the differential of {lean}`f` at {lean}`x` is
$`v \mapsto \langle d\mu_x(v), Z\rangle`, as for the composite $`F \circ \mu` of a function $`F` on
$`\mathfrak{g}^*` whose derivative at $`\mu(x)` is evaluation at {lean}`Z`, then the Hamiltonian
vector field of {lean}`f` at {lean}`x` is $`Z_M x`. -/
theorem hamiltonianVectorField_apply_eq_of_mvfderiv_eq [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) {f : M → ℝ} {x : M} {Z : 𝔤}
    (hf : ∀ v, mvfderiv I f x v = h.differential x v Z) :
    σ.hamiltonianVectorField f x = a Z x := by
  -- Both vectors have flat `df_x`, by the moment map identity `⟨dμ_x(v), Z⟩ = σ(Z_M x, v)`.
  refine (hσ.isInvertible_flat x).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [hσ.flat_hamiltonianVectorField, flat_apply, hf, h.differential_apply_eq_eval₂]

/-- *A moment map is a Poisson map where its cocycle vanishes.* For a nondegenerate form on a
finite-dimensional manifold, let the cocycle of {lean}`μ` vanish at {lean}`x`, and let the
differentials of {lean}`f` and {lean}`g` at {lean}`x` be $`v \mapsto \langle d\mu_x(v), Z\rangle`
and $`v \mapsto \langle d\mu_x(v), Z'\rangle`, as for the composites $`F \circ \mu` and
$`G \circ \mu` of functions on $`\mathfrak{g}^*` with derivatives {lean}`Z` and {lean}`Z'` at
$`\mu(x)`. Then $`\{f, g\}(x) = \mu(x)([Z, Z'])`, the positive Lie–Poisson bracket
$`\{F, G\}(\nu) = \nu([dF_\nu, dG_\nu])` of $`F` and $`G` at $`\mu(x)`. For the components
$`f = \mu_Z` and $`g = \mu_Z'` this is $`\{\mu_Z, \mu_{Z'}\} = \mu_{[Z, Z']}` at {lean}`x`. -/
theorem poissonBracket_eq_apply_lie_of_mvfderiv_eq [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) {f g : M → ℝ} {x : M} {Z Z' : 𝔤}
    (hc : σ.momentCocycle a μ x = 0) (hf : ∀ v, mvfderiv I f x v = h.differential x v Z)
    (hg : ∀ v, mvfderiv I g x v = h.differential x v Z') :
    σ.poissonBracket f g x = μ x ⁅Z, Z'⁆ := by
  rw [poissonBracket_def, h.hamiltonianVectorField_apply_eq_of_mvfderiv_eq hσ hf,
    h.hamiltonianVectorField_apply_eq_of_mvfderiv_eq hσ hg, momentCocycle_eq_zero_iff.1 hc]

section Closed

variable [CompleteSpace E]

/-- For a closed form, the differential of $`\sigma(Z_M, Z'_M)` is the differential of the component
$`\mu_{[Z, Z']}` of a moment map: the cocycle $`\sigma(Z_M, Z'_M) - \mu_{[Z, Z']}` is locally
constant. -/
theorem mvfderiv_eval₂ (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (Z Z' : 𝔤) (x : M) :
    mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (a Z y) (a Z' y)) x =
      mvfderiv I (fun y ↦ μ y ⁅Z, Z'⁆) x := by
  ext v
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  rw [(h.isHamiltonianVectorField Z).mvfderiv_eval₂ hσ (h.isHamiltonianVectorField Z')
      ((h.contMDiff Z).of_le h2 x) ((h.contMDiff Z').of_le h2 x)
      ((a.contMDiff Z x).mdifferentiableAt (by simp))
      ((a.contMDiff Z' x).mdifferentiableAt (by simp)),
    ← h.eval₂_apply, a.map_lie, Pi.neg_apply, SmoothBundleForm.eval₂_neg_left]

/-- *The cocycle of a moment map is constant* on a preconnected manifold, for a closed form. -/
theorem momentCocycle_eq [PreconnectedSpace M] (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed)
    (x x' : M) : σ.momentCocycle a μ x = σ.momentCocycle a μ x' := by
  refine DFunLike.ext _ _ fun Z ↦ LinearMap.ext fun Z' ↦ ?_
  rw [momentCocycle_apply, momentCocycle_apply]
  congr 1
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero
    (f := fun y ↦ SmoothBundleForm.eval₂ σ y (a Z y) (a Z' y) - μ y ⁅Z, Z'⁆)
    (fun y ↦ (mdifferentiableAt_eval₂ σ a Z Z' y).sub (h.mdifferentiableAt _ y))
    (fun y ↦ mvfderiv_eq_zero_iff.1 ?_) x x'
  rw [mvfderiv_fun_sub (mdifferentiableAt_eval₂ σ a Z Z' y) (h.mdifferentiableAt _ y),
    h.mvfderiv_eval₂ hσ, sub_self]

/-- The cyclic form $`c([X, Y], Z) + c([Y, Z], X) + c([Z, X], Y) = 0` of the cocycle identity, for
the real values of the cocycle. -/
private theorem eval₂_sub_lie_add (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (X Y Z : 𝔤)
    (x : M) :
    (SmoothBundleForm.eval₂ σ x (a ⁅X, Y⁆ x) (a Z x) - μ x ⁅⁅X, Y⁆, Z⁆) +
      (SmoothBundleForm.eval₂ σ x (a ⁅Y, Z⁆ x) (a X x) - μ x ⁅⁅Y, Z⁆, X⁆) +
      (SmoothBundleForm.eval₂ σ x (a ⁅Z, X⁆ x) (a Y x) - μ x ⁅⁅Z, X⁆, Y⁆) = 0 := by
  have hb (A B : 𝔤) : VectorField.mlieBracket I (a A) (a B) x = -a ⁅A, B⁆ x := by
    rw [a.map_lie, Pi.neg_apply, neg_neg]
  -- Evaluate `dσ(X_M, Y_M, Z_M) = 0` by the invariant formula; every term is a pairing
  -- `σ(⁅A, B⁆_M, C_M)`, each occurring twice.
  have hd := SmoothForm.mextDeriv_apply_two (φ := σ)
    ((a.contMDiff X x).mdifferentiableAt (by simp)) ((a.contMDiff Y x).mdifferentiableAt (by simp))
    ((a.contMDiff Z x).mdifferentiableAt (by simp))
  rw [(SmoothForm.isClosed_def σ).1 hσ] at hd
  simp only [← SmoothBundleForm.eval₂_apply, h.mvfderiv_eval₂ hσ, ← h.eval₂_apply, hb,
    SmoothBundleForm.eval₂_neg_left, Pi.zero_apply, FunLike.coe_zero] at hd
  simp only [← lie_skew X Z, map_neg, Pi.neg_apply, SmoothBundleForm.eval₂_neg_left] at hd
  have hj : μ x ⁅X, ⁅Y, Z⁆⁆ + μ x ⁅Y, ⁅Z, X⁆⁆ + μ x ⁅Z, ⁅X, Y⁆⁆ = 0 := by
    rw [← map_add, ← map_add, lie_jacobi, map_zero]
  simp only [← lie_skew ⁅X, Y⁆ Z, ← lie_skew ⁅Y, Z⁆ X, ← lie_skew ⁅Z, X⁆ Y, map_neg]
  linear_combination -hd / 2 + hj

/-- *The cocycle identity.* For a closed form, the cocycle of a moment map is a Lie algebra
$`2`-cocycle with values in the trivial module $`\mathbb{R}`. -/
theorem momentCocycle_mem_twoCocycle (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (x : M) :
    σ.momentCocycle a μ x ∈ LieModule.Cohomology.twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) := by
  rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
  intro X Y Z
  apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective
  simp only [map_add, momentCocycle_apply, LinearEquiv.apply_symm_apply]
  have e₁ : μ x ⁅X, ⁅Y, Z⁆⁆ = -μ x ⁅⁅Y, Z⁆, X⁆ := by rw [← lie_skew ⁅Y, Z⁆ X, map_neg, neg_neg]
  have e₂ : μ x ⁅Y, ⁅X, Z⁆⁆ = μ x ⁅⁅Z, X⁆, Y⁆ := by
    rw [← lie_skew ⁅Z, X⁆ Y, ← lie_skew Z X, lie_neg, neg_neg]
  have e₃ : SmoothBundleForm.eval₂ σ x (a Y x) (a ⁅X, Z⁆ x) =
      SmoothBundleForm.eval₂ σ x (a ⁅Z, X⁆ x) (a Y x) := by
    rw [SmoothBundleForm.eval₂_swap σ x (a Y x), ← lie_skew Z X, map_neg, Pi.neg_apply,
      SmoothBundleForm.eval₂_neg_left]
  rw [e₁, e₂, e₃, SmoothBundleForm.eval₂_swap σ x (a X x)]
  linear_combination -h.eval₂_sub_lie_add hσ X Y Z x

end Closed

end IsMomentMap

end SmoothTwoForm

namespace SymplecticForm

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V)

/-- The *moment map of the linear symplectic action*: for a symplectic vector space $`(V, \omega)`,
the skew-adjoint endomorphisms $`A \in sp(V, \omega)` act by the vector fields $`x \mapsto A x`, and
$`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)`. -/
def linearMomentMap (x : V) : Module.Dual ℝ (skewAdjointLieSubalgebra ω.toBilinForm) where
  toFun A := ω ((A : Module.End ℝ V) x) x / 2
  map_add' A B := by simp [add_div]
  map_smul' c A := by simp [mul_div_assoc]

@[simp]
theorem linearMomentMap_apply (x : V) (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.linearMomentMap x A = ω ((A : Module.End ℝ V) x) x / 2 :=
  (rfl)

/-- *Polarization of the linear moment map.* Each component $`\mu_A` is a quadratic form with
polarization $`\omega(A x, y)`: $`\mu_A(x + y) = \mu_A(x) + \omega(A x, y) + \mu_A(y)`, since
skew-adjointness of {lean}`A` and skew-symmetry of {lean}`ω` give
$`\omega(A y, x) = \omega(A x, y)`. -/
theorem linearMomentMap_add (x y : V) (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.linearMomentMap (x + y) A =
      ω.linearMomentMap x A + ω ((A : Module.End ℝ V) x) y + ω.linearMomentMap y A := by
  have hskew : ω.toBilinForm ((A : Module.End ℝ V) y) x =
      ω.toBilinForm ((A : Module.End ℝ V) x) y :=
    (skewAdjointLieSubalgebra.apply_left A y x).trans (ω.neg_eq y _)
  simp only [linearMomentMap_apply, map_add, LinearMap.add_apply, hskew]
  ring

/-- Each component of the linear moment map is homogeneous of degree two. -/
theorem linearMomentMap_smul (c : ℝ) (x : V) (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.linearMomentMap (c • x) A = c ^ 2 * ω.linearMomentMap x A := by
  simp only [linearMomentMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- *The moment equation along lines.* The derivative of $`\mu_A` at {lean}`x` in the direction
{lean}`y` is $`\omega(A x, y)`. No topology on {lean}`V` is needed: along the line
$`t \mapsto x + t y` the component $`\mu_A` is the quadratic polynomial
$`\mu_A(x) + t \omega(A x, y) + t^2 \mu_A(y)`. -/
theorem hasDerivAt_linearMomentMap_add_smul (x y : V) (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    HasDerivAt (fun t : ℝ ↦ ω.linearMomentMap (x + t • y) A) (ω ((A : Module.End ℝ V) x) y) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (ω ((A : Module.End ℝ V) x) y)).const_add
    (ω.linearMomentMap x A)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (ω.linearMomentMap y A))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp)
  rw [linearMomentMap_add, linearMomentMap_smul]
  simp only [Pi.add_apply, Pi.pow_apply, id_eq, map_smul, smul_eq_mul]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (τ : 𝔤 →ₗ[ℝ] V)

/-- The *moment map of a translation action*: an abelian Lie algebra {lean}`𝔤` acting on a
symplectic vector space $`(V, \omega)` by the constant vector fields $`x \mapsto \tau Z` has the
moment map $`\mu_Z(x) = \omega(\tau Z, x)`. -/
def translationMomentMap (x : V) : Module.Dual ℝ 𝔤 :=
  ω.toBilinForm.flip x ∘ₗ τ

@[simp]
theorem translationMomentMap_apply (x : V) (Z : 𝔤) :
    ω.translationMomentMap τ x Z = ω (τ Z) x :=
  (rfl)

end Algebraic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ω : SymplecticForm V)
  [FiniteDimensional ℝ V]

/-- The component $`\mu_A` is the continuous bilinear expression $`y \mapsto \omega(A y, y) / 2`. -/
private theorem linearMomentMap_eq_comp (A : skewAdjointLieSubalgebra ω.toBilinForm) :
    (fun y ↦ ω.linearMomentMap y A) = fun y ↦
      (ω.toBilinForm.toContinuousBilinearMap.comp
        (LinearMap.toContinuousLinearMap (A : Module.End ℝ V))) y y * 2⁻¹ := by
  funext y
  simp [div_eq_mul_inv]

/-- The derivative of the moment map component $`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)` is
$`v \mapsto \omega(A x, v)`. -/
theorem fderiv_linearMomentMap_apply (A : skewAdjointLieSubalgebra ω.toBilinForm) (x v : V) :
    fderiv ℝ (fun y ↦ ω.linearMomentMap y A) x v = ω ((A : Module.End ℝ V) x) v := by
  let B := ω.toBilinForm.toContinuousBilinearMap
  let A' := LinearMap.toContinuousLinearMap (A : Module.End ℝ V)
  have hd : HasFDerivAt (fun y ↦ (B.comp A') y y)
      (((B.comp A') x).comp (ContinuousLinearMap.id ℝ V) + (B.comp A').flip x) x :=
    (B.comp A').hasFDerivAt.clm_apply (hasFDerivAt_id x)
  rw [linearMomentMap_eq_comp, (hd.mul_const 2⁻¹).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id', ContinuousLinearMap.flip_apply,
    Pi.smul_apply, Pi.add_apply, Function.comp_apply, id_eq,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.coe_toContinuousLinearMap', B, A',
    smul_eq_mul]
  -- Skew-adjointness and skew-symmetry turn `ω(A v, x)` into `ω(A x, v)`.
  rw [skewAdjointLieSubalgebra.apply_left A v x, ← ω.isAlt.neg_eq ((A : Module.End ℝ V) x) v,
    neg_neg]
  ring

/-- *The moment map of the linear symplectic action.* On a finite-dimensional symplectic vector
space $`(V, \omega)`, $`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)` is a moment map of the action of
$`sp(V, \omega)` by the linear vector fields $`x \mapsto A x`. -/
theorem isMomentMap_linearMomentMap :
    ω.constSmooth.IsMomentMap
      ((InfinitesimalAction.linear V).comp (skewAdjointLieSubalgebra ω.toBilinForm).incl)
      ω.linearMomentMap where
  contMDiff A := by
    rw [linearMomentMap_eq_comp]
    exact contMDiff_iff_contDiff.2
      (((ContinuousLinearMap.contDiff _).clm_apply contDiff_id).mul contDiff_const)
  isHamiltonianVectorField A := SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_linearMomentMap_apply,
      fromTangentSpace_constSmooth_apply]
    simp only [InfinitesimalAction.comp_apply, LieSubalgebra.coe_incl,
      InfinitesimalAction.linear_apply]
    rw [ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x v,
      NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x ((A : Module.End ℝ V) x)]

/-- *The linear moment map is infinitesimally equivariant*: the moment map
$`\mu_A(x) = \tfrac{1}{2} \omega(A x, x)` intertwines the Lie bracket of $`sp(V, \omega)` with the
Poisson bracket, $`\{\mu_A, \mu_B\} = \mu_{[A, B]}`. -/
theorem poissonBracket_linearMomentMap (A B : skewAdjointLieSubalgebra ω.toBilinForm) (x : V) :
    ω.constSmooth.poissonBracket (fun y ↦ ω.linearMomentMap y A)
      (fun y ↦ ω.linearMomentMap y B) x = ω.linearMomentMap x ⁅A, B⁆ := by
  rw [(ω.isMomentMap_linearMomentMap).poissonBracket_eq_eval₂ (isNondegenerate_constSmooth ω)]
  simp only [InfinitesimalAction.comp_apply, LieSubalgebra.coe_incl,
    InfinitesimalAction.linear_apply, constSmooth_apply, linearMomentMap_apply,
    LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, map_sub]
  rw [skewAdjointLieSubalgebra.apply_left A ((B : Module.End ℝ V) x) x,
    skewAdjointLieSubalgebra.apply_left B ((A : Module.End ℝ V) x) x,
    ← ω.isAlt.neg_eq ((A : Module.End ℝ V) x) ((B : Module.End ℝ V) x)]
  ring

section Translation

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [IsLieAbelian 𝔤] (τ : 𝔤 →ₗ[ℝ] V)

/-- On a finite-dimensional symplectic vector space $`(V, \omega)`, $`\mu_Z(x) = \omega(\tau Z, x)`
is a moment map of the action of an abelian Lie algebra by the translations generated by {lean}`τ`.
-/
theorem isMomentMap_translationMomentMap :
    ω.constSmooth.IsMomentMap (InfinitesimalAction.translation τ) (ω.translationMomentMap τ) where
  contMDiff Z := contMDiff_iff_contDiff.2 (LinearMap.toContinuousLinearMap
    (ω.toBilinForm (τ Z))).contDiff
  isHamiltonianVectorField Z := SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ by
    have hμ : (fun y ↦ ω.translationMomentMap τ y Z) =
        LinearMap.toContinuousLinearMap (ω.toBilinForm (τ Z)) := by
      ext y
      simp
    rw [mvfderiv_eq_fderiv, hμ, ContinuousLinearMap.fderiv, fromTangentSpace_constSmooth_apply,
      InfinitesimalAction.translation_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x v,
      NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x (τ Z), LinearMap.coe_toContinuousLinearMap']

/-- *The Heisenberg cocycle.* For the translations of a symplectic vector space $`(V, \omega)`
generated by $`\tau : \mathfrak{g} \to V`, the cocycle of every map $`\mu : V \to \mathfrak{g}^*` is
$`c(Z, Z') = \omega(\tau Z, \tau Z')`, since the Lie bracket of {lean}`𝔤` vanishes. In particular a
moment map of this action is infinitesimally equivariant only when {lean}`ω` vanishes on the image
of {lean}`τ`. -/
theorem momentCocycle_translation (μ : V → Module.Dual ℝ 𝔤) (x : V) (Z Z' : 𝔤) :
    ω.constSmooth.momentCocycle (InfinitesimalAction.translation τ) μ x Z Z' =
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (ω (τ Z) (τ Z')) := by
  rw [SmoothTwoForm.momentCocycle_apply, trivial_lie_zero, map_zero, sub_zero,
    InfinitesimalAction.translation_apply, InfinitesimalAction.translation_apply,
    ω.constSmooth_apply x (τ Z) (τ Z')]

end Translation

end SymplecticForm

end TauCeti
