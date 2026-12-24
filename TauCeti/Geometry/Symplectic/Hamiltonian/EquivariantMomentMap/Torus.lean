/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian actions of commutative Lie groups

Let a commutative Lie group $`T`, such as a torus, act smoothly on a manifold $`M` carrying a
two-form $`\sigma`, and let $`\mathfrak{t} = \operatorname{GroupLieAlgebra}(I, T)`. A *Hamiltonian
torus action* with moment map $`\mu : M \to \mathfrak{t}^*`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData` of $`\sigma` and $`\mu`) is an action in
which every element of $`T` pulls $`\sigma` back to itself, and $`\mu` is a coadjoint-equivariant
group-level moment map ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`): each component
$`\mu_{\xi}` is smooth and $`\sigma_x(\xi_M x, v) = d(\mu_{\xi})_x v` for the fundamental vector
field $`\xi_M`.

Conjugation in a commutative group is the identity, so the adjoint and coadjoint actions are trivial
({name}`TauCeti.Lie.coadjointRepresentation_eq_one`), and coadjoint equivariance of $`\mu` says
exactly that $`\mu` is $`T`-invariant, $`\mu (g \cdot x) = \mu x`. Hence an action carries
Hamiltonian torus data exactly when it preserves $`\sigma`, $`\mu` is a moment map of its
fundamental vector fields and $`\mu` is invariant
({forward}`TauCeti.SmoothTwoForm.hamiltonianTorusData_iff`). Neither clause of the definition
follows from the other ones in general: for the translation action of $`\mathbb{R}^2` on itself with
$`\sigma = dx \land dy`, every moment map $`\mu(x)(\xi) = \sigma(\xi, x) + c(\xi)` fails to be
invariant, and the reflection $`(x, y) \mapsto (x, -y)` of the zero-dimensional group
$`\mathbb{Z} / 2` fails to preserve $`\sigma` while $`\mu = 0` satisfies the other two clauses. For
a group with zero Lie algebra, such as a discrete group, the moment equation and the invariance hold
for every $`\mu`, so Hamiltonian torus data amount to the preservation of $`\sigma`
({forward}`TauCeti.SmoothTwoForm.hamiltonianTorusData_iff_of_subsingleton`); the reflection is the
action of complex conjugation on $`\mathbb{C}` checked in
{name (scope := "TauCeti.Examples.Geometry.Symplectic.ComplexConjugation")}`TauCeti.Examples.ComplexConjugation.not_hamiltonianTorusData`.

Since every element of $`\mathfrak{t}^*` is coadjoint-invariant, constant shifts of $`\mu` stay
moment maps of the action ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.add_const`), and on
a preconnected manifold they are the only other ones
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.hamiltonianTorusData_iff_exists_eq_add`). For
an action preserving $`\sigma` on a preconnected manifold, invariance of a moment map can be tested
at a single point ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.hamiltonianTorusData_iff`).

Since $`\mu` is invariant, $`T` preserves the preimage $`\mu^{-1}(F)` of every set $`F` of covectors
and acts on it ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimageMulAction`); for
instance on the preimage of a face of the moment polytope.

Hamiltonian torus data pull back along smooth equivariant maps $`f : N \to M`, with form
$`f^* \sigma` and moment map $`\mu \circ f`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.mpullback`); this covers invariant open
subsets and invariant submanifolds. They restrict along smooth homomorphisms $`\varphi : T' \to T`
of commutative Lie groups, with moment map $`x \mapsto \mu(x) \circ d\varphi`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`); this covers subtori and
reparametrizations of the torus. They are compatible with the diagonal action of one group on a
product ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.prod`) and with external products: if
$`T_1` acts on $`(M_1, \sigma_1)` with moment map $`\mu_1` and $`T_2` on $`(M_2, \sigma_2)` with
moment map $`\mu_2`, then $`T_1 \times T_2` acts on $`M_1 \times M_2` with moment map
$`(x_1, x_2) \mapsto (\mu_1(x_1), \mu_2(x_2))`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.prodMap`), where the dual of the Lie algebra
of $`T_1 \times T_2` is identified with $`\mathfrak{t}_1^* \times \mathfrak{t}_2^*` by
{name}`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`, so that $`(x_1, x_2)` is sent to
$`\mu_1(x_1) \circ pr_1 + \mu_2(x_2) \circ pr_2` with $`pr_1` and $`pr_2` the differentials at the
identity of the projections of $`T_1 \times T_2`.

This is the structure carried by the compact Hamiltonian torus manifolds of the convexity
theorem of Atiyah and Guillemin–Sternberg and of Delzant's classification of symplectic toric
manifolds.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData`: the action of the commutative Lie group
  $`T` on $`(M, \sigma)` preserves $`\sigma` and has the coadjoint-equivariant moment map $`\mu`.

* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimageMulAction`: the action of $`T` on the
  preimage under the moment map of a set of covectors.

## Main results

* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_smul_eq`: $`\mu (g \cdot x) = \mu x`.
* {forward}`TauCeti.SmoothTwoForm.hamiltonianTorusData_iff`: Hamiltonian torus data are exactly an
  action preserving $`\sigma` with a $`T`-invariant moment map.
* {forward}`TauCeti.SmoothTwoForm.hamiltonianTorusData_iff_of_subsingleton`: for a group with zero
  Lie algebra, Hamiltonian torus data are exactly an action preserving $`\sigma`.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.eval₂_fundamentalVectorField_fundamentalVectorField`:
  the orbits are isotropic, $`\sigma(\xi_M, \eta_M) = 0`.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.add_const`,
  {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.hamiltonianTorusData_iff_exists_eq_add`: the
  moment maps of a Hamiltonian torus action on a preconnected manifold are the constant shifts of
  any one of them.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.hamiltonianTorusData_iff`: invariance of a moment map
  of an action by symplectomorphisms of a preconnected manifold can be tested at one point.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.mpullback`: pullback along a smooth
  equivariant map.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`: restriction along a
  homomorphism of commutative Lie groups.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.prod`,
  {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.prodMap`: diagonal and external products.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin, S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§22, 27–28 (Hamiltonian torus actions, products and restrictions).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ μ' : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

variable (σ) in
/-- *Hamiltonian torus data.* For a smooth action of a commutative Lie group {lean}`G`, such as a
torus, on a manifold {lean}`M` with a two-form {lean}`σ`, every element of {lean}`G` pulls {lean}`σ`
back to itself, and $`\mu : M \to \mathfrak{g}^*` is a coadjoint-equivariant moment map of the
action: every component $`\mu_{\xi}` is smooth with $`\sigma_x(\xi_M x, v) = d(\mu_{\xi})_x v` for
the fundamental vector field $`\xi_M`, and {lean}`μ` is coadjoint-equivariant, which for commutative
{lean}`G` says $`\mu (g \cdot x) = \mu x`
({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_smul_eq`). -/
structure HamiltonianTorusData (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) : Prop
    extends σ.IsEquivariantMomentMap μ where
  /-- Every element of the group acts by a symplectomorphism: $`g^* \sigma = \sigma`. -/
  mpullback_smul (g : G) :
    SmoothForm.mpullback (fun x : M ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ

/-- *Torus moment maps are invariant.* The coadjoint action of a commutative group is trivial,
so a moment map of Hamiltonian torus data is constant along orbits. -/
theorem HamiltonianTorusData.apply_smul_eq (h : σ.HamiltonianTorusData μ) (g : G) (x : M) :
    μ (g • x) = μ x := by
  rw [h.apply_smul, Lie.coadjointRepresentation_eq_one, one_apply_eq_self]

/-- *The action on a preimage of the moment map.* The moment map of Hamiltonian torus data is
invariant ({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_smul_eq`), so {lean}`G` preserves
the preimage $`\mu^{-1}(F)` of every set {lean}`F` of covectors, read in the continuous dual
$`\mathfrak{g}^*`, and acts on it by $`g \cdot y = g \cdot (y : M)`, as the action of the
corresponding {name}`SubMulAction`. -/
@[instance_reducible]
noncomputable def HamiltonianTorusData.preimageMulAction [FiniteDimensional ℝ E]
    (h : σ.HamiltonianTorusData μ) (F : Set (StrongDual ℝ E)) :
    MulAction G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) :=
  SubMulAction.mulAction
    { carrier := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F
      smul_mem' := fun g y hy ↦ by rwa [Set.mem_preimage, h.apply_smul_eq] }

/-- {lean}`G` acts on a preimage of the moment map as it acts on {lean}`M`. -/
@[simp]
theorem HamiltonianTorusData.coe_smul_preimageMulAction [FiniteDimensional ℝ E]
    (h : σ.HamiltonianTorusData μ) (F : Set (StrongDual ℝ E)) (g : G)
    (y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) :
    letI := h.preimageMulAction F
    ((g • y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) : M) =
      g • (y : M) :=
  (rfl)

/-- *Characterization of Hamiltonian torus data.* An action of a commutative Lie group carries
Hamiltonian torus data with moment map {lean}`μ` exactly when it preserves {lean}`σ`, {lean}`μ` is a
moment map of its fundamental vector fields, and {lean}`μ` is invariant under the action. -/
theorem hamiltonianTorusData_iff :
    σ.HamiltonianTorusData μ ↔
      (∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) ∧
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ ∧
      ∀ (g : G) (x : M), μ (g • x) = μ x := by
  refine ⟨fun h ↦ ⟨h.mpullback_smul, h.toIsMomentMap, h.apply_smul_eq⟩,
    fun ⟨hσ, hμ, hinv⟩ ↦ ⟨⟨hμ, fun g x ↦ ?_⟩, hσ⟩⟩
  rw [hinv, Lie.coadjointRepresentation_eq_one, one_apply_eq_self]

/-- *Hamiltonian torus data of a group with zero Lie algebra.* If the Lie algebra of the commutative
Lie group {lean}`G` is zero, as for a discrete group, then every map $`\mu : M \to \mathfrak{g}^*`
is a coadjoint-equivariant moment map
({name}`TauCeti.SmoothTwoForm.isEquivariantMomentMap_of_subsingleton`), and the action carries
Hamiltonian torus data with moment map {lean}`μ` exactly when every element of {lean}`G` preserves
{lean}`σ`. -/
theorem hamiltonianTorusData_iff_of_subsingleton [Subsingleton (GroupLieAlgebra I G)] :
    σ.HamiltonianTorusData μ ↔
      ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ :=
  ⟨fun h ↦ h.mpullback_smul, fun h ↦ ⟨isEquivariantMomentMap_of_subsingleton μ, h⟩⟩

/-- *Invariance can be tested at one point.* For an action of a commutative Lie group by
symplectomorphisms of a preconnected manifold, a moment map of the action gives Hamiltonian torus
data as soon as $`\mu (g \cdot x_0) = \mu x_0` for every $`g` at a single point {lean}`x₀`, for
instance at a fixed point of the action. -/
theorem IsMomentMap.hamiltonianTorusData_iff [PreconnectedSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x₀ : M) :
    σ.HamiltonianTorusData μ ↔ ∀ g : G, μ (g • x₀) = μ x₀ := by
  refine ⟨fun h' g ↦ h'.apply_smul_eq g x₀, fun h₀ ↦ ⟨(h.isEquivariantMomentMap_iff hσ x₀).2
    fun g ↦ ?_, hσ⟩⟩
  rw [h₀, Lie.coadjointRepresentation_eq_one, one_apply_eq_self]

namespace HamiltonianTorusData

/-- *Constant shifts.* Shifting the moment map of Hamiltonian torus data by any constant
$`\nu \in \mathfrak{g}^*` gives Hamiltonian torus data, since every element of $`\mathfrak{g}^*` is
coadjoint-invariant for a commutative group. -/
theorem add_const (h : σ.HamiltonianTorusData μ) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    σ.HamiltonianTorusData fun x ↦ μ x + ν :=
  hamiltonianTorusData_iff.2 ⟨h.mpullback_smul, h.toIsMomentMap.add_const ν,
    fun g x ↦ by rw [h.apply_smul_eq]⟩

/-- The negative of a moment map of Hamiltonian torus data for {lean}`σ` is a moment map of
Hamiltonian torus data for the opposite form $`-\sigma`. -/
theorem neg (h : σ.HamiltonianTorusData μ) : (-σ).HamiltonianTorusData fun x ↦ -μ x where
  toIsEquivariantMomentMap := h.toIsEquivariantMomentMap.neg
  mpullback_smul g := by rw [map_neg, h.mpullback_smul]

/-- *The orbits of a Hamiltonian torus action are isotropic*:
$`\sigma(\xi_M, \eta_M) = d\mu_{\xi}(\eta_M) = 0`, since the moment map is invariant. -/
theorem eval₂_fundamentalVectorField_fundamentalVectorField
    (h : σ.HamiltonianTorusData μ) (ξ η : GroupLieAlgebra I G) (z : M) :
    SmoothBundleForm.eval₂ σ z (fundamentalVectorField I' ξ z)
      (fundamentalVectorField I' η z) = 0 := by
  rw [← InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := I') (M := M) ξ]
  refine ((isHamiltonianVectorField_iff.1 (h.isHamiltonianVectorField ξ)) z _).trans ?_
  exact mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
    ((h.contMDiff ξ).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (n := 1) z).mdifferentiableAt one_ne_zero)
    (fun g ↦ by rw [h.apply_smul_eq]) η

/-- *Uniqueness of torus moment maps.* On a preconnected manifold, the moment maps of a Hamiltonian
torus action are exactly the shifts $`x \mapsto \mu x + \nu` of any one of them {lean}`μ` by
constants $`\nu \in \mathfrak{g}^*`. -/
theorem hamiltonianTorusData_iff_exists_eq_add [PreconnectedSpace M]
    (h : σ.HamiltonianTorusData μ) :
    σ.HamiltonianTorusData μ' ↔
      ∃ ν : Module.Dual ℝ (GroupLieAlgebra I G), μ' = fun x ↦ μ x + ν := by
  refine ⟨fun h' ↦ ?_, fun ⟨ν, hν⟩ ↦ hν ▸ h.add_const ν⟩
  obtain ⟨ν, -, hν⟩ :=
    h.toIsEquivariantMomentMap.isEquivariantMomentMap_iff_exists_eq_add.1
      h'.toIsEquivariantMomentMap
  exact ⟨ν, hν⟩

/-- *Pullback along an equivariant map.* If $`f : N \to M` is a smooth {lean}`G`-equivariant map and
{lean}`μ` is the moment map of Hamiltonian torus data for {lean}`σ`, then $`\mu \circ f` is the
moment map of Hamiltonian torus data for the pullback $`f^* \sigma`. -/
theorem mpullback {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
    (h : σ.HamiltonianTorusData μ) {f : N → M} (hf : ContMDiff IN I' ∞ f)
    (hfg : ∀ (g : G) (y : N), f (g • y) = g • f y) :
    HamiltonianTorusData (SmoothForm.mpullback f hf σ) (μ ∘ f) where
  toIsEquivariantMomentMap := h.toIsEquivariantMomentMap.mpullback hf hfg
  mpullback_smul g := by
    -- Both sides pull `σ` back along `f`, since `f ∘ (g • ·) = (g • ·) ∘ f`.
    conv_rhs => rw [← h.mpullback_smul g]
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
    have hcomp : f ∘ (fun y : N ↦ g • y) = (fun x : M ↦ g • x) ∘ f := funext (hfg g)
    simp only [hcomp]

section Restrict

variable {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [CommGroup K]
  [LieGroup J (minSmoothness ℝ 3) K] [MulAction K M] [ContMDiffSMul J I' ∞ K M]

/-- *Restriction along a homomorphism.* If a commutative Lie group {lean}`K` acts through a
homomorphism {lean}`φ : K →* G` that is differentiable at the identity,
$`k \cdot x = \varphi k \cdot x`, then Hamiltonian torus data for {lean}`G` with moment map
{lean}`μ` restrict to Hamiltonian torus data for {lean}`K` with moment map
$`x \mapsto \mu(x) \circ d\varphi`, where $`d\varphi` is the differential of {lean}`φ` at the
identity. -/
theorem comp_monoidHom (h : σ.HamiltonianTorusData μ) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    σ.HamiltonianTorusData fun x ↦ (μ x).comp (φ.groupLieAlgebraMap J I).toLinearMap where
  toIsEquivariantMomentMap := h.toIsEquivariantMomentMap.comp_monoidHom φ hφ hsmul
  mpullback_smul k := by simpa only [hsmul] using h.mpullback_smul (φ k)

end Restrict

section Prod

variable {F H₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ F H₂}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold J ∞ N]

/-- *Diagonal products.* If a commutative Lie group acts on $`(M, \sigma)` and on $`(N, \tau)` with
Hamiltonian torus data {lean}`μ` and {lean}`ν`, its diagonal action on $`M \times N` carries
Hamiltonian torus data for the product form, with moment map $`(x, y) \mapsto \mu x + \nu y`. -/
theorem prod [MulAction G N] [ContMDiffSMul I J ∞ G N] {τ : SmoothTwoForm J N}
    {ν : N → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (h' : τ.HamiltonianTorusData ν) :
    (σ.prod τ).HamiltonianTorusData fun p ↦ μ p.1 + ν p.2 where
  toIsEquivariantMomentMap := h.toIsEquivariantMomentMap.prod h'.toIsEquivariantMomentMap
  mpullback_smul g := by
    have hg := mpullback_prodMap_prod (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ τ
    rw [h.mpullback_smul, h'.mpullback_smul] at hg
    -- On `M × N`, `g` acts by definition as the product map of its actions on the factors.
    exact hg

variable {E₂ HG₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [TopologicalSpace HG₂] {I₂ : ModelWithCorners ℝ E₂ HG₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [CommGroup G₂]
  [LieGroup I₂ (minSmoothness ℝ 3) G₂] [MulAction G₂ N] [ContMDiffSMul I₂ J ∞ G₂ N]

/-- *External products.* If {lean}`G` acts on $`(M, \sigma)` with Hamiltonian torus data {lean}`μ`
and {lean}`G₂` acts on $`(N, \tau)` with Hamiltonian torus data {lean}`ν`, then the componentwise
action of $`G \times G_2` on $`M \times N`, $`(g, g_2) \cdot (x, y) = (g \cdot x, g_2 \cdot y)`,
carries Hamiltonian torus data for the product form, with moment map
$`(x, y) \mapsto (\mu x, \nu y)`. Here the dual of the Lie algebra of $`G \times G_2` is identified
with the product of the duals by {name}`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`, so that
$`(x, y)` is sent to $`\mu x \circ pr_1 + \nu y \circ pr_2`, where $`pr_1` and $`pr_2` are the
differentials at the identity of the projections of $`G \times G_2`. -/
theorem prodMap [MulAction (G × G₂) (M × N)]
    [ContMDiffSMul (I.prod I₂) (I'.prod J) ∞ (G × G₂) (M × N)] {τ : SmoothTwoForm J N}
    {ν : N → Module.Dual ℝ (GroupLieAlgebra I₂ G₂)} (h : σ.HamiltonianTorusData μ)
    (h' : τ.HamiltonianTorusData ν)
    (hsmul : ∀ (g : G × G₂) (p : M × N), g • p = (g.1 • p.1, g.2 • p.2)) :
    (σ.prod τ).HamiltonianTorusData fun p ↦
      Lie.groupLieAlgebraDualProdDualEquivDual ℝ I G I₂ G₂ (μ p.1, ν p.2) where
  toIsEquivariantMomentMap := h.toIsEquivariantMomentMap.prodMap h'.toIsEquivariantMomentMap hsmul
  mpullback_smul g := by
    have hg := mpullback_prodMap_prod (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g.1)
      (ContMDiffSMul.contMDiff_const_smul (I := I₂) (I' := J) g.2) σ τ
    rw [h.mpullback_smul, h'.mpullback_smul] at hg
    simp only [hsmul]
    -- `Prod.map` of the two actions is by definition the factorwise action.
    exact hg

end Prod

end HamiltonianTorusData

end TauCeti.SmoothTwoForm
