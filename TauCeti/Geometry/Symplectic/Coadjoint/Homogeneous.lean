/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import scripts.DocRoles

set_option doc.verso true

/-!
# Coadjoint orbits as homogeneous manifolds; homogeneous Hamiltonian spaces

Let $`G` be a real Lie group with Lie algebra $`\mathfrak{g}`, fix $`\nu \in \mathfrak{g}^*`, and
let $`G` act on a manifold $`M` with a two-form $`\sigma`.

*The general construction.* Suppose a point $`x_0 \in M` satisfies the following:

* the orbit map $`g \mapsto g \cdot x_0` is smooth and onto $`M`;
* the coadjoint stabilizer $`G_{\nu}` is the stabilizer of $`x_0`;
* the orbit map pulls $`\sigma` back to the left-invariant Kirillov form $`\kappa_{\nu}` of $`\nu`
  ({name}`Module.Dual.leftInvariantKirillovForm`);
* the coadjoint orbit $`G / G_{\nu}` and $`M` have the same dimension.

Then $`[g] \mapsto g \cdot x_0` is a diffeomorphism $`G / G_{\nu} \simeq M`
({forward}`Module.Dual.coadjointOrbitDiffeomorph`). It pulls $`\sigma` back to the
Kirillov–Kostant–Souriau form $`\omega_{\nu}` ({name}`Module.Dual.coadjointOrbitForm`), and it is
equivariant. So $`M` with $`\sigma` is the coadjoint orbit of $`\nu` with its KKS form.

The map is well defined and injective because $`G_{\nu}` is the stabilizer of $`x_0`, and onto by
transitivity. It pulls $`\sigma` back to $`\omega_{\nu}` because $`\omega_{\nu}` is the unique form
pulling back to $`\kappa_{\nu}` along $`G \to G / G_{\nu}`
({name}`Module.Dual.eq_coadjointOrbitForm_iff`). Its differentials are injective because it pulls
$`\sigma` back to the nondegenerate form $`\omega_{\nu}`; no nondegeneracy of $`\sigma` is assumed.
So in equal dimensions it is a local diffeomorphism by the inverse function theorem. Instead of
computing the dimension of $`G / G_{\nu}`, it suffices that the differential of the orbit map is
onto at a single point ({forward}`Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`),
for instance when the generators of the action span a tangent space of $`M`.

*Homogeneous Hamiltonian spaces.* Let now $`G` act smoothly on $`M` with a coadjoint-equivariant
moment map $`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), fix
$`x \in M` and put $`\nu = \mu x`. The orbit map $`g \mapsto g \cdot x` pulls $`\sigma` back to the
left-invariant Kirillov form of $`\nu`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`).
On the right-invariant vector fields $`\xi^R, \eta^R` at $`g`, which the orbit map carries to the
fundamental vector fields $`\xi_M, \eta_M` at $`g \cdot x`, both forms take the value
$`\mu(g \cdot x)[\xi, \eta] = (\operatorname{Ad}^*_g \nu)[\xi, \eta]`: the pullback of $`\sigma`
because the moment cocycle of an equivariant moment map vanishes, and the Kirillov form because
$`g \mapsto \operatorname{Ad}^*_g \nu` is an equivariant moment map of it. If $`\mu` is injective,
the coadjoint stabilizer $`G_{\nu}` is the stabilizer of $`x`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_coadjointRepresentation_eq`). If
moreover the fundamental vector fields span the tangent space at $`x` and $`G` acts transitively,
the general construction gives a diffeomorphism

$`G / G_{\nu} \simeq M`,  $`[g] \mapsto g \cdot x`

({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`), which is a
symplectomorphism from $`(G / G_{\nu}, \omega_{\nu})` to $`(M, \sigma)`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm)}`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`),
is equivariant, and carries the orbit map $`[g] \mapsto \operatorname{Ad}^*_g \nu` of the coadjoint
orbit to $`\mu`. This is the sense in which a homogeneous Hamiltonian $`G`-space whose moment map is
injective is a coadjoint orbit with its KKS form.

The coadjoint orbits of $`\operatorname{SO}(3)` as spheres
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Sphere.Quotient")}`TauCeti.coadjointOrbitSphereDiffeomorph`,
through the general construction) and those of $`U(n + 1)` as complex projective spaces
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace")}`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`,
through the moment map) are instances.

## Main definitions

* {forward}`Module.Dual.coadjointOrbitDiffeomorph`: the diffeomorphism $`[g] \mapsto g \cdot x_0`
  from the coadjoint orbit $`G / G_{\nu}` onto $`M`.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`: the
  diffeomorphism $`[g] \mapsto g \cdot x` from the coadjoint orbit of $`\mu x` onto $`M`.

## Main results

* {forward}`Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`: a surjective
  differential of the orbit map at one point gives the dimension count.
* {forward}`Module.Dual.coadjointOrbitDiffeomorph_mk`,
  {forward}`Module.Dual.coadjointOrbitDiffeomorph_symm_smul`,
  {forward}`Module.Dual.coadjointOrbitDiffeomorph_smul`: its values $`[g] \mapsto g \cdot x_0`, its
  inverse and its equivariance.
* {forward}`Module.Dual.mpullback_coadjointOrbitDiffeomorph`: it pulls $`\sigma` back to the KKS
  form.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`:
  the orbit map of $`x` pulls $`\sigma` back to the left-invariant Kirillov form of $`\mu x`.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_coadjointRepresentation_eq`: for
  an injective moment map, the coadjoint stabilizer of $`\mu x` is the stabilizer of $`x`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm)}`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`:
  the diffeomorphism pulls $`\sigma` back to the Kirillov–Kostant–Souriau form.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`: it
  intertwines the orbit map of the coadjoint orbit with $`\mu`.

## References

* B. Kostant, _Quantization and unitary representations_, Lecture Notes in Mathematics 170,
  Springer, 1970 (homogeneous Hamiltonian spaces cover coadjoint orbits).
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1, Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Module.Dual

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  {σ : SmoothTwoForm I' M} {x₀ : M}

variable (ν)

/-- The coadjoint stabilizer `G_ν`. -/
local notation "Gν" => Representation.stabilizer (coadjointRepresentation ℝ I G) ν

/-- The model of the coadjoint orbit `G ⧸ G_ν`. -/
local notation "𝓘O" => 𝓘(ℝ, Subgroup.QuotientModelSpace I Gν)

variable (hsmul : ContMDiff I I' ∞ fun g : G ↦ g • x₀)
  (hstab : (coadjointRepresentation ℝ I G).stabilizer ν = MulAction.stabilizer G x₀)
  (hform : SmoothForm.mpullback (fun g : G ↦ g • x₀) hsmul σ = ν.leftInvariantKirillovForm)

/-- The map $`[g] \mapsto g \cdot x_0` from the coadjoint orbit $`G / G_{\nu}` to {lean}`M`: the
orbit map {name}`MulAction.ofQuotientStabilizer` of {lean}`x₀`, read on $`G / G_{\nu}` through
$`G_{\nu} = G_{x_0}`. -/
private def orbitQuotientMap : G ⧸ Gν → M :=
  MulAction.ofQuotientStabilizer G x₀ ∘ Subgroup.quotientEquivOfEq hstab

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] in
/-- The map $`[g] \mapsto g \cdot x_0` composed with the projection $`G \to G / G_{\nu}` is the
orbit map $`g \mapsto g \cdot x_0`. -/
private theorem orbitQuotientMap_comp_mk :
    orbitQuotientMap ν hstab ∘ (QuotientGroup.mk : G → G ⧸ Gν) = fun g : G ↦ g • x₀ := by
  funext g
  simp [orbitQuotientMap, Subgroup.quotientEquivOfEq_mk, MulAction.ofQuotientStabilizer_mk]

omit [IsManifold I' ∞ M] in
include hsmul in
private theorem contMDiff_orbitQuotientMap : ContMDiff 𝓘O I' ∞ (orbitQuotientMap ν hstab) :=
  (ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 hsmul

include hform in
private theorem mpullback_orbitQuotientMap :
    SmoothForm.mpullback (orbitQuotientMap ν hstab) (contMDiff_orbitQuotientMap ν hsmul hstab)
      σ = ν.coadjointOrbitForm := by
  rw [eq_coadjointOrbitForm_iff ν
      ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff,
    SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ hsmul (orbitQuotientMap_comp_mk ν hstab), hform]

include hform in
/-- The differentials of $`[g] \mapsto g \cdot x_0` are injective: it pulls {lean}`σ` back to the
nondegenerate KKS form. -/
private theorem injective_mfderiv_orbitQuotientMap (y : G ⧸ Gν) :
    Function.Injective (mfderiv 𝓘O I' (orbitQuotientMap ν hstab) y) :=
  SmoothTwoForm.injective_mfderiv_of_isNondegenerate_mpullback
    (contMDiff_orbitQuotientMap ν hsmul hstab)
    (mpullback_orbitQuotientMap ν hsmul hstab hform ▸
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate) y

include hsmul hstab hform in
/-- *The dimension count from a surjective differential.* If the orbit map $`h \mapsto h \cdot x_0`
has a surjective differential at some {lean}`g`, then the coadjoint orbit $`G / G_{\nu}` has the
dimension of {lean}`M`: the differential of $`[h] \mapsto h \cdot x_0` at $`[g]` is injective
because it pulls {lean}`σ` back to the nondegenerate KKS form, and onto because the orbit map
factors through it. -/
theorem finrank_quotientModelSpace_eq_of_surjective_mfderiv {g : G}
    (hsurj : Function.Surjective (mfderiv I I' (fun h : G ↦ h • x₀) g)) :
    finrank ℝ (Subgroup.QuotientModelSpace I Gν) = finrank ℝ E' := by
  have hπ := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff
  refine (LinearEquiv.ofBijective (mfderiv 𝓘O I' (orbitQuotientMap ν hstab) g).toLinearMap
    ⟨injective_mfderiv_orbitQuotientMap ν hsmul hstab hform g, fun v ↦ ?_⟩).finrank_eq
  obtain ⟨w, rfl⟩ := hsurj v
  refine ⟨mfderiv I 𝓘O QuotientGroup.mk g w, ?_⟩
  rw [ContinuousLinearMap.coe_coe, ← mfderiv_comp_apply_of_eq g
    ((contMDiff_orbitQuotientMap ν hsmul hstab _).mdifferentiableAt (by simp))
    ((hπ g).mdifferentiableAt (by simp)) rfl, orbitQuotientMap_comp_mk ν hstab]

variable [FiniteDimensional ℝ E'] (htrans : Function.Surjective fun g : G ↦ g • x₀)
  (hdim : finrank ℝ (Subgroup.QuotientModelSpace I
    ((coadjointRepresentation ℝ I G).stabilizer ν)) = finrank ℝ E')

include hsmul hform hdim in
private theorem isLocalDiffeomorph_orbitQuotientMap :
    IsLocalDiffeomorph 𝓘O I' ∞ (orbitQuotientMap ν hstab) := fun y ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_orbitQuotientMap ν hsmul hstab).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_orbitQuotientMap ν hsmul hstab hform y) hdim

/-- *The coadjoint orbit of {lean}`ν` as a homogeneous manifold of a group action.* Let {lean}`G`
act on {lean}`M` with a two-form {lean}`σ`, and let $`x_0 \in M` have smooth surjective orbit map
$`g \mapsto g \cdot x_0`, stabilizer the coadjoint stabilizer $`G_{\nu}`, and orbit map pulling
{lean}`σ` back to the left-invariant Kirillov form of {lean}`ν`. If $`G / G_{\nu}` and {lean}`M`
have the same dimension, then $`[g] \mapsto g \cdot x_0` is a diffeomorphism
$`G / G_{\nu} \simeq M`. It pulls {lean}`σ` back to the Kirillov–Kostant–Souriau form of {lean}`ν`
({forward}`Module.Dual.mpullback_coadjointOrbitDiffeomorph`). -/
def coadjointOrbitDiffeomorph : Diffeomorph 𝓘O I' (G ⧸ Gν) M ∞ :=
  (isLocalDiffeomorph_orbitQuotientMap ν hsmul hstab hform hdim).diffeomorphOfBijective
    -- It is injective because `G_ν` is the stabilizer of `x₀`, and onto by transitivity.
    ⟨(MulAction.injective_ofQuotientStabilizer G x₀).comp (Equiv.injective _), fun x ↦
      (htrans x).elim fun g hg ↦ ⟨g, hg⟩⟩

include hsmul hform htrans hdim

private theorem coe_coadjointOrbitDiffeomorph :
    ⇑(ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim) = orbitQuotientMap ν hstab :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of {lean}`g` to $`g \cdot x_0`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (g : G) :
    ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim g = g • x₀ := by
  rw [coe_coadjointOrbitDiffeomorph]
  exact congr_fun (orbitQuotientMap_comp_mk ν hstab) g

/-- The inverse of the diffeomorphism sends $`g \cdot x_0` to the coset of {lean}`g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (g : G) :
    (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim).symm (g • x₀) = g := by
  rw [← ν.coadjointOrbitDiffeomorph_mk hsmul hstab hform htrans hdim g,
    Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends $`h \cdot y` to
{lean}`h • ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (h : G) (y : G ⧸ Gν) :
    ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim (h • y) =
      h • ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

/-- *The diffeomorphism is a symplectomorphism*: it pulls {lean}`σ` back to the
Kirillov–Kostant–Souriau form of {lean}`ν`. -/
@[simp]
theorem mpullback_coadjointOrbitDiffeomorph :
    SmoothForm.mpullback (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim)
        (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim).contMDiff σ =
      ν.coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_orbitQuotientMap ν hsmul hstab)
    (coe_coadjointOrbitDiffeomorph ν hsmul hstab hform htrans hdim),
    mpullback_orbitQuotientMap ν hsmul hstab hform]

end Module.Dual

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The orbit map and the Kirillov form -/

/-- *The orbit map pulls {lean}`σ` back to the Kirillov form.* For a coadjoint-equivariant moment
map {lean}`μ`, the orbit map $`g \mapsto g \cdot x` pulls {lean}`σ` back to the left-invariant
Kirillov form of {lean}`μ x`. On the right-invariant vector fields generated by $`\xi, \eta` at
$`g`, both forms take the value $`\mu(g \cdot x)[\xi, \eta]`. -/
theorem mpullback_smul_const_eq_leftInvariantKirillovForm [I.Boundaryless]
    (h : σ.IsEquivariantMomentMap μ) (x : M) :
    SmoothForm.mpullback (fun g : G ↦ g • x) (ContMDiffSMul.contMDiff_smul_const x) σ =
      (μ x).leftInvariantKirillovForm := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine SmoothBundleForm.ext_eval₂ fun g v w ↦ ?_
  -- Write `v` and `w` as the right-invariant vector fields of `ξ` and `η` at `g`.
  obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).2 v
  obtain ⟨η, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).2 w
  dsimp only
  -- The Kirillov form side: `g ↦ Ad*_g (μ x)` is an equivariant moment map of it.
  have hK := SmoothTwoForm.momentCocycle_eq_zero_iff.1
    ((μ x).isEquivariantMomentMap_leftInvariantKirillovForm.momentCocycle_eq_zero g) ξ η
  simp only [InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_eq_mulRightInvariantVectorField] at hK
  -- The `σ` side: the orbit map carries the generators to fundamental vector fields at `g • x`.
  rw [SmoothForm.eval₂_mpullback, mfderiv_smul_mulRightInvariantVectorField,
    mfderiv_smul_mulRightInvariantVectorField, hK, ← h.apply_smul]
  simpa only [InfinitesimalAction.fundamental_apply] using
    SmoothTwoForm.momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero (g • x)) ξ η

/-! ### Stabilizers -/

/-- *For an injective moment map, the coadjoint stabilizer of {lean}`μ x` is the stabilizer of
{lean}`x`.* An element fixing {lean}`x` fixes {lean}`μ x` by equivariance, and conversely an element
fixing {lean}`μ x` sends {lean}`x` to a point with the same value of {lean}`μ`. -/
theorem stabilizer_coadjointRepresentation_eq (h : σ.IsEquivariantMomentMap μ)
    (hμ : Injective μ) (x : M) :
    (coadjointRepresentation ℝ I G).stabilizer (μ x) = MulAction.stabilizer G x := by
  refine le_antisymm (fun g hg ↦ ?_) (h.stabilizer_le_stabilizer_coadjointRepresentation x)
  rw [Representation.mem_stabilizer, ← h.apply_smul] at hg
  exact MulAction.mem_stabilizer_iff.2 (hμ hg)

/-! ### The diffeomorphism -/

variable (h : σ.IsEquivariantMomentMap μ) (hμ : Injective μ) (x : M)
  (hx : (InfinitesimalAction.fundamental I G I' M).orbitTangent x = ⊤)

variable [I.Boundaryless]

include h hμ hx in
/-- The coadjoint orbit has the dimension of {lean}`M` when the fundamental vector fields span the
tangent space at {lean}`x`: they are the values at $`1` of the differential of the orbit map, which
is then onto at $`1`. -/
private theorem finrank_quotientModelSpace_eq :
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) =
      finrank ℝ E' := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (μ x).finrank_quotientModelSpace_eq_of_surjective_mfderiv
    (ContMDiffSMul.contMDiff_smul_const x) (h.stabilizer_coadjointRepresentation_eq hμ x)
    (h.mpullback_smul_const_eq_leftInvariantKirillovForm x) (g := 1) fun v ↦ ?_
  obtain ⟨ξ, hξ⟩ := ((InfinitesimalAction.fundamental I G I' M).mem_orbitTangent_iff x (v := v)).1
    (hx ▸ Submodule.mem_top)
  exact ⟨ξ, by rw [← hξ, InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]⟩

variable [FiniteDimensional ℝ E'] [MulAction.IsPretransitive G M]

/-- *A homogeneous Hamiltonian space with injective moment map is a coadjoint orbit.* Let {lean}`G`
act transitively on {lean}`M` with a coadjoint-equivariant moment map {lean}`μ` of {lean}`σ` which
is injective, and let the fundamental vector fields span the tangent space at {lean}`x`. Then
$`[g] \mapsto g \cdot x` is a diffeomorphism from the homogeneous coadjoint orbit $`G / G_{\nu}` of
$`\nu = \mu x` onto {lean}`M`. It pulls {lean}`σ` back to the Kirillov–Kostant–Souriau form
({forward}`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`),
and the orbit map $`[g] \mapsto \operatorname{Ad}^*_g \nu` becomes {lean}`μ`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`). It is the
case of a moment map of the general construction {name}`Module.Dual.coadjointOrbitDiffeomorph`. -/
def coadjointOrbitDiffeomorph :
    Diffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) M ∞ :=
  (μ x).coadjointOrbitDiffeomorph (ContMDiffSMul.contMDiff_smul_const x)
    (h.stabilizer_coadjointRepresentation_eq hμ x)
    (h.mpullback_smul_const_eq_leftInvariantKirillovForm x) (MulAction.surjective_smul G x)
    (finrank_quotientModelSpace_eq h hμ x hx)

/-- The diffeomorphism sends the coset of {lean}`g` to $`g \cdot x`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (g : G) : h.coadjointOrbitDiffeomorph hμ x hx g = g • x :=
  Dual.coadjointOrbitDiffeomorph_mk _ _ _ _ _ _ g

/-- The inverse of the diffeomorphism sends $`g \cdot x` to the coset of {lean}`g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (g : G) :
    (h.coadjointOrbitDiffeomorph hμ x hx).symm (g • x) = g :=
  Dual.coadjointOrbitDiffeomorph_symm_smul _ _ _ _ _ _ g

/-- The diffeomorphism is equivariant: it sends $`k \cdot y` to
{lean}`k • h.coadjointOrbitDiffeomorph hμ x hx y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (k : G)
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    h.coadjointOrbitDiffeomorph hμ x hx (k • y) = k • h.coadjointOrbitDiffeomorph hμ x hx y :=
  Dual.coadjointOrbitDiffeomorph_smul _ _ _ _ _ _ k y

/-- *The diffeomorphism intertwines the orbit map with the moment map.* The point {lean}`y` of the
coadjoint orbit of $`\nu = \mu x`, which is the covector $`\operatorname{Ad}^*_g \nu` for
$`y = [g]`, is the value of {lean}`μ` at its image in {lean}`M`. -/
theorem apply_coadjointOrbitDiffeomorph
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    μ (h.coadjointOrbitDiffeomorph hμ x hx y) =
      (coadjointRepresentation ℝ I G).orbitMap (μ x) y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [coadjointOrbitDiffeomorph_mk, Representation.orbitMap_mk, h.apply_smul]

/-- *The diffeomorphism is a symplectomorphism.* It pulls {lean}`σ` back to the
Kirillov–Kostant–Souriau form of {lean}`μ x`. -/
theorem mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm :
    SmoothForm.mpullback (h.coadjointOrbitDiffeomorph hμ x hx)
        (h.coadjointOrbitDiffeomorph hμ x hx).contMDiff σ =
      (μ x).coadjointOrbitForm :=
  Dual.mpullback_coadjointOrbitDiffeomorph _ _ _ _ _ _

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
