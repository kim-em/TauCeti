/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Toric.Delzant.Quotient.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form of the Delzant quotient

Let $`i`, an additive group homomorphism from $`N` to $`V`, be an integral lattice and $`(u, c)` the
facet presentation of a Delzant polytope $`\Delta` with $`d` facets in a space $`V` of dimension
$`n`. Delzant's construction realizes $`\Delta` as the moment polytope of the symplectic reduction
$`M_{\Delta} = Z / N_{\Delta}` of $`\mathbb{C}^{\iota}`: $`Z` is the zero level of the moment map
$`z \mapsto \mu(z)|_{\mathfrak{n}}` of the kernel torus
$`N_{\Delta} \subseteq (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`, whose Lie algebra is
$`\mathfrak{n} = \ker \beta_{\mathbb{R}}`.
{module}`TauCeti.Geometry.Toric.Delzant.Quotient.Manifold` makes $`M_{\Delta}` a smooth manifold for
which the projection $`Z \to M_{\Delta}` is a submersion. This file puts the reduced symplectic form
on it: the restriction $`i^* \omega` to $`Z` of the standard symplectic form
$`\omega = \Sigma dq_j \land dp_j` of $`\mathbb{C}^{\iota}` descends to a symplectic form
$`\omega_{\Delta}` on $`M_{\Delta}`
({forward}`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm`,
{forward}`TauCeti.Toric.IsDelzant.isSymplectic_delzantQuotientSymplecticForm`), the unique two-form
with $`\pi^* \omega_{\Delta} = i^* \omega`
({forward}`TauCeti.Toric.IsDelzant.eq_delzantQuotientSymplecticForm_iff`). This is the
Marsden–Weinstein–Meyer reduced form of the Delzant quotient.

The descent {name}`TauCeti.SmoothForm.descendedForm` along the surjective submersion
$`Z \to M_{\Delta}` needs $`i^* \omega` to be basic, and is symplectic exactly when the null
directions of $`i^* \omega` are the vertical directions of the projection
({name}`TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff`). Both are identified with the orbit
directions $`\mathfrak{n} \cdot x` of the kernel torus
({name}`TauCeti.Toric.kernelTorusOrbitTangent`).

* *The vertical directions of the projection.* The vertical tangent vectors of $`Z \to M_{\Delta}`
  are exactly those carried by the inclusion into $`\mathfrak{n} \cdot x`
  ({name}`TauCeti.Toric.IsDelzant.ker_mfderiv_delzantQuotientMk_eq_comap`, in
  {module}`TauCeti.Geometry.Toric.Delzant.Quotient.Manifold`).
* *The null directions of $`i^* \omega`.* By the moment map equation
  $`\omega(t_M(x), v) = d\langle\mu, t\rangle_x(v)`
  ({name}`TauCeti.Toric.hamiltonianVectorField_delzantMomentMap`), the tangent space
  $`\ker d\mu_{\mathfrak{n}}` of the level is the symplectic orthogonal of $`\mathfrak{n} \cdot x`
  ({forward}`TauCeti.Toric.ker_fderiv_delzantMomentMap_comp`). So the null directions of
  $`i^* \omega` at $`x` are the vectors carried by the inclusion into
  $`(\mathfrak{n} \cdot x)^{\omega^{\omega}} = \mathfrak{n} \cdot x`
  ({forward}`TauCeti.Toric.IsDelzant.ker_bilinFormAt_mpullback_coe_delzantLevel`).
* *Basicness.* The torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts by rotations, which preserve
  $`\omega`, so it preserves $`i^* \omega`
  ({forward}`TauCeti.Toric.IsDelzant.mpullback_vadd_mpullback_coe_delzantLevel`), and so does the
  kernel torus ({forward}`TauCeti.Toric.IsDelzant.mpullback_smul_mpullback_coe_delzantLevel`); its
  orbits are the fibres of the projection, and the vertical vectors are null for $`i^* \omega`
  ({forward}`TauCeti.Toric.IsDelzant.isBasic_mpullback_coe_delzantLevel`).

The level-form statements do not need the Delzant condition. For any simple presentation whose real
normals $`i(u(j))` span $`V`, the tangent space of the level is the symplectic orthogonal of
$`\mathfrak{n} \cdot x` ({forward}`TauCeti.Toric.range_mfderiv_coe_delzantLevel_eq_orthogonal`), the
null directions of $`i^* \omega` are those carried into $`\mathfrak{n} \cdot x`
({forward}`TauCeti.Toric.ker_bilinFormAt_mpullback_coe_delzantLevel`), and $`i^* \omega` is
invariant under the torus and the kernel torus
({forward}`TauCeti.Toric.mpullback_vadd_mpullback_coe_delzantLevel`,
{forward}`TauCeti.Toric.mpullback_smul_mpullback_coe_delzantLevel`). The
{name}`TauCeti.Toric.IsDelzant` versions above are their specializations, and the general versions
feed the orbifold charts of {module -checked}`TauCeti.Geometry.Toric.Delzant.Quotient.Orbifold`.

## Main definitions

* {forward}`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm` applied to hΔ and hi: the
  symplectic form $`\omega_{\Delta}` of the Delzant quotient.

## Main results

* {forward}`TauCeti.Toric.IsDelzant.isSymplectic_delzantQuotientSymplecticForm`: $`\omega_{\Delta}`
  is symplectic.
* {forward}`TauCeti.Toric.IsDelzant.mpullback_delzantQuotientMk_delzantQuotientSymplecticForm`,
  {forward}`TauCeti.Toric.IsDelzant.eq_delzantQuotientSymplecticForm_iff`: $`\omega_{\Delta}` is the
  unique two-form pulling back along $`Z \to M_{\Delta}` to the restriction of the standard
  symplectic form of $`\mathbb{C}^{\iota}`.
* {forward}`TauCeti.Toric.IsDelzant.ker_bilinFormAt_mpullback_coe_delzantLevel`: the null directions
  of the restricted form are those carried into the orbit directions $`\mathfrak{n} \cdot x`.
* {forward}`TauCeti.Toric.ker_bilinFormAt_mpullback_coe_delzantLevel`,
  {forward}`TauCeti.Toric.mpullback_smul_mpullback_coe_delzantLevel`: the kernel formula and
  kernel-torus invariance of the restricted form for any simple presentation whose real normals span
  $`V`.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 23 and 29.
-/

public section

noncomputable section

open Module Set Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The orbit directions and the tangent spaces of the level -/

/-- *The tangent space of the level is the symplectic orthogonal of the orbit directions.* The
kernel of the derivative at {lean}`x` of the moment map $`z \mapsto \mu(z)|_{\mathfrak{n}}` of the
kernel torus is the symplectic orthogonal of the tangent space $`\mathfrak{n} \cdot x` of its orbit
through {lean}`x`. -/
theorem ker_fderiv_delzantMomentMap_comp (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp
        (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) x).ker =
      stdSymplecticForm.orthogonal (kernelTorusOrbitTangent i u x) := by
  set f := fun y ↦ (delzantMomentMap c y).comp
    (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL
  have hf : DifferentiableAt ℝ f x :=
    ((contDiff_delzantMomentMap c (n := 1)).clm_comp contDiff_const).differentiable one_ne_zero x
  -- The component of `df_x` at `t ∈ 𝔫` is the derivative of the component `⟨μ, t⟩`.
  have hcomp (t) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      fderiv ℝ f x v t = fderiv ℝ (fun y ↦ delzantMomentMap c y t) x v := by
    -- `delzantMomentMap c y t` is the component `f y t`, with `t` read in `ℝ^ι`.
    change _ = fderiv ℝ (fun y ↦ f y t) x v
    rw [fderiv_clm_apply hf (differentiableAt_const t)]
    simp
  -- The moment map equation `ω(t_M(x), v) = d⟨μ, t⟩_x(v)`.
  have hmom (t : ι → ℝ) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      stdSymplecticForm (weightGenerator (-t) x) v =
        fderiv ℝ (fun y ↦ delzantMomentMap c y t) x v := by
    rw [← hamiltonianVectorField_delzantMomentMap, SymplecticForm.apply_hamiltonianVectorField]
  ext v
  rw [LinearMap.mem_ker, SymplecticForm.mem_orthogonal_iff]
  simp only [mem_kernelTorusOrbitTangent, forall_exists_index, and_imp]
  constructor
  · rintro h _ t ht rfl
    have h' : fderiv ℝ f x v ⟨t, ht⟩ = 0 := congrArg (fun L ↦ L ⟨t, ht⟩) h
    exact (hmom t v).trans ((hcomp ⟨t, ht⟩ v).symm.trans h')
  · intro h
    ext t
    exact (hcomp t v).trans ((hmom t v).symm.trans
      (h _ t t.property rfl))

variable [FiniteDimensional ℝ V]

/-! ### The level of a simple presentation -/

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))

/-- *The tangent space of the level.* The tangent space at {lean}`x` of the level $`Z`, embedded in
$`\mathbb{C}^{\iota}` by the differential of the inclusion, is the symplectic orthogonal of the
tangent space $`\mathfrak{n} \cdot x` of the orbit of the kernel torus through {lean}`x`. -/
theorem range_mfderiv_coe_delzantLevel_eq_orthogonal (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    LinearMap.range (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap =
      stdSymplecticForm.orthogonal (kernelTorusOrbitTangent i u x) := by
  rw [← ker_fderiv_delzantMomentMap_comp]
  exact range_mfderiv_coe_delzantLevel hΔ hβ x

/-! ### The restricted form on the level -/

/-- *The null directions of the restricted form are the orbit directions.* The kernel at {lean}`x`
of the restriction $`i^* \omega` to the level $`Z` of the standard symplectic form $`\omega` of
$`\mathbb{C}^{\iota}` consists of the tangent vectors whose image in $`\mathbb{C}^{\iota}` lies in
the tangent space $`\mathfrak{n} \cdot x` of the orbit of the kernel torus: the tangent space of the
level is the symplectic orthogonal of $`\mathfrak{n} \cdot x`. -/
theorem ker_bilinFormAt_mpullback_coe_delzantLevel (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    haveI := isManifold_delzantLevel hΔ hβ ∞
    LinearMap.ker ((SmoothForm.mpullback
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth).bilinFormAt x) =
      (kernelTorusOrbitTangent i u x).comap
        (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  -- The differential of the inclusion, with values in `ℂ^ι`.
  let D : TangentSpace 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) x →L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x
  have heval (v w : TangentSpace 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) x) :
      (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth).bilinFormAt x v w =
      stdSymplecticForm (D v) (D w) := by
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback,
      SymplecticForm.fromTangentSpace_constSmooth_apply]
    -- Tangent vectors of `ℂ^ι` are read in `ℂ^ι` by the identity `fromTangentSpace`.
    rfl
  -- The tangent space of the level is the symplectic orthogonal of the orbit directions.
  exact (SymplecticForm.ker_eq_comap_orthogonal_range stdSymplecticForm (ι := D.toLinearMap)
    fun v w ↦ (heval v w).symm).trans (congrArg (Submodule.comap D.toLinearMap)
      ((congrArg stdSymplecticForm.orthogonal
        (range_mfderiv_coe_delzantLevel_eq_orthogonal hΔ hβ x)).trans
        (SymplecticForm.orthogonal_orthogonal stdSymplecticForm (kernelTorusOrbitTangent i u x))))

/-- *The torus preserves the restricted form.* Each element {lean}`θ` of the torus acts on
$`\mathbb{C}^{\iota}` by a rotation, which preserves the standard symplectic form $`\omega`, so it
preserves the restriction $`i^* \omega` of $`\omega` to the level. -/
theorem mpullback_vadd_mpullback_coe_delzantLevel (θ : ι → AddCircle (2 * π)) :
    letI := delzantLevelChartedSpace hΔ hβ
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffVAdd_delzantLevel hΔ hβ
    SmoothForm.mpullback (fun z : delzantLevel i u c ↦ θ +ᵥ z)
        (ContMDiffVAdd.contMDiff_const_vadd (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) θ)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffVAdd_delzantLevel hΔ hβ
  set R := torusRotation θ
  have hRs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ R := R.contMDiff
  have hR : SmoothForm.mpullback R hRs stdSymplecticForm.constSmooth =
      stdSymplecticForm.constSmooth := by
    refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
    rw [SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq,
      SymplecticForm.fromTangentSpace_constSmooth_apply, mvfderiv_eq_fderiv, R.fderiv]
    exact stdSymplecticForm_torusRotation _ v w
  -- The inclusion intertwines the action on the level with the rotation `R` of `ℂ^ι`.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ (contMDiff_coe_delzantLevel hΔ hβ) hRs
    (funext fun z ↦ coe_vadd_delzantLevel θ z), hR]

/-- *The restricted form is invariant under the kernel torus*, which acts on the level through
its angles. -/
theorem mpullback_smul_mpullback_coe_delzantLevel (hi : IsIntegralLattice i)
    (k : kernelTorus i u) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    SmoothForm.mpullback (fun z : delzantLevel i u c ↦ k • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) k)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth := by
  simp only [kernelTorus_smul_eq_vadd]
  exact mpullback_vadd_mpullback_coe_delzantLevel hΔ hβ _

end Simple

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-! ### The restricted form on the level -/

/-- *The null directions of the restricted form are the orbit directions.* The kernel at {lean}`x`
of the restriction $`i^* \omega` to the level $`Z` of the standard symplectic form $`\omega` of
$`\mathbb{C}^{\iota}` consists of the tangent vectors whose image in $`\mathbb{C}^{\iota}` lies in
the tangent space $`\mathfrak{n} \cdot x` of the orbit of the kernel torus: the tangent space of the
level is the symplectic orthogonal of $`\mathfrak{n} \cdot x`. -/
theorem ker_bilinFormAt_mpullback_coe_delzantLevel (x : delzantLevel i u c) :
    letI := hΔ.delzantLevelChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    LinearMap.ker ((SmoothForm.mpullback
        ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth).bilinFormAt x) =
      (kernelTorusOrbitTangent i u x).comap
        (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap :=
  Toric.ker_bilinFormAt_mpullback_coe_delzantLevel _ _ x

/-- *The torus preserves the restricted form.* Each element {lean}`θ` of the torus acts on
$`\mathbb{C}^{\iota}` by a rotation, which preserves the standard symplectic form $`\omega`, so it
preserves the restriction $`i^* \omega` of $`\omega` to the level. -/
theorem mpullback_vadd_mpullback_coe_delzantLevel (θ : ι → AddCircle (2 * π)) :
    letI := hΔ.delzantLevelChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.contMDiffVAdd_delzantLevel hi
    SmoothForm.mpullback (fun z : delzantLevel i u c ↦ θ +ᵥ z)
        (ContMDiffVAdd.contMDiff_const_vadd (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) θ)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth :=
  Toric.mpullback_vadd_mpullback_coe_delzantLevel _ _ θ

/-- *The restricted form is invariant under the kernel torus*, which acts on the level through
its angles. -/
theorem mpullback_smul_mpullback_coe_delzantLevel (k : kernelTorus i u) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.contMDiffSMul_kernelTorus hi
    SmoothForm.mpullback (fun z : delzantLevel i u c ↦ k • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) k)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth :=
  Toric.mpullback_smul_mpullback_coe_delzantLevel _ _ hi k

/-- *The restricted form is basic* for the projection onto the Delzant quotient: it is invariant
under the kernel torus, whose orbits are the fibres of the projection, and the vertical tangent
vectors of the projection are its null directions. -/
theorem isBasic_mpullback_coe_delzantLevel :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
      (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth).val := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffSMul_kernelTorus hi
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun (k : kernelTorus i u) z ↦ k • z)
    ((hΔ.isSubmersion_delzantQuotientMk hi).contMDiff.mdifferentiable (by simp))
    (fun k ↦ (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) k
      (n := ∞)).mdifferentiable (by simp))
    (fun k ↦ funext fun z ↦ DelzantQuotient.mk_eq_mk_iff_exists_smul.2 ⟨k, rfl⟩)
    (fun z z' h ↦ .inr (DelzantQuotient.mk_eq_mk_iff_exists_smul.1 h.symm))
    -- Vertical vectors are null directions of the restricted form.
    (fun z v _ hj ↦ SmoothTwoForm.apply_eq_zero_of_ker_mfderiv_le
      ((hΔ.ker_bilinFormAt_mpullback_coe_delzantLevel hi z).trans
        (hΔ.ker_mfderiv_delzantQuotientMk_eq_comap hi z).symm).ge v hj) fun k ↦ by
      simpa only [SmoothForm.coe_mpullback] using
        congrArg Subtype.val (hΔ.mpullback_smul_mpullback_coe_delzantLevel hi k)

/-! ### The symplectic form of the Delzant quotient -/

/-- *The symplectic form of the Delzant quotient* $`M_{\Delta} = Z / N_{\Delta}`: the descent along
the projection $`Z \to M_{\Delta}` of the restriction $`i^* \omega` to the level $`Z` of the
standard symplectic form $`\omega = \Sigma dq_j \land dp_j` of $`\mathbb{C}^{\iota}`. It is the
unique two-form on $`M_{\Delta}` pulling back to $`i^* \omega`
({forward}`TauCeti.Toric.IsDelzant.eq_delzantQuotientSymplecticForm_iff`), and it is symplectic
({forward}`TauCeti.Toric.IsDelzant.isSymplectic_delzantQuotientSymplecticForm`). -/
def delzantQuotientSymplecticForm :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) :=
  letI := hΔ.delzantLevelChartedSpace hi
  letI := hΔ.delzantQuotientChartedSpace hi
  haveI := hΔ.isManifold_delzantLevel hi ∞
  haveI := hΔ.isManifold_delzantQuotient hi
  SmoothForm.descendedForm (hΔ.isSubmersion_delzantQuotientMk hi) DelzantQuotient.mk_surjective
    _ (hΔ.isBasic_mpullback_coe_delzantLevel hi)

/-- The symplectic form of the Delzant quotient pulls back along the projection $`Z \to M_{\Delta}`
to the restriction to the level $`Z` of the standard symplectic form of $`\mathbb{C}^{\iota}`. -/
theorem mpullback_delzantQuotientMk_delzantQuotientSymplecticForm :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff (hΔ.delzantQuotientSymplecticForm hi) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  exact SmoothForm.mpullback_descendedForm

/-- *The symplectic form of the Delzant quotient is characterized by its pullback*: a two-form on
$`M_{\Delta}` is the symplectic form of the Delzant quotient exactly when it pulls back along the
projection $`Z \to M_{\Delta}` to the restriction to $`Z` of the standard symplectic form of
$`\mathbb{C}^{\iota}`. -/
theorem eq_delzantQuotientSymplecticForm_iff
    {η : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c)} :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    η = hΔ.delzantQuotientSymplecticForm hi ↔
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
          (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff η =
        SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.constSmooth := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  exact SmoothForm.eq_descendedForm_iff

/-- *The Delzant quotient is a symplectic manifold.* The descent of the standard symplectic form of
$`\mathbb{C}^{\iota}` to $`M_{\Delta}` is closed and nondegenerate: closed because the restriction
to the level is, and nondegenerate because the null directions of the restriction are exactly the
orbit directions of the kernel torus, the vertical directions of the projection. -/
theorem isSymplectic_delzantQuotientSymplecticForm :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    (hΔ.delzantQuotientSymplecticForm hi).IsSymplectic := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  exact SmoothTwoForm.isSymplectic_descendedForm_iff.2
    ⟨(SymplecticForm.isClosed_constSmooth stdSymplecticForm).mpullback _
      (hΔ.contMDiff_coe_delzantLevel hi), fun x ↦
      (hΔ.ker_bilinFormAt_mpullback_coe_delzantLevel hi x).trans
        (hΔ.ker_mfderiv_delzantQuotientMk_eq_comap hi x).symm⟩


end IsDelzant

end TauCeti.Toric
