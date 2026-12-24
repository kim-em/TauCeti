/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Floer.Transversality.WeakCokernel
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian variations and the cokernel of the linearized Floer operator on $`W^{1,p}`

Let $`U \subseteq \mathbb{R} \times \mathbb{R}` be a connected open set with a conformal weight
$`\rho`, such as the pair of pants $`\mathbb{C} \setminus \{0, 1\}` with its cylindrical weight, and
let $`1 < p < \infty`. The nonlinear conformal Floer section
{name}`TauCeti.SymplecticForm.floerConformalSection` is defined on the Sobolev space
$`W^{1,p}_0(U, V)` of the metric $`\rho (ds^2 + dt^2)`, for $`2 < p < \infty`, and its derivative at
a point $`w + \xi` is the realization $`D_u` =
{name}`TauCeti.SymplecticForm.floerConformalW1pOperator` from $`W^{1,p}_0(U, V)` to
$`L^p(U, \rho\, ds\, dt; V)` of the linearized Floer operator along $`u = w + \xi`, in the
orthonormal frame of the metric. Adding a variation $`\delta K` to the $`ds` component $`K_s` of the
perturbation moves the Floer equation at $`u` by $`-X_{\delta K}(u)`
({name}`TauCeti.SymplecticForm.floerOperator_add_sub_floerOperator`), that is by
$`-\rho^{-1/2} X_{\delta K}(u)` in the orthonormal frame. These are the directions of the universal
operator of a family of perturbations $`K_s + \sum c_i \delta K_i`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal")}`TauCeti.SymplecticForm.floerConformalSection_sub_floerConformalSection_add_ae_eq`).

This file proves that these directions, for smooth variations supported near the graph of $`u`
over any nonempty open subset $`O` of $`U`, detect the whole cokernel of $`D_u` on $`W^{1,p}`:

* {forward_lean}`TauCeti.SymplecticForm.conformalHamiltonianVariationsOn ω U ρ p u W`
  is the set of classes in $`L^p(U, \rho\, ds\, dt; V)` of the fields
  $`-\rho^{-1/2} X_{\delta K}(u)`, for smooth $`\delta K` with compact support in
  $`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`. Such a field lies
  in every $`L^p` of the area measure when the support of $`\delta K` lies over $`U` and $`u` is
  continuous on $`U`
  ({forward}`TauCeti.SymplecticForm.memLp_inv_sqrt_smul_hamiltonianVectorField_comp`).
* *Surjectivity.* When $`D_u` has closed range of finite codimension, as a Fredholm operator does,
  its range and these variations span $`L^p(U, \rho\, ds\, dt; V)`
  ({forward (full := TauCeti.SymplecticForm.range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top)}`range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top`),
  and finitely many variations suffice
  ({forward (full := TauCeti.SymplecticForm.exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top)}`exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top`),
  all in the namespace {name}`TauCeti.SymplecticForm`.
* *Finitely many variations and their classes.* Equivalently, there are smooth variations
  $`\delta K_1, \dots, \delta K_n` of compact support in $`W` whose classes $`d_i` of
  $`-\rho^{-1/2} X_{\delta K_i}(u)` span $`L^p(U, \rho\, ds\, dt; V)` together with the range of
  $`D_u`
  ({forward (full := TauCeti.SymplecticForm.exists_hamiltonianVariations_range_floerConformalW1pOperator_sup_span_range_eq_top)}`exists_hamiltonianVariations_range_floerConformalW1pOperator_sup_span_range_eq_top`).
  At the reference map $`u = w`, this is the spanning hypothesis of the local parametric
  transversality theorems for the perturbed data $`(J, K_s + \sum c_i \delta K_i, K_t)`
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal")}`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff`).

This is the $`W^{1,p}` counterpart of the $`W^{1,2}` statement
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal")}`TauCeti.SymplecticForm.range_floerConformalSobolevOperator_sup_span_hamiltonianVariationsOn_eq_top`,
and the conformal counterpart of the cylinder statement
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective")}`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`,
both in the namespace {name}`TauCeti.SymplecticForm`. It is the surjectivity of the universal
operator that the parametric transversality theorems on $`W^{1,p}_0(U, V)` take as a hypothesis
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal")}`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerConformalSection_iff`).

The proof is the standard one (McDuff–Salamon, Proposition 3.2.1). The sum of the closed range of
$`D_u`, of finite codimension, and the span of the variations is closed, so by the Hahn–Banach
theorem it is everything once every continuous functional $`\Lambda` annihilating it vanishes. For a
uniformly convex $`V`, such as an inner product space, $`\Lambda` is integration against a covector
field $`\eta \in L^{p'}(U, \rho\, ds\, dt; V^\star)` ({name}`MeasureTheory.Lp.strongDualEquiv`).
These two steps are {name}`MeasureTheory.Lp.sup_span_eq_top_of_forall_ae_eq_zero`. Against Lebesgue
measure the pairing is integration against $`\sqrt{\rho} \eta`
({name}`TauCeti.ConformalSobolev.integral_sqrt_smul_apply_eq_integral_areaMeasure`), which is
locally $`L^{p'}` on $`U` ({name}`TauCeti.ConformalSobolev.memLpLoc_of_memLp_areaMeasure`). On the
orthonormal jet of a test section $`\xi`, $`D_u` is $`\rho^{-1/2} D_u \xi`
({name}`TauCeti.SymplecticForm.floerConformalW1pOperator_toW1p_ae_eq`), so $`\sqrt{\rho} \eta`
annihilates $`D_u \xi` for every test section $`\xi` and every variation $`-X_{\delta K}(u)` over
$`O`: it is a weak cokernel element of the universal operator, and such elements vanish
({name (full := TauCeti.SymplecticForm.ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub)}`ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub`,
in the namespace {name}`TauCeti.SymplecticForm`). So $`\eta = 0` and $`\Lambda = 0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 (the universal operator is onto) and
  Section 8.1 (perturbed pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

section Variations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} {u : ℝ × ℝ → V}
  {δK : ℝ × ℝ → V → ℝ}

/-- *Hamiltonian variations in the orthonormal frame are in every $`L^p` of the area measure.* For a
conformal weight {lean}`ρ` on {lean}`U`, a $`C^1` family {lean}`δK` of Hamiltonians with compact
support lying over {lean}`U`, and a map {lean}`u` continuous on {lean}`U`, the field
$`z \mapsto -\rho(z)^{-1/2} X_{\delta K(z)}(u(z))` lies in $`L^p` of the area measure $`\rho ds dt`
for every $`p`: it is continuous on {lean}`U` and vanishes outside the compact projection of the
support of {lean}`δK`. -/
theorem memLp_inv_sqrt_smul_hamiltonianVectorField_comp (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 1 (uncurry δK)) (hc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ) (hu : ContinuousOn u U) (q : ℝ≥0∞) :
    MemLp (fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z))) q
      (areaMeasure U ρ) := by
  have hX : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)) :=
    ω.continuous_uncurry_hamiltonianVectorField hδK
  have hsqrt : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) U :=
    (Real.continuous_sqrt.comp_continuousOn hρ.continuousOn).inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  refine memLp_areaMeasure_of_continuousOn hρ
    (hsqrt.smul (hX.comp_continuousOn (continuousOn_id.prodMk hu))).neg
    (hc.isCompact.image continuous_fst) (fun _ ⟨w, hw, hwz⟩ ↦ hwz ▸ (hδKU hw).1)
    (fun z hz ↦ ?_) q
  simp only [Pi.neg_apply, Pi.smul_apply', comp_apply, uncurry_apply_pair, id,
    ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz ⟨_, h, rfl⟩,
    smul_zero, neg_zero]

variable (ω U ρ p u) (W : Set ((ℝ × ℝ) × V))

/-- The *Hamiltonian variations* of the Floer operator along {lean}`u` on {lean}`U`, in the
orthonormal frame of the conformal metric $`\rho (ds^2 + dt^2)`, for perturbations supported in
$`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`: the classes in $`L^p(U, \rho\, ds\, dt; V)`
of the fields $`-\rho^{-1/2} X_{\delta K}(u)` for smooth families $`\delta K` of Hamiltonians with
compact support in {lean}`W`. The field $`-X_{\delta K}(u)` is the change of the Floer operator when
$`\delta K` is added to the $`ds` component of the perturbation
({name}`TauCeti.SymplecticForm.floerOperator_add_sub_floerOperator`).
-/
def conformalHamiltonianVariationsOn : Set (Lp V p (areaMeasure U ρ)) :=
  {g | ∃ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧
    HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧
      g =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z))}

variable {ω U ρ p u W}

/-- Membership in the Hamiltonian variations in the orthonormal frame. -/
theorem mem_conformalHamiltonianVariationsOn_iff {g : Lp V p (areaMeasure U ρ)} :
    g ∈ ω.conformalHamiltonianVariationsOn U ρ p u W ↔ ∃ δK : ℝ × ℝ → V → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
        tsupport (uncurry δK) ⊆ W ∧
          g =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z)) :=
  Iff.rfl

/-- The Hamiltonian variations in the orthonormal frame grow with the set {lean}`W` in which the
variations are supported. -/
theorem conformalHamiltonianVariationsOn_mono {W' : Set ((ℝ × ℝ) × V)} (hW : W ⊆ W') :
    ω.conformalHamiltonianVariationsOn U ρ p u W ⊆ ω.conformalHamiltonianVariationsOn U ρ p u W' :=
  fun _ ⟨δK, hδK, hc, hs, hg⟩ ↦ ⟨δK, hδK, hc, hs.trans hW, hg⟩

/-- *Every variation gives a Hamiltonian variation in the orthonormal frame.* For a smooth family
{lean}`δK` with compact support in {lean}`W`, the class of $`-\rho^{-1/2} X_{\delta K}(u)` in
$`L^p(U, \rho\, ds\, dt; V)` is a Hamiltonian variation. The field is in $`L^p` when the support of
{lean}`δK` lies over {lean}`U` and {lean}`u` is continuous on {lean}`U`
({name}`TauCeti.SymplecticForm.memLp_inv_sqrt_smul_hamiltonianVectorField_comp`). -/
theorem toLp_mem_conformalHamiltonianVariationsOn (hδK : ContDiff ℝ (⊤ : ℕ∞) (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hW : tsupport (uncurry δK) ⊆ W)
    (hX : MemLp (fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (u z))) p
      (areaMeasure U ρ)) :
    hX.toLp _ ∈ ω.conformalHamiltonianVariationsOn U ρ p u W :=
  ⟨δK, hδK, hc, hW, hX.coeFn_toLp⟩

end Variations

section Cokernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Cokernel elements are weak cokernel elements on {lean}`U`.* A covector field {lean}`η`
annihilating the range of $`D_u : W^{1,p}_0(U, V) \to L^p(U, \rho\, ds\, dt; V)` for the area
measure gives, against Lebesgue measure, the covector field $`\sqrt{\rho} \eta` annihilating
$`D_u \xi` for every smooth map {lean}`ξ` with compact support in {lean}`U`: on the orthonormal jet
of {lean}`ξ`, $`D_u` is $`\rho^{-1/2} D_u \xi`. -/
private theorem integral_sqrt_smul_floerLinearization_eq_zero (hρ : IsWeight U ρ)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ∀ x, ∫ z, η z (ω.floerConformalW1pOperator U ρ p J Ks Kt u x z) ∂areaMeasure U ρ = 0)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ⊆ U) :
    ∫ z, (√(ρ z) • η z) (ω.floerLinearization J Ks Kt u ξ z) = 0 := by
  set ξ' : testSection V U :=
    ⟨ξ, mem_testSection_iff.2 ⟨hξ.of_le (WithTop.coe_le_coe.2 le_top), hξc, hξU⟩⟩
  rw [integral_sqrt_smul_apply_eq_integral_areaMeasure hρ η fun z hz ↦
    ω.floerLinearization_of_notMem_tsupport J Ks Kt u fun h ↦ hz (hξU h), ← hη (toW1p p hρ ξ')]
  exact integral_congr_ae ((ω.floerConformalW1pOperator_toW1p_ae_eq (p := p) hρ hM ξ').mono
    fun z hz ↦ by simp only [hz, ξ'])

omit [Fact (1 ≤ p)] in
/-- *Annihilating the Hamiltonian variations.* A covector field {lean}`η` annihilating every
Hamiltonian variation in {lean}`W` for the area measure gives, against Lebesgue measure, the
covector field $`\sqrt{\rho} \eta` annihilating the change of the Floer operator under each smooth
variation {lean}`δK` of compact support in {lean}`W` lying over an open set $`O \subseteq U` on
which {lean}`u` is $`C^2` and $`K_s` is $`C^3` along {lean}`u`. -/
private theorem integral_sqrt_smul_floerOperator_add_sub_eq_zero (hρ : IsWeight U ρ)
    {O : Set (ℝ × ℝ)} (hOU : O ⊆ U) (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z) {W : Set ((ℝ × ℝ) × V)} {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ∀ g ∈ ω.conformalHamiltonianVariationsOn U ρ p u W,
      ∫ z, η z (g z) ∂areaMeasure U ρ = 0)
    {δK : ℝ × ℝ → V → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry δK))
    (h₂ : HasCompactSupport (uncurry δK)) (h₃ : tsupport (uncurry δK) ⊆ W ∩ O ×ˢ univ) :
    ∫ z, (√(ρ z) • η z) (ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt u z -
      ω.floerOperator J Ks Kt u z) = 0 := by
  have hδK1 : ContDiff ℝ 1 (uncurry δK) := h₁.of_le (WithTop.coe_le_coe.2 le_top)
  have hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ :=
    h₃.trans (inter_subset_right.trans (prod_mono hOU subset_rfl))
  have hX := ω.memLp_inv_sqrt_smul_hamiltonianVectorField_comp hρ hδK1 h₂ hδKU
    (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt) p
  -- The change of the Floer operator is `-X_{δK}(u)`, which vanishes outside `U`.
  have hF := ω.floerOperator_add_sub_floerOperator_of_tsupport_subset J Ks Kt u
    (fun z hz ↦ ((hKs z (hOU hz)).differentiableAt (by norm_num)).comp (u z)
      ((differentiableAt_const z).prodMk differentiableAt_id)) hδK1
    (h₃.trans inter_subset_right)
  simp_rw [hF]
  rw [integral_sqrt_smul_apply_eq_integral_areaMeasure hρ η fun z hz ↦ by
      rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz (hδKU h).1,
        neg_zero],
    ← hη _ (toLp_mem_conformalHamiltonianVariationsOn h₁ h₂ (h₃.trans inter_subset_left) hX)]
  exact integral_congr_ae (hX.coeFn_toLp.mono fun z hz ↦ by simp only [hz, smul_neg])

/-- *The universal linearized Floer operator on $`W^{1,p}` is onto.* Let {lean}`V` be a
finite-dimensional uniformly convex real normed space, such as an inner product space, with a
symplectic form {lean}`ω`, let {lean}`U` be a connected open set with a conformal weight {lean}`ρ`,
and let $`1 < p < \infty`. Let {lean}`J` be $`C^2` with $`J(z, u z)^2 = -1` and the Hamiltonians
$`K_s`, $`K_t` be $`C^3` near the graph of a map {lean}`u` which is $`C^2` on {lean}`U`, and let the
coefficient field of the linearized operator on conformal jets be essentially bounded for the area
measure, so that $`D_u : W^{1,p}_0(U, V) \to L^p(U, \rho\, ds\, dt; V)` realizes the linearized
Floer operator in the orthonormal frame. Suppose that the range of $`D_u` is closed and of finite
codimension, as when $`D_u` is Fredholm. Let {lean}`W` be a neighbourhood of the graph of {lean}`u`
over a nonempty open set $`O \subseteq U`. Then every element of $`L^p(U, \rho\, ds\, dt; V)` is
$`D_u \xi` plus a finite linear combination of the Hamiltonian variations
$`-\rho^{-1/2} X_{\delta K}(u)` supported in {lean}`W`
({name}`TauCeti.SymplecticForm.conformalHamiltonianVariationsOn`). -/
theorem range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top
    [UniformConvexSpace V] (hp : 1 < p) (hp_top : p ≠ ∞) (hρ : IsWeight U ρ)
    (hUc : IsPreconnected U) (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDc : IsClosed ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).range :
      Set (Lp V p (areaMeasure U ρ))))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range ⊔
      Submodule.span ℝ (ω.conformalHamiltonianVariationsOn U ρ p u W) = ⊤ := by
  -- The range of `D_u` is closed of finite codimension, so it suffices that every covector field
  -- `η` in `L^{p'}` of the area measure annihilating the range and the variations vanishes.
  refine Lp.sup_span_eq_top_of_forall_ae_eq_zero hp hp_top hDc hDf fun η hηD hηT ↦ ?_
  -- Against Lebesgue measure the pairing is integration against `√ρ η`, locally `L^{p'}` on `U`.
  have hη : MemLpLoc p.conjExponent U fun z ↦ √(ρ z) • η z :=
    (memLpLoc_of_memLp_areaMeasure hρ (Lp.memLp η)).continuousOn_smul
      (Real.continuous_sqrt.comp_continuousOn hρ.continuousOn)
  have h0 := ae_eq_zero_of_integral_floerLinearization_of_integral_floerOperator_add_sub
    hρ.isOpen hUc hJ hJJ hKs hKt hu
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 hp_top.lt_top) hη
    -- `√ρ η` is a weak cokernel element of the universal operator on `U`.
    (fun ξ hξ hξc hξU ↦ integral_sqrt_smul_floerLinearization_eq_zero hρ hM
      (fun x ↦ hηD _ (LinearMap.mem_range.2 ⟨x, rfl⟩)) hξ hξc hξU) hO hOne hOU
    (fun z hz ↦ inter_mem (hW z hz) ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
    fun δK h₁ h₂ h₃ ↦ integral_sqrt_smul_floerOperator_add_sub_eq_zero hρ hOU hKs hu hηT h₁ h₂ h₃
  -- So `√ρ η`, hence `η`, vanishes almost everywhere on `U`, which carries the area measure.
  filter_upwards [areaMeasure_absolutelyContinuous.ae_le h0,
    ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz hzU
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hzU)).ne'
  rwa [Pi.zero_apply, smul_eq_zero_iff_right hs] at hz

/-- *Finitely many Hamiltonian variations make the linearized operator on $`W^{1,p}` onto.* Under
the hypotheses of
{name}`range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top`, in the
namespace {name}`TauCeti.SymplecticForm`, finitely many Hamiltonian variations supported in
{lean}`W` already span $`L^p(U, \rho\, ds\, dt; V)` together with the range of
$`D_u : W^{1,p}_0(U, V) \to L^p(U, \rho\, ds\, dt; V)`, which has finite codimension. -/
theorem
    exists_finset_subset_conformalHamiltonianVariationsOn_range_sup_span_eq_top
    [UniformConvexSpace V] (hp : 1 < p) (hp_top : p ≠ ∞) (hρ : IsWeight U ρ)
    (hUc : IsPreconnected U) (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDc : IsClosed ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).range :
      Set (Lp V p (areaMeasure U ρ))))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ t : Finset (Lp V p (areaMeasure U ρ)),
      (t : Set _) ⊆ ω.conformalHamiltonianVariationsOn U ρ p u W ∧
        (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range ⊔ Submodule.span ℝ t = ⊤ :=
  have := hDf
  Submodule.exists_finset_subset_sup_span_eq_top
    (range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top hp hp_top hρ
      hUc hJ hJJ hKs hKt hu hM hDc hDf hO hOne hOU hW)

/-- *Finitely many Hamiltonian variations and their classes make $`D_u` onto.* Under the hypotheses
of {name}`range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top`, in the
namespace {name}`TauCeti.SymplecticForm`, there are finitely many smooth variations
$`\delta K_1, \dots, \delta K_n` of $`K_s`, of compact support in {lean}`W`, whose classes $`d_i` of
$`-\rho^{-1/2} X_{\delta K_i}(u)` in $`L^p(U, \rho\, ds\, dt; V)` span it together with the range of
$`D_u : W^{1,p}_0(U, V) \to L^p(U, \rho\, ds\, dt; V)`. Taking {lean}`u` to be the reference map
$`w`, this is the spanning hypothesis of the local parametric transversality theorems for the
perturbed data $`(J, K_s + \sum c_i \delta K_i, K_t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal")}`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff`,
in the namespace {name}`TauCeti.SymplecticForm`). -/
theorem exists_hamiltonianVariations_range_floerConformalW1pOperator_sup_span_range_eq_top
    [UniformConvexSpace V] (hp : 1 < p) (hp_top : p ≠ ∞) (hρ : IsWeight U ρ)
    (hUc : IsPreconnected U) (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDc : IsClosed ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).range :
      Set (Lp V p (areaMeasure U ρ))))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK i z) (u z))) ∧
      (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range ⊔ Submodule.span ℝ (Set.range d) = ⊤ := by
  have := hDf
  obtain ⟨n, d, hdT, hd⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (range_floerConformalW1pOperator_sup_span_conformalHamiltonianVariationsOn_eq_top hp hp_top hρ
      hUc hJ hJJ hKs hKt hu hM hDc hDf hO hOne hOU hW)
  choose δK hδK using fun i ↦ mem_conformalHamiltonianVariationsOn_iff.1 (hdT i)
  exact ⟨n, δK, d, hδK, hd⟩

end Cokernel

end TauCeti.SymplecticForm
