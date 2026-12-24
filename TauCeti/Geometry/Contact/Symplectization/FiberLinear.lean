/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Annihilator
public import TauCeti.Geometry.Contact.Symplectization.Hamiltonian
public import TauCeti.Geometry.Contact.VectorField.ContactLine
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre-linear functions on the symplectization

Let $`\xi` be a contact structure on a finite-dimensional manifold $`M`, with contact line
$`L = TM / \xi`, and let $`\xi^0 \subset T\cdot M` be its annihilator line, the dual $`L^*` of the
contact line. A vector field $`V` on $`M` represents the section $`[V]` of $`L`, and determines the
function

$`F_V(z) = z(V x)` for a covector $`z \in \xi^0` over $`x`

({name}`TauCeti.CotangentBundle.annihilatorPairing`). It is linear on each fibre of $`\xi^0`
({name}`TauCeti.CotangentBundle.annihilatorPairing_mk_smul`), smooth for smooth $`V`
({name}`TauCeti.CotangentBundle.contMDiff_annihilatorPairing`), and depends exactly on the section
$`[V]` of $`L`: $`F_V = F_W` if and only if $`V - W` is tangent to $`\xi`
({name}`TauCeti.CotangentBundle.annihilatorPairing_eq_annihilatorPairing_iff`). These are the
functions $`\mathcal{l} \mapsto \mathcal{l}(s)` on $`L^* \setminus 0` attached to the sections $`s`
of $`L`, and on a σ-compact manifold they are all the smooth functions on $`\xi^0 \setminus 0` that
are linear on the fibres, $`F(c \mathcal{l}) = c F(\mathcal{l})` for real $`c \ne 0`
({forward}`TauCeti.IsContactDistribution.exists_contMDiff_annihilatorPairing_eq_iff`): near each
point, with a local contact form $`\alpha`, the vector field $`F(\alpha) R_{\alpha}` has function
$`F`, and a partition of unity glues these local solutions.

The symplectization $`\xi^0 \setminus 0` carries the symplectic form $`d\theta` of the tautological
one-form $`\theta` ({name}`TauCeti.IsContactDistribution.annihilatorLiouvilleForm`). With the
conventions $`\iota_{X_F} d\theta = dF` and $`\{F, G\} = d\theta(X_F, X_G)`, the Poisson bracket of
two fibre-linear functions is again fibre-linear, and is the function of the bracket of sections of
the contact line:

$`\{F_V, F_W\} = F_{[X_V, X_W]}`

({forward}`TauCeti.IsContactDistribution.poissonBracket_annihilatorPairing`), where $`X_V` is the
contact vector field in the class of $`V` ({name}`TauCeti.contactVectorField`). The left side is
defined by the symplectic form of $`\xi^0 \setminus 0` alone, so this identifies the bracket of
sections of $`L` of {module}`TauCeti.Geometry.Contact.VectorField.ContactLine` with the Poisson
bracket of the symplectization, without choosing a contact form or a coorientation.

The bracket identity is local. At a nonzero covector $`z` over $`x`, choose a local contact form
$`\beta` of $`\xi` near $`x`, with sign such that $`z = e^t \beta_x`, and a local lift $`\kappa` of
$`(s, y) \mapsto e^s \beta_y` into $`\xi^0`
({name}`TauCeti.IsContactDistribution.exists_lift_symplectizationToCotangent`). The differential of
$`\kappa` at $`(t, x)` carries $`d(e^s \beta)` to $`d\theta` and is bijective, and
$`F_V \circ \kappa` is $`(s, y) \mapsto e^s \beta_y(V y)` near $`(t, x)`. So $`\kappa` identifies
the Hamiltonian vectors and the Poisson bracket at $`z` with those of $`e^s \beta(V)` and
$`e^s \beta(W)` at $`(t, x)`, which is $`e^t \{\beta(V), \beta(W)\}_\beta(x)`
({name}`TauCeti.SmoothForm.poissonBracket_symplectization_exp_mul_of_isContactFormAt`). In the local
contact form $`\beta` the bracket of sections of $`L` is the Jacobi bracket,
$`\beta([X_V, X_W]) = \{\beta(V), \beta(W)\}_\beta` at $`x`
({name}`TauCeti.IsContactDistribution.apply_mlieBracket_contactVectorField`), and
$`e^t \beta_x = z`.

## Main results

* {forward}`TauCeti.IsContactDistribution.exists_contMDiff_annihilatorPairing_eq_iff`: on a
  σ-compact contact manifold, the smooth fibre-linear functions on $`\xi^0 \setminus 0` are exactly
  the functions $`F_V` of smooth vector fields.
* {forward}`TauCeti.IsContactDistribution.poissonBracket_annihilatorPairing`:
  $`\{F_V, F_W\} = F_{[X_V, X_W]}` at every nonzero covector of $`\xi^0`.
* {forward}`TauCeti.IsContactDistribution.poissonBracket_annihilatorPairing_comp_subtypeVal`: the
  same identity for the symplectic form of $`\xi^0 \setminus 0`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Springer, 1989,
  Appendix 4 (contact Hamiltonians as homogeneous functions on the symplectization).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.3 (contact Hamiltonians).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set Topology VectorField
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

section Symplectization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {P : Type*}

/-- *Fibre-linear functions in a trivialization of the symplectization.* If a map
$`\kappa : \mathbb{R} \times M \to D^0`, composed with the inclusion $`D^0 \to T\cdot M`, agrees
near {lean}`p` with $`(s, y) \mapsto e^s \beta_y` for a one-form {lean}`β`, then near {lean}`p` the
function of {lean}`V` reads $`F_V \circ \kappa = (s, y) \mapsto e^s \beta_y(V y)`. -/
theorem annihilatorPairing_comp_eventuallyEq {V : Π x : M, TangentSpace I x}
    {κ : ℝ × M → TotalSpace P fun x ↦ annihilatorSpace I D x} {β : SmoothForm I M ℝ 1}
    {p : ℝ × M} (hev : annihilatorInclusion I D P ∘ κ =ᶠ[𝓝 p] β.symplectizationToCotangent) :
    annihilatorPairing V ∘ κ =ᶠ[𝓝 p] fun q ↦ Real.exp q.1 * β.val q.2 ![V q.2] := by
  filter_upwards [hev] with q hq
  rw [comp_apply, annihilatorPairing_eq_snd_annihilatorInclusion]
  calc _ = (β.symplectizationToCotangent q).snd (V (β.symplectizationToCotangent q).proj) :=
        congrArg (fun w : CotangentBundle I M ↦ w.snd (V w.proj)) hq
    _ = Real.exp q.1 * β.val q.2 ![V (β.symplectizationToCotangent q).proj] :=
        SmoothForm.symplectizationToCotangent_snd_apply β q _
    _ = Real.exp q.1 * β.val q.2 ![V q.2] := by
        rw [SmoothForm.proj_symplectizationToCotangent]

end Symplectization

end CotangentBundle

namespace IsContactDistribution

open CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ξ : Π x : M, Submodule ℝ (TangentSpace I x)}
  {V W : Π x : M, TangentSpace I x}

/-- $`C^{\infty + 1}` charts, needed by the annihilator bundle construction of
{name}`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness $`\infty`. -/
local instance instIsManifoldSymplectizationFiberLinearSource :
    IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

variable [Nonempty M] [T2Space M] (hξ : IsContactDistribution I ∞ ξ)

/-! ### Fibre-linear functions are the sections of the contact line -/

/-- Near every point of a contact manifold, a function {lean}`F` on $`\xi^0` that is smooth at the
nonzero covectors and linear on the fibres is, at the nonzero covectors, the fibre-linear function
of a vector field defined and smooth near that point: with a local contact form $`\alpha`, the field
$`F(\alpha) R_{\alpha}`. -/
private theorem exists_local_annihilatorPairing_eq
    {F : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x) → ℝ} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    (∀ z : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x), z.snd ≠ 0 →
        ContMDiffAt (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 𝓘(ℝ) ∞ F z) →
      (∀ (x : M) (c : ℝ) (q : annihilatorSpace I ξ x), c ≠ 0 → q ≠ 0 →
        F (TotalSpace.mk' (Fin 1 → ℝ) x (c • q)) = c * F (TotalSpace.mk' (Fin 1 → ℝ) x q)) →
      ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : Π x : M, TangentSpace I x, CMDiff[U] ∞ (T% s) ∧
        ∀ y ∈ U, ∀ q : annihilatorSpace I ξ y, q ≠ 0 →
          (q : TangentSpace I y →L[ℝ] ℝ) (s y) = F (TotalSpace.mk' (Fin 1 → ℝ) y q) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  fun hF hhom x₀ ↦ by
  classical
  obtain ⟨W, hW, hx₀, α, hα⟩ := hξ.exists_smoothForm_ker_eq_isContactFormAt x₀
  have hker (y : M) (hy : y ∈ W) :
      LinearMap.ker (SmoothForm.degreeOneEquiv α y).toLinearMap = ξ y := by
    rw [← (hα y hy).1]
    ext v
    simp [RoughForm.mem_ker, SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hmem (y : M) (hy : y ∈ W) : SmoothForm.degreeOneEquiv α y ∈ annihilatorSpace I ξ y := by
    rw [annihilatorSpace_eq_span_singleton (hker y hy)]
    exact Submodule.mem_span_singleton_self _
  -- The section `y ↦ α_y` of `ξ⁰` over `W`, extended by zero.
  let ℓ : M → TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x) := fun y ↦
    if hy : y ∈ W then TotalSpace.mk' (Fin 1 → ℝ) y ⟨_, hmem y hy⟩
    else zeroSection (Fin 1 → ℝ) _ y
  have hℓ (y : M) (hy : y ∈ W) : ℓ y = TotalSpace.mk' (Fin 1 → ℝ) y ⟨_, hmem y hy⟩ := by
    simp [ℓ, hy]
  have hℓne (y : M) (hy : y ∈ W) : (ℓ y).snd ≠ 0 := by
    rw [hℓ y hy]
    exact fun h ↦ SmoothForm.degreeOneEquiv_ne_zero (hα y hy).2.ne_zero (congrArg Subtype.val h)
  have hℓs (y : M) (hy : y ∈ W) : ContMDiffAt I (I.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ ℓ y := by
    rw [(hξ.isContMDiffDistribution.isSmoothEmbedding_annihilatorInclusion (n := ∞)
      hξ.finrank_sub_one_add_one).contMDiffAt_iff_comp]
    refine ((SmoothForm.degreeOneEquiv α).contMDiff y).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy] with y' hy'
    rw [comp_apply, hℓ y' hy', annihilatorInclusion_mk']
  have hRW : ∀ y ∈ W, ∀ᶠ y' in 𝓝 y, IsContactFormAt α.val y' := fun y hy ↦
    Filter.eventually_of_mem (hW.mem_nhds hy) fun y' hy' ↦ (hα y' hy').2
  refine ⟨W, hW.mem_nhds hx₀, fun y ↦ F (ℓ y) • α.reebVectorField y,
    fun y hy ↦ (((hF _ (hℓne y hy)).comp y (hℓs y hy)).smul_section
      (SmoothForm.contMDiffAt_reebVectorField (hRW y hy))).contMDiffWithinAt, fun y hy q hq ↦ ?_⟩
  -- A nonzero `q ∈ ξ⁰_y` is `c α_y` with `c ≠ 0`, and `α_y(R_α) = 1`.
  have hqα : (q : TangentSpace I y →L[ℝ] ℝ) ∈ ℝ ∙ SmoothForm.degreeOneEquiv α y := by
    rw [← annihilatorSpace_eq_span_singleton (hker y hy)]
    exact q.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hqα
  have hq' : q = c • ⟨_, hmem y hy⟩ := Subtype.ext (by rw [Submodule.coe_smul]; exact hc.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hq (by rw [hq', zero_smul])
  rw [hq', hhom y c _ hc0 (fun h ↦ hℓne y hy (by rw [hℓ y hy]; exact h)), ← hℓ y hy]
  simp [SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.apply_reebVectorField_of_isContactFormAt (hα y hy).2, mul_comm]

/-- *The smooth fibre-linear functions on the symplectization.* On a σ-compact contact manifold
$`(M, \xi)`, a function {lean}`F` on $`\xi^0` agrees at every nonzero covector with the fibre-linear
function $`F_V(z) = z(V)` of a smooth vector field $`V` if and only if it is smooth at the nonzero
covectors and linear on the fibres, $`F(c q) = c F(q)` for every real $`c \ne 0` and nonzero
$`q \in \xi^0_x`. So the smooth functions on $`\xi^0 \setminus 0` that are linear on the fibres are
exactly the functions $`\mathcal{l} \mapsto \mathcal{l}(s)` of the smooth sections $`s = [V]` of the
contact line, and by {name}`TauCeti.CotangentBundle.annihilatorPairing_eq_annihilatorPairing_iff`
the section is unique. No contact form or coorientation of {lean}`ξ` is used. -/
theorem exists_contMDiff_annihilatorPairing_eq_iff [SigmaCompactSpace M]
    {F : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x) → ℝ} :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    (∃ V : Π x : M, TangentSpace I x, CMDiff ∞ (T% V) ∧
        ∀ z : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x), z.snd ≠ 0 →
          F z = annihilatorPairing V z) ↔
      (∀ z : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I ξ x), z.snd ≠ 0 →
          ContMDiffAt (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 𝓘(ℝ) ∞ F z) ∧
        ∀ (x : M) (c : ℝ) (q : annihilatorSpace I ξ x), c ≠ 0 → q ≠ 0 →
          F (TotalSpace.mk' (Fin 1 → ℝ) x (c • q)) = c * F (TotalSpace.mk' (Fin 1 → ℝ) x q) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  by
  refine ⟨fun ⟨V, hV, hFV⟩ ↦ ⟨fun z hz ↦ ?_, fun x c q hc hq ↦ ?_⟩, fun ⟨hF, hhom⟩ ↦ ?_⟩
  · -- `F` agrees with the smooth function `F_V` on the open set of nonzero covectors.
    refine (contMDiff_annihilatorPairing hξ.isContMDiffDistribution hξ.finrank_sub_one_add_one hV
      z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_zeroSectionCompl (Fin 1 → ℝ) _).mem_nhds
      (mem_zeroSectionCompl.2 hz)] with w hw
    exact hFV w (mem_zeroSectionCompl.1 hw)
  · rw [hFV _ (smul_ne_zero hc hq), hFV _ hq, annihilatorPairing_mk_smul]
  -- The admissible values of `V` at `x`: vectors on which every nonzero `q ∈ ξ⁰_x` takes the
  -- value `F(q)`. They form an affine subspace, hence a convex set.
  set t : ∀ x : M, Set (TangentSpace I x) := fun x ↦
    {v | ∀ q : annihilatorSpace I ξ x, q ≠ 0 →
      (q : TangentSpace I x →L[ℝ] ℝ) v = F (TotalSpace.mk' (Fin 1 → ℝ) x q)}
  have ht (x : M) : Convex ℝ (t x) := fun u hu v hv a b _ _ hab q hq ↦ by
    rw [map_add, map_smul, map_smul, hu q hq, hv q hq, smul_eq_mul, smul_eq_mul, ← add_mul, hab,
      one_mul]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I) t ht
    (exists_local_annihilatorPairing_eq hξ hF hhom)
  exact ⟨s, s.contMDiff, fun z hz ↦
    (hs z.proj z.snd hz).symm.trans (annihilatorPairing_apply _ _).symm⟩

/-! ### The Poisson bracket of fibre-linear functions -/

/-- In a local trivialization {lean}`κ` of the symplectization through a nonzero covector
$`z = \kappa(t, x)`, built from a one-form {lean}`β` that is a contact form at $`x`, the
differential of {lean}`κ` carries the Hamiltonian vector of $`(s, y) \mapsto e^s \beta_y(U y)` for
$`d(e^s \beta)` at $`(t, x)` to the Hamiltonian vector of the fibre-linear function $`F_U` for
$`d\theta` at {lean}`z`. -/
private theorem hamiltonianVectorField_annihilatorPairing_of_lift
    {U : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U))
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} (hz : z.snd ≠ 0)
    {β : SmoothForm I M ℝ 1} (hβ : IsContactFormAt β.val z.proj) {t : ℝ}
    {κ : ℝ × M → TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x}
    (hκp : κ (t, z.proj) = z)
    (hev : annihilatorInclusion I ξ (Fin 1 → ℝ) ∘ κ =ᶠ[𝓝 (t, z.proj)]
      β.symplectizationToCotangent) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ κ (t, z.proj) →
      SmoothTwoForm.hamiltonianVectorField
          (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm)
          (annihilatorPairing U) (κ (t, z.proj)) =
        mfderiv (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Fin 1 → ℝ)) κ (t, z.proj)
          (SmoothTwoForm.hamiltonianVectorField (mextDerivₗ (𝓘(ℝ).prod I) 1 β.symplectization)
            (fun q ↦ Real.exp q.1 * β.val q.2 ![U q.2]) (t, z.proj)) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  fun hκ ↦ by
  have hκd := hκ.mdifferentiableAt (n := ∞) (by simp)
  have hσinv : (SmoothTwoForm.flat (mextDerivₗ (𝓘(ℝ).prod I) 1 β.symplectization)
      (t, z.proj)).IsInvertible := SmoothTwoForm.isInvertible_flat_iff.2
    ((SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_symplectization_iff β (t, z.proj)).2 hβ)
  have hωinv : (SmoothTwoForm.flat (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      hξ.annihilatorLiouvilleForm) (κ (t, z.proj))).IsInvertible := by
    rw [SmoothTwoForm.isInvertible_flat_iff, hκp]
    exact hξ.nondegenerate_bilinFormAt_mextDerivₗ_annihilatorLiouvilleForm hz
  have hF : MDifferentiableAt (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 𝓘(ℝ) (annihilatorPairing U)
      (κ (t, z.proj)) :=
    (contMDiff_annihilatorPairing hξ.isContMDiffDistribution hξ.finrank_sub_one_add_one hU
      _).mdifferentiableAt (by simp)
  -- `dκ` is bijective, carries `d(eˢ β)` to `dθ`, and `F_U ∘ κ = eˢ β(U)` near `(t, x)`.
  exact (SmoothTwoForm.map_hamiltonianVectorField_of_eval₂_of_isInvertible hσinv hωinv
    ((hξ.bijective_mfderiv_of_eventuallyEq hev hβ hκd).2 _)
    (hξ.eval₂_mextDerivₗ_annihilatorLiouvilleForm_mfderiv hev hκd) fun u ↦ by
      rw [← (annihilatorPairing_comp_eventuallyEq hev).mvfderiv_eq,
        mvfderiv_comp_apply _ hF hκd]).symm

/-- *The Poisson bracket of fibre-linear functions on the symplectization.* For smooth vector fields
{lean}`V` and {lean}`W` on a contact manifold $`(M, \xi)`, the Poisson bracket for $`d\theta` of the
fibre-linear functions $`F_V(z) = z(V)` and $`F_W(z) = z(W)` at a nonzero covector {lean}`z` of
$`\xi^0` is $`F_{[X_V, X_W]}(z)`, where $`X_V` and $`X_W` are the contact vector fields in the
classes of {lean}`V` and {lean}`W` modulo {lean}`ξ`: $`\{F_V, F_W\} = F_{[X_V, X_W]}`. No contact
form or coorientation of {lean}`ξ` is used. -/
theorem poissonBracket_annihilatorPairing (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    {z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x} (hz : z.snd ≠ 0) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    SmoothTwoForm.poissonBracket
        (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm)
        (annihilatorPairing V) (annihilatorPairing W) z =
      annihilatorPairing (mlieBracket I (contactVectorField I ξ V) (contactVectorField I ξ W)) z :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  by
  -- A local contact form `β` with `z = eᵗ β_x`, and a local lift `κ` of `(s, y) ↦ eˢ β_y`.
  obtain ⟨β, t, κ, hβξ, hβ, hκp, hev, hκ⟩ := hξ.exists_lift_symplectizationToCotangent hz
  have hf (U : Π x : M, TangentSpace I x) (hU : CMDiff ∞ (T% U)) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ β.val y ![U y]) (t, z.proj).2 :=
    (β.contMDiff_apply_vectorField hU _).mdifferentiableAt (by simp)
  -- The value of `F_([X_V, X_W])` at `z = κ (t, x)` is `eᵗ β_x([X_V, X_W])`.
  have hR := (annihilatorPairing_comp_eventuallyEq
    (V := mlieBracket I (contactVectorField I ξ V) (contactVectorField I ξ W)) hev).self_of_nhds
  rw [comp_apply] at hR
  -- Through `dκ`, the bracket at `z` is `{eˢ β(V), eˢ β(W)} = eᵗ {β(V), β(W)}_β` at `(t, x)`.
  rw [← hκp, SmoothTwoForm.poissonBracket_def,
    hamiltonianVectorField_annihilatorPairing_of_lift hξ hV hz hβ hκp hev hκ,
    hamiltonianVectorField_annihilatorPairing_of_lift hξ hW hz hβ hκp hev hκ,
    hξ.eval₂_mextDerivₗ_annihilatorLiouvilleForm_mfderiv hev (hκ.mdifferentiableAt (by simp)),
    ← SmoothTwoForm.poissonBracket_def,
    SmoothForm.poissonBracket_symplectization_exp_mul_of_isContactFormAt hβ (hf V hV) (hf W hW),
    hR]
  dsimp only
  rw [hξ.apply_mlieBracket_contactVectorField hV hW hβξ, SmoothForm.jacobiBracket_def]

/-- *The Poisson bracket of fibre-linear functions on $`\xi^0 \setminus 0`.* For the symplectic form
$`d\theta` of the symplectization $`\xi^0 \setminus 0`, the Poisson bracket of the restrictions of
the fibre-linear functions $`F_V` and $`F_W` is the restriction of $`F_{[X_V, X_W]}`. -/
theorem poissonBracket_annihilatorPairing_comp_subtypeVal (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) :
    letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
    haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle
      hξ.finrank_sub_one_add_one
    ∀ z : hξ.annihilatorPunctured,
      SmoothTwoForm.poissonBracket
          (SmoothForm.mpullback (Subtype.val : hξ.annihilatorPunctured → _) contMDiff_subtypeVal
            (mextDerivₗ (I.prod 𝓘(ℝ, Fin 1 → ℝ)) 1 hξ.annihilatorLiouvilleForm))
          (annihilatorPairing V ∘ Subtype.val) (annihilatorPairing W ∘ Subtype.val) z =
        annihilatorPairing (mlieBracket I (contactVectorField I ξ V) (contactVectorField I ξ W))
          (z : TotalSpace (Fin 1 → ℝ) fun x ↦ annihilatorSpace I ξ x) :=
  letI := hξ.isContMDiffDistribution.annihilatorFiberBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorVectorBundle hξ.finrank_sub_one_add_one
  haveI := hξ.isContMDiffDistribution.annihilatorContMDiffVectorBundle hξ.finrank_sub_one_add_one
  fun z ↦ by
  rw [SmoothTwoForm.poissonBracket_comp_subtype_val]
  exact hξ.poissonBracket_annihilatorPairing hV hW (hξ.mem_annihilatorPunctured.1 z.property)

end IsContactDistribution

end TauCeti
