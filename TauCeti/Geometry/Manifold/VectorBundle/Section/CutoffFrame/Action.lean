/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Indexed
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Moved sections in cut-off frames

Let a group $`G`, carrying a manifold structure, act on a manifold $`M` by diffeomorphisms
$`\rho g`, with $`(g, x) \mapsto (\rho g)^{-1} x` smooth, and let
$`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` and $`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` be fibre
maps of complex vector bundles that are smooth in trivializations jointly in $`g` and the base
point. This file reads sections moved by these maps in cut-off frames
({name}`Bundle.Trivialization.cutoffFrameSection`, {name}`Bundle.Trivialization.cutoffFrameCoeff`).

* {forward}`TauCeti.movedCutoffFrameCoeff`: the cut-off frame coefficient
  $`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) e((\rho g)^{-1} x)))` of a section $`e` moved by $`\Phi_g`.
* {forward}`TauCeti.contMDiff_smul_continuousLinearMapAt_cutoffFrameSection` and
  {forward}`TauCeti.contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection`: the cut-off frame
  coefficients of the images under $`\Phi_g` and $`\Psi_g` of cut-off frame sections are smooth on
  $`G \times M`.
* {forward}`TauCeti.contMDiff_movedCutoffFrameCoeff_cutoffFrame`: the same for the indexed cut-off
  frame sections ({name}`TauCeti.cutoffFrame`), read through
  {forward}`TauCeti.movedCutoffFrameCoeff`.
* {forward}`TauCeti.movedCutoffFrameCoord`: the frame coefficients of the images under $`\Psi_g` of
  the cut-off frame vectors, smooth jointly in $`g` and the base point
  ({forward}`TauCeti.contMDiff_movedCutoffFrameCoord`).
* {forward}`TauCeti.cutoffFrameCoord_eq_compRightComplexAlgEquiv`: the frame coefficients
  ({name}`TauCeti.cutoffFrameCoord`) of a section moved by $`\Psi` are combinations of those of the
  section, with the coefficients {forward}`TauCeti.movedCutoffFrameCoord`.

Averaging an operator $`P : \Gamma(E) \to \Gamma(F)` over $`G` reads the moved operators in cut-off
frames with these coefficients, for the classicality of the average
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical")}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`)
and for its principal symbol, in the namespace TauCeti:
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol")}`TauCeti.integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] {ρ : G →* (M ≃ₘ^∞⟮I, I⟯ M)}

/-! ## The weights -/

variable (Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x) in
/-- The cut-off frame coefficient $`\chi \mathcal{l}(t' \cdot)` at {lean}`x` of the section
{lean}`e` moved by $`\Phi_g`, that is $`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) e((\rho g)^{-1} x)))`.
-/
def movedCutoffFrameCoeff (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮I, M; ℝ⟯) (ℓ : W →L[ℂ] ℂ) (e : Cₛ^∞⟮I; W, F⟯) (g : G) (x : M) : ℂ :=
  χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x (e ((ρ g).symm x))))

omit [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] in
@[simp]
theorem movedCutoffFrameCoeff_def {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (χ : C^∞⟮I, M; ℝ⟯) (ℓ : W →L[ℂ] ℂ)
    (e : Cₛ^∞⟮I; W, F⟯) (g : G) (x : M) : movedCutoffFrameCoeff Φ t' χ ℓ e g x =
      χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x (e ((ρ g).symm x)))) :=
  (rfl)

section Weight

variable [TopologicalSpace G] [ChartedSpace HG G]

/-- A function smooth where {lean}`x` lies in an open set {lean}`U` and $`(\rho g)^{-1} x` in an
open set {lean}`U'`, multiplied by the cutoffs $`\chi x` and $`\chi' ((\rho g)^{-1} x)` supported in
{lean}`U` and {lean}`U'`, is smooth on all of $`G \times M`. -/
theorem contMDiff_mul_smul_of_contMDiffOn
    (hρ : ContMDiff (IG.prod I) I ∞ fun p : G × M ↦ (ρ p.1).symm p.2)
    {U U' : Set M} (hU : IsOpen U) (hU' : IsOpen U') {f : G × M → ℂ}
    (hf : ContMDiffOn (IG.prod I) 𝓘(ℝ, ℂ) ∞ f {p | p.2 ∈ U ∧ (ρ p.1).symm p.2 ∈ U'})
    {χ χ' : C^∞⟮I, M; ℝ⟯} (hχ : tsupport χ ⊆ U) (hχ' : tsupport χ' ⊆ U') :
    ContMDiff (IG.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ (χ p.2 * χ' ((ρ p.1).symm p.2)) • f p := by
  have hc : ContMDiff (IG.prod I) 𝓘(ℝ) ∞ fun p : G × M ↦ χ p.2 * χ' ((ρ p.1).symm p.2) :=
    (χ.contMDiff.comp contMDiff_snd).mul (χ'.contMDiff.comp hρ)
  refine hf.contMDiff_smul_of_tsupport_subset
    ((hU.preimage continuous_snd).inter (hU'.preimage hρ.continuous)) hc.contMDiffOn ?_
  -- The product vanishes unless both cutoffs are nonzero, a closed condition inside the set.
  have hcl : IsClosed {p : G × M | p.2 ∈ tsupport χ ∧ (ρ p.1).symm p.2 ∈ tsupport χ'} :=
    ((isClosed_tsupport _).preimage continuous_snd).inter
      ((isClosed_tsupport _).preimage hρ.continuous)
  refine (closure_minimal (fun p hp ↦ ?_) hcl).trans fun p hp ↦ ⟨hχ hp.1, hχ' hp.2⟩
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hp
  exact ⟨subset_tsupport _ h₁, subset_tsupport _ h₂⟩

/-- *The output weights are smooth.* If the fibre maps $`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x`
are smooth in trivializations jointly in $`g` and {lean}`x`, then the coefficient
$`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) e((\rho g)^{-1} x)))` of the moved cut-off frame section
$`e = \chi' t^{-1} w` is smooth on $`G \times M`. -/
theorem contMDiff_smul_continuousLinearMapAt_cutoffFrameSection [ContMDiffVectorBundle ∞ W F I]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (hρ : ContMDiff (IG.prod I) I ∞ fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod I) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮I, M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    {χ' : C^∞⟮I, M; ℝ⟯} (hχ' : tsupport χ' ⊆ t.baseSet) (w : W) :
    ContMDiff (IG.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ p.2 • ℓ (t'.continuousLinearMapAt ℂ p.2
        (Φ p.1 p.2 (t.cutoffFrameSection χ' hχ' w ((ρ p.1).symm p.2)))) := by
  refine (contMDiff_mul_smul_of_contMDiffOn hρ t'.open_baseSet t.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΦ t t' w)) hχ hχ').congr fun p ↦ ?_
  have h := t.apply_cutoffFrameSection χ' hχ' w
    ((ℓ.comp (t'.continuousLinearMapAt ℂ p.2)).comp (Φ p.1 p.2))
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [h, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.real_smul,
    Complex.ofReal_mul]
  ring

/-- *The output weights of indexed cut-off frames are smooth.* If the fibre maps
$`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` are smooth in trivializations jointly in $`g` and
{lean}`x`, then the coefficient $`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) e_q((\rho g)^{-1} x)))` of the
moved cut-off frame section $`e_q` of index {lean}`q` is smooth on $`G \times M`. -/
theorem contMDiff_movedCutoffFrameCoeff_cutoffFrame [ContMDiffVectorBundle ∞ W F I]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (hρ : ContMDiff (IG.prod I) I ∞ fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod I) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮I, M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) {ι κ : Type*}
    (t : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    {χ' : ι → C^∞⟮I, M; ℝ⟯} (hχ' : ∀ i, tsupport (χ' i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ W) (q : ι × κ) :
    ContMDiff (IG.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      movedCutoffFrameCoeff Φ t' χ ℓ (cutoffFrame t hχ' b q) p.1 p.2 :=
  (contMDiff_smul_continuousLinearMapAt_cutoffFrameSection hρ hΦ t' hχ ℓ (t q.1) (hχ' q.1)
    (b q.2)).congr fun _ ↦ by simp only [movedCutoffFrameCoeff_def, cutoffFrame_apply]

/-- *The input weights are smooth.* If the fibre maps $`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` are
smooth in trivializations jointly in $`g` and $`y`, then the coefficient
$`\chi((\rho g)^{-1} y) \mathcal{l}(t'_{(\rho g)^{-1} y} (\Psi_g(y) e(y)))` of the image of the
cut-off frame section $`e = \chi' t^{-1} v` is smooth on $`G \times M`. -/
theorem contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection
    [ContMDiffVectorBundle ∞ V E I] {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hρ : ContMDiff (IG.prod I) I ∞ fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod I) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    {χ : C^∞⟮I, M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {χ' : C^∞⟮I, M; ℝ⟯} (hχ' : tsupport χ' ⊆ t.baseSet) (v : V) :
    ContMDiff (IG.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ ((ρ p.1).symm p.2) • ℓ (t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
        (Ψ p.1 p.2 (t.cutoffFrameSection χ' hχ' v p.2))) := by
  refine (contMDiff_mul_smul_of_contMDiffOn hρ t.open_baseSet t'.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΨ t t' v)) hχ' hχ).congr fun p ↦ ?_
  have h := t.apply_cutoffFrameSection χ' hχ' v
    ((ℓ.comp (t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2))).comp (Ψ p.1 p.2))
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [h, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.real_smul,
    Complex.ofReal_mul]
  ring

end Weight

/-! ### Moved sections in cut-off frames -/

section Moved

variable [TopologicalSpace G] [ChartedSpace HG G] [ContMDiffVectorBundle ∞ V E I]
  [FiniteDimensional ℂ V] {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  (hρ : ContMDiff (IG.prod I) I ∞ fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod I) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
  {ι κ : Type*} (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  {χ : ι → C^∞⟮I, M; ℝ⟯} (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ V)

/-- The input weight $`y \mapsto \chi_i((\rho g)^{-1} y)\, b_j^*(t_i(\Psi_g(y)\, e_{q_3}(y)))`: the
frame coefficient of index $`q = (i, j)`, read at $`(\rho g)^{-1} y`, of the image under $`\Psi_g`
of the cut-off frame vector $`e_{q_3}`, as a smooth function on {lean}`M`. -/
def movedCutoffFrameCoord (q q₃ : ι × κ) (g : G) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨_, (contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection hρ hΨ (t q.1) (hχ q.1)
    (b.coord q.2).toContinuousLinearMap (t q₃.1) (hχ q₃.1) (b q₃.2)).comp
      ((contMDiff_const (c := g)).prodMk contMDiff_id)⟩

/-- The value at {lean}`y` of the input weight {name}`TauCeti.movedCutoffFrameCoord`. -/
@[simp]
theorem movedCutoffFrameCoord_apply (q q₃ : ι × κ) (g : G) (y : M) :
    movedCutoffFrameCoord hρ hΨ t hχ b q q₃ g y =
      χ q.1 ((ρ g).symm y) • (b.coord q.2).toContinuousLinearMap
        ((t q.1).continuousLinearMapAt ℂ ((ρ g).symm y) (Ψ g y (cutoffFrame t hχ b q₃ y))) := by
  simp only [movedCutoffFrameCoord, ContMDiffMap.coeFn_mk, Function.comp_apply, id,
    cutoffFrame_apply]

/-- The input weights are smooth jointly in $`g` and the base point. -/
theorem contMDiff_movedCutoffFrameCoord (q q₃ : ι × κ) :
    ContMDiff (IG.prod I) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ movedCutoffFrameCoord hρ hΨ t hχ b q q₃ p.1 p.2 :=
  (contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection hρ hΨ (t q.1) (hχ q.1)
    (b.coord q.2).toContinuousLinearMap (t q₃.1) (hχ q₃.1) (b q₃.2)).congr fun _ ↦ by
      simp only [movedCutoffFrameCoord_apply, cutoffFrame_apply]

/-- The frame coefficients of a moved section $`\sigma_g s`, with
$`(\sigma_g s) ((\rho g)^{-1} y) = \Psi_g(y) (s y)`, are, read at $`(\rho g)^{-1} y`, combinations
of those of {lean}`s` at $`y` whose coefficients are the input weights
({name}`TauCeti.movedCutoffFrameCoord`). -/
theorem cutoffFrameCoord_eq_compRightComplexAlgEquiv [Fintype ι] [Fintype κ]
    (hχ1 : ∀ x, ∑ i, χ i x ^ 2 = 1) {σ : G → Cₛ^∞⟮I; V, E⟯ → Cₛ^∞⟮I; V, E⟯}
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (q : ι × κ) (g : G) (s : Cₛ^∞⟮I; V, E⟯) :
    cutoffFrameCoord t hχ b q (σ g s) = (ρ g).compRightComplexAlgEquiv
      (∑ q₃, movedCutoffFrameCoord hρ hΨ t hχ b q q₃ g * cutoffFrameCoord t hχ b q₃ s) := by
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, (ρ g).symm z = y := ⟨ρ g y, (ρ g).symm_apply_apply y⟩
  rw [Diffeomorph.compRightComplexAlgEquiv_apply, (ρ g).apply_symm_apply]
  simp only [cutoffFrameCoord_apply, Bundle.Trivialization.cutoffFrameCoeff_apply, hσ]
  rw [apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame hχ hχ1 b s z]
  simp only [map_sum, map_smul, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, movedCutoffFrameCoord_apply, cutoffFrameCoord_apply,
    Bundle.Trivialization.cutoffFrameCoeff_apply, Finset.smul_sum, smul_eq_mul, Complex.real_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Moved

end TauCeti
