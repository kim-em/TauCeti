/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.CompletionRepresentation
public import TauCeti.Analysis.HeisenbergModel.VacuumVector
import TauCeti.Analysis.HeisenbergModel.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Stone–von Neumann uniqueness for representations with a vacuum vector

Let $`e` be a vacuum for a Heisenberg datum $`\beta` and a measure $`\mu` on $`W`, $`\mathcal{H}`
the Hilbert space completion of the reproducing model $`M(\beta, e)`
({name}`TauCeti.ReproducingModel.HilbertCompletion`), with the embedding
$`j : M(\beta, e) \to \mathcal{H}`, and $`\varrho` a representation of $`\beta` on a complex Hilbert
space $`H` with a _vacuum vector_ $`\xi`: $`\langle \xi, \varrho(y) \xi \rangle = e(y)` for every
$`y`.

The map $`v \mapsto \int v(y) \cdot \varrho(y) \xi \, d\mu(y)` turns the inner product
$`\langle \cdot, \cdot \rangle` of the model into that of $`H`
({name}`TauCeti.HeisenbergDatum.Representation.inner_integrated_eq_innerSL`), so it extends to a
linear isometry $`V : \mathcal{H} \to H` with $`V(j(e)) = \xi`. For translation invariant $`\mu`,
$`V` intertwines the Heisenberg representation $`\varrho_{\mathcal{H}}` of $`\mathcal{H}`
({name}`TauCeti.ReproducingModel.hilbertHeisenbergRep`) with $`\varrho`, and it is the only bounded
operator $`T : \mathcal{H} \to H` with $`T \varrho_{\mathcal{H}}(y) = \varrho(y) T` and
$`T(j(e)) = \xi`.

Suppose moreover that every bounded operator of $`H` commuting with all $`\varrho y` is a scalar.
Then:
* every bounded operator $`T : \mathcal{H} \to H` with $`T \varrho_{\mathcal{H}}(y) = \varrho(y) T`
  is the multiple $`\langle \xi, T(j(e)) \rangle \cdot V`;
* $`V` is onto: it is a unitary isomorphism $`\mathcal{H} \simeq H` carrying
  $`\varrho_{\mathcal{H}}` to $`\varrho`. This is the uniqueness theorem of Stone and von Neumann
  for an irreducible representation with a vacuum vector, with irreducibility in the form that the
  commutant consists of scalars;
* for a multiplier $`\Delta` whose cocycle is $`1`, a bounded operator $`A` of $`H` satisfies
  $`A \varrho(y) = \varrho(g \cdot y) A` for every $`y` and
  $`\langle \xi, A \xi \rangle = (\operatorname{conj}(\Delta(g)))^{-1}` exactly when it is the
  transport $`V \omega_{\mathcal{H}}(g) V^{-1}` of the Weil operator $`\omega_{\mathcal{H}}(g)` of
  $`\mathcal{H}` ({name}`TauCeti.ReproducingModel.hilbertWeilRep`).

The finite and the smooth forms of the Stone–von Neumann theorem, for Heisenberg groups of finite
and of locally constant data, are in
{module -checked}`TauCeti.RepresentationTheory.Heisenberg.StoneVonNeumann` and
{module -checked}`TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Uniqueness.Basic`.

## Main definitions

* {forward}`TauCeti.HeisenbergDatum.Representation.vacuumIsometry`: the linear isometry
  $`V : \mathcal{H} \to H`.
* {forward}`TauCeti.HeisenbergDatum.Representation.vacuumEquiv`: when the commutant of $`\varrho`
  consists of scalars, $`V` as a linear isometry equivalence $`\mathcal{H} \simeq H`.

## Main results

* {forward}`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_toHilbertCompletion`,
  {forward}`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_vacuum`:
  $`V(j(v)) = \int v(y) \cdot \varrho(y) \xi \, d\mu(y)` and $`V(j(e)) = \xi`.
* {forward}`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_hilbertHeisenbergRep`: for
  translation invariant $`\mu`, $`V \varrho_{\mathcal{H}}(y) = \varrho(y) V`.
* {forward}`TauCeti.HeisenbergDatum.Representation.eq_vacuumIsometry_of_intertwines`: for
  translation invariant $`\mu`, a bounded operator $`T` with
  $`T \varrho_{\mathcal{H}}(y) = \varrho(y) T` and $`T(j(e)) = \xi` is $`V`.
* {forward}`TauCeti.HeisenbergDatum.Representation.eq_smul_vacuumIsometry_of_intertwines`: for
  translation invariant $`\mu` and scalar commutant, such a $`T` is
  $`\langle \xi, T(j(e)) \rangle \cdot V`.
* {forward}`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_surjective`: for translation
  invariant $`\mu` and scalar commutant, $`V` is onto.
* {forward}`TauCeti.HeisenbergDatum.Representation.eq_conjStarAlgEquiv_hilbertWeilRep_iff`: for
  translation invariant $`\mu` and scalar commutant, $`V \omega_{\mathcal{H}}(g) V^{-1}` is the only
  bounded operator $`A` of $`H` with $`A \varrho(y) = \varrho(g \cdot y) A` and
  $`\langle \xi, A \xi \rangle = (\operatorname{conj}(\Delta(g)))^{-1}`, and it has these two
  properties.

## References

* The vacuum vectors and the integrated action are those of
  {module}`TauCeti.Analysis.HeisenbergModel.VacuumVector`; the completion $`\mathcal{H}`, its
  Heisenberg and Weil representations and Schur's lemma on $`\mathcal{H}` are those of
  {module}`TauCeti.Analysis.HeisenbergModel.CompletionRepresentation`.
-/

public noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [β.IsVacuum μ e]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H) {ξ : H} (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y)

/-! ### The vacuum isometry -/

variable (μ) in
/-- The _vacuum isometry_ of a vacuum vector {lean}`ξ`
($`\langle \xi, \varrho(y) \xi \rangle = e(y)` for every $`y`): the linear isometry $`V` of the
Hilbert space completion $`\mathcal{H}` of the model into {lean}`H` with
$`V(j(v)) = \int v(y) \cdot \varrho(y) \xi \, d\mu(y)`
({forward}`vacuumIsometry_toHilbertCompletion`). -/
def vacuumIsometry : HilbertCompletion β μ e →ₗᵢ[ℂ] H :=
  extendIsometry ((ϱ.integrated μ e).flip ξ : ReproducingModel β μ e →ₗ[ℂ] H) fun v w ↦ by
    simpa using ϱ.inner_integrated_eq_innerSL hξ v w

/-- The vacuum isometry sends $`j(v)` to $`\int v(y) \cdot \varrho(y) \xi \, d\mu(y)`. -/
@[simp]
theorem vacuumIsometry_toHilbertCompletion (v : ReproducingModel β μ e) :
    ϱ.vacuumIsometry μ hξ (toHilbertCompletion v) = ϱ.integrated μ e v ξ := by
  simp [vacuumIsometry]

/-- The vacuum isometry sends $`j(e)` to the vacuum vector {lean}`ξ`. -/
theorem vacuumIsometry_vacuum :
    ϱ.vacuumIsometry μ hξ (toHilbertCompletion (vacuum : ReproducingModel β μ e)) = ξ := by
  rw [vacuumIsometry_toHilbertCompletion, ϱ.integrated_vacuum_apply_of_inner_apply hξ]

/-! ### Intertwining operators -/

section Invariant

variable [μ.IsAddLeftInvariant]

/-- For translation invariant {lean}`μ`, the vacuum isometry intertwines the Heisenberg
representation of the completion with {lean}`ϱ`:
$`V (\varrho_{\mathcal{H}}(y) f) = \varrho(y) (V f)`. -/
@[simp]
theorem vacuumIsometry_hilbertHeisenbergRep (y : W) (f : HilbertCompletion β μ e) :
    ϱ.vacuumIsometry μ hξ (hilbertHeisenbergRep β μ e y f) = ϱ y (ϱ.vacuumIsometry μ hξ f) := by
  refine denseRange_toHilbertCompletion.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp

/-- A bounded operator {lean}`T` from the completion that intertwines its Heisenberg representation
with {lean}`ϱ`, composed with $`j`, is $`v \mapsto \int v(y) \cdot \varrho(y)(T(j(e))) \, d\mu(y)`.
-/
private theorem comp_toHilbertCompletionCLM_of_intertwines
    {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f)) :
    T ∘L toHilbertCompletionCLM β μ e =
      (ϱ.integrated μ e).flip (T (toHilbertCompletion vacuum)) := by
  have h := ϱ.eq_flip_integrated_of_intertwines (T ∘L toHilbertCompletionCLM β μ e)
    fun y v ↦ by
      simp only [ContinuousLinearMap.comp_apply, toHilbertCompletionCLM_apply,
        ← hilbertHeisenbergRep_toHilbertCompletion, hT]
  rwa [ContinuousLinearMap.comp_apply, toHilbertCompletionCLM_apply] at h

/-- For translation invariant {lean}`μ`, a bounded operator {lean}`T` from the completion that
intertwines its Heisenberg representation with {lean}`ϱ`
($`T \varrho_{\mathcal{H}}(y) = \varrho(y) T`) and sends $`j(e)` to the vacuum vector {lean}`ξ` is
the vacuum isometry. -/
theorem eq_vacuumIsometry_of_intertwines {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f))
    (hTξ : T (toHilbertCompletion vacuum) = ξ) :
    T = (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap := by
  refine ext_toHilbertCompletion fun v ↦ ?_
  simpa [hTξ] using congr($(ϱ.comp_toHilbertCompletionCLM_of_intertwines hT) v)

/-! ### Representations with scalar commutant -/

variable (hϱ : ∀ A : H →L[ℂ] H, (∀ y, Commute A (ϱ y)) → ∃ c : ℂ, A = c • 1)
include hϱ

/-- For translation invariant {lean}`μ`, if every bounded operator of {lean}`H` that commutes with
all $`\varrho y` is a scalar, then a bounded operator {lean}`T` from the completion with
$`T \varrho_{\mathcal{H}}(y) = \varrho(y) T` is the multiple $`\langle \xi, T(j(e)) \rangle \cdot V`
of the vacuum isometry $`V`. -/
theorem eq_smul_vacuumIsometry_of_intertwines {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f)) :
    T = ⟪ξ, T (toHilbertCompletion vacuum)⟫_ℂ • (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap := by
  have hTj := ϱ.comp_toHilbertCompletionCLM_of_intertwines hT
  -- `T (j e)` and `ξ` are fixed by the integrated action of the vacuum vector, so `T (j e)` is a
  -- multiple `c • ξ`, and `c = ⟪ξ, T (j e)⟫` as `‖ξ‖ = 1`.
  have hP : ϱ.integrated μ e vacuum (T (toHilbertCompletion vacuum)) =
      T (toHilbertCompletion vacuum) := by
    simpa using congr($hTj vacuum).symm
  have hξ1 := ϱ.norm_eq_one_of_inner_apply μ hξ
  obtain ⟨c, hc⟩ := ϱ.exists_eq_smul_of_integrated_vacuum hϱ hP
    (ϱ.integrated_vacuum_apply_of_inner_apply hξ) (ne_zero_of_norm_ne_zero (by simp [hξ1]))
  refine ext_toHilbertCompletion fun v ↦ ?_
  have hv := congr($hTj v)
  simp only [ContinuousLinearMap.comp_apply, toHilbertCompletionCLM_apply,
    ContinuousLinearMap.flip_apply] at hv
  simp [hv, hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ1]

/-- *Stone–von Neumann uniqueness*: for translation invariant {lean}`μ`, if every bounded operator
of {lean}`H` that commutes with all $`\varrho y` is a scalar, then the vacuum isometry of a vacuum
vector is onto.
-/
theorem vacuumIsometry_surjective : Function.Surjective (ϱ.vacuumIsometry μ hξ) := by
  set V := (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap
  -- The adjoint `V*` also intertwines, so `V V*` commutes with every `ϱ y` and is a scalar `c`.
  have hV (y : W) : V ∘L hilbertHeisenbergRep β μ e y = ϱ y ∘L V :=
    ContinuousLinearMap.ext (ϱ.vacuumIsometry_hilbertHeisenbergRep hξ y)
  have hVadj (y : W) : V.adjoint ∘L ϱ y = hilbertHeisenbergRep β μ e y ∘L V.adjoint := by
    have h := congr(ContinuousLinearMap.adjoint $(hV (-y)))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_apply, neg_neg] at h
    exact h.symm
  have hcomm (y : W) : Commute (V ∘L V.adjoint) (ϱ y) := by
    ext f
    have h1 := congr($(hVadj y) f)
    have h2 := congr($(hV y) (V.adjoint f))
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    simp [ContinuousLinearMap.mul_def, h1, h2]
  obtain ⟨c, hc⟩ := hϱ _ hcomm
  -- `V V*` fixes `ξ = V (j e)` because `V* V = 1`, so the scalar `c` is `1`.
  have hξ0 : ξ ≠ 0 :=
    ne_zero_of_norm_ne_zero (by simp [ϱ.norm_eq_one_of_inner_apply μ hξ])
  have hξc : ξ = c • ξ := by
    have h := congr($hc (V (toHilbertCompletion vacuum)))
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply V.adjoint,
      LinearIsometry.adjoint_comp_self] at h
    simpa [V, ϱ.integrated_vacuum_apply_of_inner_apply hξ] using h
  have hc1 : c = 1 := smul_left_injective ℂ hξ0 (hξc.symm.trans (one_smul ℂ ξ).symm)
  exact fun f ↦ ⟨V.adjoint f, by simpa [hc1, V] using congr($hc f)⟩

variable (μ) in
/-- For translation invariant {lean}`μ` and scalar commutant, the vacuum isometry as a linear
isometry equivalence of the completion onto {lean}`H`. -/
def vacuumEquiv : HilbertCompletion β μ e ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective _ (ϱ.vacuumIsometry_surjective hξ hϱ)

/-- The vacuum equivalence acts as the vacuum isometry. -/
@[simp]
theorem vacuumEquiv_apply (f : HilbertCompletion β μ e) :
    ϱ.vacuumEquiv μ hξ hϱ f = ϱ.vacuumIsometry μ hξ f := by
  rw [vacuumEquiv]
  exact congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) f

/-- The inverse of the vacuum equivalence sends {lean}`ξ` to $`j(e)`. -/
@[simp]
theorem vacuumEquiv_symm_apply_self :
    (ϱ.vacuumEquiv μ hξ hϱ).symm ξ = toHilbertCompletion vacuum := by
  rw [LinearIsometryEquiv.symm_apply_eq, vacuumEquiv_apply, vacuumIsometry_vacuum]

/-- The vacuum isometry undoes the inverse of the vacuum equivalence. -/
@[simp]
theorem vacuumIsometry_vacuumEquiv_symm_apply (f : H) :
    ϱ.vacuumIsometry μ hξ ((ϱ.vacuumEquiv μ hξ hϱ).symm f) = f := by
  rw [← vacuumEquiv_apply ϱ hξ hϱ, LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of the vacuum equivalence undoes the vacuum isometry. -/
@[simp]
theorem vacuumEquiv_symm_vacuumIsometry_apply (f : HilbertCompletion β μ e) :
    (ϱ.vacuumEquiv μ hξ hϱ).symm (ϱ.vacuumIsometry μ hξ f) = f := by
  rw [← vacuumEquiv_apply ϱ hξ hϱ, LinearIsometryEquiv.symm_apply_apply]

/-- The inverse of the vacuum equivalence intertwines {lean}`ϱ` with the Heisenberg representation
of the completion: $`\varrho_{\mathcal{H}}(y) (V^{-1} f) = V^{-1} (\varrho(y) f)`. -/
@[simp]
theorem hilbertHeisenbergRep_vacuumEquiv_symm (y : W) (f : H) :
    hilbertHeisenbergRep β μ e y ((ϱ.vacuumEquiv μ hξ hϱ).symm f) =
      (ϱ.vacuumEquiv μ hξ hϱ).symm (ϱ y f) := by
  rw [eq_comm, LinearIsometryEquiv.symm_apply_eq]
  simp

/-! ### The Weil operators -/

variable {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  (Δ : β.Multiplier μ G) (hc : ∀ g h, Δ.cocycle e g h = 1)

/-- *Uniqueness of the Weil operators on {lean}`H`*: for translation invariant {lean}`μ` and scalar
commutant, a bounded operator {lean}`A` of {lean}`H` satisfies
$`A \varrho(y) = \varrho(g \cdot y) A` for every $`y` and
$`\langle \xi, A \xi \rangle = (\operatorname{conj}(\Delta(g)))^{-1}` exactly when it is the
transport $`V \omega_{\mathcal{H}}(g) V^{-1}` of the Weil operator $`\omega_{\mathcal{H}}(g)` of the
completion by the vacuum equivalence $`V`. -/
theorem eq_conjStarAlgEquiv_hilbertWeilRep_iff {g : G} {A : H →L[ℂ] H} :
    A = (ϱ.vacuumEquiv μ hξ hϱ).conjStarAlgEquiv (hilbertWeilRep Δ hc g) ↔
      (∀ y f, A (ϱ y f) = ϱ (g • y) (A f)) ∧ ⟪ξ, A ξ⟫_ℂ = (conj (Δ g))⁻¹ := by
  refine ⟨?_, fun ⟨hA, hAξ⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨fun y f ↦ ?_, ?_⟩
    · simp [← hilbertHeisenbergRep_vacuumEquiv_symm, hilbertWeilRep_hilbertHeisenbergRep]
    · have h := (ϱ.vacuumEquiv μ hξ hϱ).inner_map_map (toHilbertCompletion vacuum)
        ((hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
          (toHilbertCompletion vacuum))
      rw [inner_vacuum_hilbertWeilRep] at h
      simpa [ϱ.integrated_vacuum_apply_of_inner_apply hξ] using h
  · -- `V⁻¹ A V` has the two properties on the completion, so it is `ω_ℋ(g)`.
    rw [← StarAlgEquiv.symm_apply_eq]
    refine eq_hilbertWeilRep Δ hc (fun y f ↦ ?_) ?_
    · simp [hA]
    · simpa [hAξ, ϱ.integrated_vacuum_apply_of_inner_apply hξ] using
        (ϱ.vacuumEquiv μ hξ hϱ).symm.inner_map_map ξ (A ξ)

end Invariant

end TauCeti.HeisenbergDatum.Representation
