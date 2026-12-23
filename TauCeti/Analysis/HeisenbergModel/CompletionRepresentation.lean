/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.HilbertCompletion
public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Heisenberg and Weil representations on the Hilbert completion of a reproducing model

Let $`M(\beta, e)` be the reproducing model of a vacuum $`e` for a Heisenberg datum $`\beta` and a
translation invariant measure $`\mu` ({name}`TauCeti.ReproducingModel`), and $`\mathcal{H}` its
completion for the inner product $`\langle v, w\rangle = \int \overline{v(x)} \, w(x) \, d\mu(x)`
({name}`TauCeti.ReproducingModel.HilbertCompletion`), with the embedding
$`j : M(\beta, e) \to \mathcal{H}`, bounded for the $`L^1` norm of the model
({name}`TauCeti.ReproducingModel.toHilbertCompletionCLM`). Operators of the model that preserve
$`\langle \cdot, \cdot \rangle` extend to linear isometries of $`\mathcal{H}`
({name}`TauCeti.ReproducingModel.completionIsometry`).

* The Heisenberg operators $`\varrho(y)` extend to a representation $`\varrho_{\mathcal{H}}` of
  $`\beta` on $`\mathcal{H}`: the operators $`\varrho_{\mathcal{H}}(y)` are isometries with
  $`\varrho_{\mathcal{H}}(x) \varrho_{\mathcal{H}}(y) = \beta(x, y) \varrho_{\mathcal{H}}(x + y)`,
  jointly continuous in $`(y, f)`. On the Hilbert space $`\mathcal{H}` they are unitary
  ({name (scope := "TauCeti.Analysis.HeisenbergModel.Unitary")}`TauCeti.HeisenbergDatum.Representation.apply_mem_unitary`).
* For a multiplier $`\Delta` of an action of $`G` whose cocycle is $`1`, the Weil operators
  $`\omega(g)` extend to a homomorphism $`\omega_{\mathcal{H}}` from $`G` to the unitary operators
  of $`\mathcal{H}`, with
  $`\omega_{\mathcal{H}}(g) \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) \omega_{\mathcal{H}}(g)`
  and vacuum coefficient
  $`\langle j(e), \omega_{\mathcal{H}}(g)(j(e))\rangle = (\overline{\Delta(g)})^{-1}`. When $`G` is
  first countable, $`\omega_{\mathcal{H}}` is continuous for the strong operator topology.
* The integrated action of $`w \in M(\beta, e)` on $`\mathcal{H}` is the operator of rank at most
  one $`f \mapsto \langle j e, f\rangle \cdot j w`. Hence _Schur's lemma_ holds on $`\mathcal{H}`: a
  bounded operator $`T` of $`\mathcal{H}` that commutes with every $`\varrho_{\mathcal{H}}(y)` is
  the scalar $`\langle j(e), T(j(e))\rangle`.
* By Schur's lemma, $`\omega_{\mathcal{H}}(g)` is the only bounded operator $`A` of $`\mathcal{H}`
  with $`A \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) A` for every $`y` and
  $`\langle j(e), A(j(e))\rangle = (\overline{\Delta(g)})^{-1}`.

## Main definitions

* {forward}`TauCeti.ReproducingModel.hilbertHeisenbergRep`: the representation
  $`\varrho_{\mathcal{H}}` of $`\beta` on $`\mathcal{H}`.
* {forward}`TauCeti.ReproducingModel.hilbertWeilRep`: the unitary representation
  $`\omega_{\mathcal{H}}` of $`G` on $`\mathcal{H}`.
* {forward}`TauCeti.ReproducingModel.hilbertWeilStrongUnitary`: $`\omega_{\mathcal{H}}` with values
  in $`\operatorname{StrongUnitary}(\mathbb{C}, \mathcal{H})`.

## Main results

* {forward}`TauCeti.ReproducingModel.hilbertHeisenbergRep_toHilbertCompletion`,
  {forward}`TauCeti.ReproducingModel.hilbertWeilRep_toHilbertCompletion`:
  $`\varrho_{\mathcal{H}}(y) (j v) = j (\varrho(y) v)` and
  $`\omega_{\mathcal{H}}(g) (j v) = j (\omega(g) v)`.
* {forward}`TauCeti.ReproducingModel.hilbertWeilRep_hilbertHeisenbergRep`:
  $`\omega_{\mathcal{H}}(g) \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) \omega_{\mathcal{H}}(g)`.
* {forward}`TauCeti.ReproducingModel.inner_vacuum_hilbertWeilRep`:
  $`\langle j(e), \omega_{\mathcal{H}}(g)(j(e))\rangle = (\overline{\Delta(g)})^{-1}`.
* {forward}`TauCeti.ReproducingModel.eq_hilbertWeilRep`: a bounded operator $`A` of $`\mathcal{H}`
  with $`A \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) A` and
  $`\langle j(e), A(j(e))\rangle = (\overline{\Delta(g)})^{-1}` is $`\omega_{\mathcal{H}}(g)`.
* {forward}`TauCeti.ReproducingModel.continuous_hilbertWeilStrongUnitary`: for first countable $`G`,
  $`\omega_{\mathcal{H}}` is strongly continuous.
* {forward}`TauCeti.ReproducingModel.integrated_hilbertHeisenbergRep`:
  $`\int w(y) \cdot \varrho_{\mathcal{H}}(y)(f) \, d\mu(y) = \langle j(e), f\rangle \cdot j(w)`.
* {forward}`TauCeti.ReproducingModel.eq_smul_one_of_commute_hilbertHeisenbergRep`: Schur's lemma on
  $`\mathcal{H}`.

## References

* The completion $`\mathcal{H}` is that of
  {module}`TauCeti.Analysis.HeisenbergModel.HilbertCompletion`; the Heisenberg operators, the
  integrated action and Schur's lemma on the model are those of
  {module}`TauCeti.Analysis.HeisenbergModel.Model`, and the Weil representation is that of
  {module}`TauCeti.Analysis.HeisenbergModel.WeilOperators`.
-/

public noncomputable section

open MeasureTheory UniformSpace
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ} [β.IsVacuum μ e]

namespace ReproducingModel

open HeisenbergDatum.Representation

/-! ### The Heisenberg operators -/

variable [μ.IsAddLeftInvariant]

/-- The extension to the completion of the Heisenberg operator $`\varrho(y)`. -/
private def heisenbergIsometry (y : W) :
    HilbertCompletion β μ e →ₗᵢ[ℂ] HilbertCompletion β μ e :=
  completionIsometry (heisenbergRep y : ReproducingModel β μ e →L[ℂ] ReproducingModel β μ e)
    fun v w ↦ innerSL_heisenbergRep v w y

private theorem heisenbergIsometry_toHilbertCompletion (y : W) (v : ReproducingModel β μ e) :
    heisenbergIsometry y (toHilbertCompletion v) = toHilbertCompletion (heisenbergRep y v) := by
  simp [heisenbergIsometry]

/-- The extended Heisenberg operators are jointly continuous: they are isometries, and continuous
in $`y` on the dense image of the model, where $`y \mapsto j (\varrho(y) v)` is continuous. -/
private theorem continuous_heisenbergIsometry :
    Continuous fun p : W × HilbertCompletion β μ e ↦ heisenbergIsometry p.1 p.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun y ↦ (heisenbergIsometry y).lipschitzWith) fun f ↦ ?_
  refine ContinuousLinearMap.continuous_apply_of_dense (C := 1) denseRange_toHilbertCompletion
    (f := fun y ↦ (heisenbergIsometry (β := β) (μ := μ) (e := e) y).toContinuousLinearMap)
    (fun y ↦ LinearIsometry.norm_toContinuousLinearMap_le _) ?_ f
  rintro _ ⟨v, rfl⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, heisenbergIsometry_toHilbertCompletion]
  exact continuous_toHilbertCompletion.comp
    (heisenbergRep.continuous_apply_apply continuous_id continuous_const)

variable (β μ e) in
/-- The _Heisenberg representation_ $`\varrho_{\mathcal{H}}` of {lean}`β` on the Hilbert space
completion of the model: the representation with
$`\varrho_{\mathcal{H}}(y) (j v) = j (\varrho(y) v)`
({forward}`TauCeti.ReproducingModel.hilbertHeisenbergRep_toHilbertCompletion`). -/
def hilbertHeisenbergRep : β.Representation (HilbertCompletion β μ e) where
  toFun y := (heisenbergIsometry y).toContinuousLinearMap
  apply_apply' x y f := by
    refine denseRange_toHilbertCompletion.induction_on f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
    simp [heisenbergIsometry_toHilbertCompletion, apply_apply]
  norm_apply' y f := (heisenbergIsometry y).norm_map f
  continuous_uncurry' := continuous_heisenbergIsometry

/-- $`\varrho_{\mathcal{H}}(y)` extends the Heisenberg operator $`\varrho(y)` of the model:
$`\varrho_{\mathcal{H}}(y) (j v) = j (\varrho(y) v)`. -/
@[simp]
theorem hilbertHeisenbergRep_toHilbertCompletion (y : W) (v : ReproducingModel β μ e) :
    hilbertHeisenbergRep β μ e y (toHilbertCompletion v) =
      toHilbertCompletion (heisenbergRep y v) :=
  heisenbergIsometry_toHilbertCompletion y v

/-! ### Schur's lemma on the completion -/

/-- The integrated action of the model on its completion has rank at most one:
$`\int w(y) \cdot \varrho_{\mathcal{H}}(y)(f) \, d\mu(y) = \langle j(e), f\rangle \cdot j(w)`. On
the image of the model this is {name}`TauCeti.ReproducingModel.integrated_eq_smul`. -/
theorem integrated_hilbertHeisenbergRep (w : ReproducingModel β μ e) (f : HilbertCompletion β μ e) :
    (hilbertHeisenbergRep β μ e).integrated μ e w f =
      ⟪toHilbertCompletion (vacuum : ReproducingModel β μ e), f⟫_ℂ • toHilbertCompletion w := by
  refine denseRange_toHilbertCompletion.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  have h := map_integrated_of_intertwines heisenbergRep (toHilbertCompletionCLM β μ e) w v
    (ϱ' := hilbertHeisenbergRep β μ e) fun y u ↦ by
      rw [toHilbertCompletionCLM_apply, toHilbertCompletionCLM_apply]
      exact (hilbertHeisenbergRep_toHilbertCompletion y u).symm
  simp only [toHilbertCompletionCLM_apply, integrated_eq_smul, map_smul] at h
  rw [← h, inner_toHilbertCompletion, innerSL_vacuum]

/-- *Schur's lemma on the completion*: a bounded operator {lean}`T` of the Hilbert space completion
that commutes with every Heisenberg operator $`\varrho_{\mathcal{H}}(y)` is the scalar
$`\langle j(e), T(j(e))\rangle`. -/
theorem eq_smul_one_of_commute_hilbertHeisenbergRep
    (T : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
    (hT : ∀ y, Commute T (hilbertHeisenbergRep β μ e y)) :
    T = ⟪toHilbertCompletion (vacuum : ReproducingModel β μ e),
      T (toHilbertCompletion vacuum)⟫_ℂ • 1 := by
  have h_vac : ⟪toHilbertCompletion (vacuum : ReproducingModel β μ e),
      toHilbertCompletion vacuum⟫_ℂ = 1 := by
    rw [inner_toHilbertCompletion, innerSL_vacuum, vacuum_apply_zero]
  refine ext_toHilbertCompletion fun w ↦ ?_
  have h := map_integrated_of_intertwines (hilbertHeisenbergRep β μ e) T w
    (toHilbertCompletion vacuum) (ϱ' := hilbertHeisenbergRep β μ e)
    fun y f ↦ DFunLike.congr_fun (hT y).eq f
  rw [integrated_hilbertHeisenbergRep, integrated_hilbertHeisenbergRep, h_vac, one_smul] at h
  simpa using h

/-! ### The Weil representation -/

section WeilRep

variable {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  (Δ : β.Multiplier μ G) (hc : ∀ g h, Δ.cocycle e g h = 1)

/-- The extensions of the Weil operators, as a homomorphism to the bounded operators of the
completion. -/
private def hilbertWeilRepCLM : G →* HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e where
  toFun g := (completionIsometry (weilRep e Δ hc g :
      ReproducingModel β μ e →L[ℂ] ReproducingModel β μ e)
    fun v w ↦ innerSL_weilRep Δ g v w hc).toContinuousLinearMap
  map_one' := ext_toHilbertCompletion fun v ↦ by simp
  map_mul' g h := ext_toHilbertCompletion fun v ↦ by simp

private theorem hilbertWeilRepCLM_toHilbertCompletion (g : G) (v : ReproducingModel β μ e) :
    hilbertWeilRepCLM Δ hc g (toHilbertCompletion v) =
      toHilbertCompletion (weilRep e Δ hc g v) := by
  simp [hilbertWeilRepCLM]

/-- The _Weil representation_ $`\omega_{\mathcal{H}}` of a multiplier {lean}`Δ` with cocycle $`1` on
the Hilbert space completion of the model: the homomorphism to the unitary operators of the
completion with $`\omega_{\mathcal{H}}(g) (j v) = j (\omega(g) v)`
({forward}`TauCeti.ReproducingModel.hilbertWeilRep_toHilbertCompletion`). -/
def hilbertWeilRep :
    G →* unitary (HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e) :=
  (hilbertWeilRepCLM Δ hc).codRestrict _ <|
    ((ContRepresentation.ofMonoidHom (hilbertWeilRepCLM Δ hc)).isUnitary_iff_norm_map.2
      fun _ x ↦ LinearIsometry.norm_map _ x).mem_unitary

/-- $`\omega_{\mathcal{H}}(g)` extends the Weil operator $`\omega(g)` of the model:
$`\omega_{\mathcal{H}}(g) (j v) = j (\omega(g) v)`. -/
@[simp]
theorem hilbertWeilRep_toHilbertCompletion (g : G) (v : ReproducingModel β μ e) :
    (hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
        (toHilbertCompletion v) = toHilbertCompletion (weilRep e Δ hc g v) :=
  hilbertWeilRepCLM_toHilbertCompletion Δ hc g v

/-- *The Weil operators move the Heisenberg operators*:
$`\omega_{\mathcal{H}}(g) \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) \omega_{\mathcal{H}}(g)`.
-/
theorem hilbertWeilRep_hilbertHeisenbergRep (g : G) (y : W) (f : HilbertCompletion β μ e) :
    (hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
        (hilbertHeisenbergRep β μ e y f) =
      hilbertHeisenbergRep β μ e (g • y)
        ((hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e) f) := by
  refine denseRange_toHilbertCompletion.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp [weilRep_heisenbergRep]

/-- *The vacuum coefficient of $`\omega_{\mathcal{H}}`*:
$`\langle j(e), \omega_{\mathcal{H}}(g)(j(e))\rangle = (\overline{\Delta(g)})^{-1}`. -/
theorem inner_vacuum_hilbertWeilRep (g : G) :
    ⟪toHilbertCompletion (vacuum : ReproducingModel β μ e),
        (hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
          (toHilbertCompletion vacuum)⟫_ℂ = (conj (Δ g))⁻¹ := by
  rw [hilbertWeilRep_toHilbertCompletion, inner_toHilbertCompletion, innerSL_vacuum]
  exact eq_inv_of_mul_eq_one_right (conj_mul_weilRep_vacuum_apply_zero Δ g hc)

/-- *Uniqueness of the Weil operators*: a bounded operator {lean}`A` of the completion with
$`A \varrho_{\mathcal{H}}(y) = \varrho_{\mathcal{H}}(g \cdot y) A` for every $`y` and vacuum
coefficient $`\langle j(e), A(j(e))\rangle = (\overline{\Delta(g)})^{-1}` is
$`\omega_{\mathcal{H}}(g)`. -/
theorem eq_hilbertWeilRep {g : G} {A : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e}
    (hA : ∀ y f, A (hilbertHeisenbergRep β μ e y f) = hilbertHeisenbergRep β μ e (g • y) (A f))
    (hAe : ⟪toHilbertCompletion (vacuum : ReproducingModel β μ e),
      A (toHilbertCompletion vacuum)⟫_ℂ = (conj (Δ g))⁻¹) :
    A = hilbertWeilRep Δ hc g := by
  let ω (k : G) : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e := hilbertWeilRep Δ hc k
  -- `ω(g⁻¹) A` commutes with every `ϱ_ℋ(y)`, so it is a scalar `c` by Schur's lemma.
  have hcomm (y : W) : Commute (ω g⁻¹ * A) (hilbertHeisenbergRep β μ e y) := by
    ext f
    simp only [ω, mul_apply_eq_comp, hA, hilbertWeilRep_hilbertHeisenbergRep, inv_smul_smul]
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, ω g⁻¹ * A = c • 1 :=
    ⟨_, eq_smul_one_of_commute_hilbertHeisenbergRep _ hcomm⟩
  have hA' : A = c • ω g := by
    have hmul : ω g * ω g⁻¹ = 1 := by
      simp only [ω, ← MulMemClass.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        OneMemClass.coe_one]
    rw [← mul_smul_one, ← hc', ← mul_assoc, hmul, one_mul]
  -- The vacuum coefficient of `A` is `c` times that of `ω(g)`, which is not `0`; so `c = 1`.
  have hΔ : (conj (Δ g))⁻¹ ≠ 0 :=
    inv_ne_zero (left_ne_zero_of_mul_eq_one (conj_mul_weilRep_vacuum_apply_zero Δ g hc))
  simp only [hA', _root_.smul_apply, inner_smul_right, ω, inner_vacuum_hilbertWeilRep] at hAe
  rw [hA', (mul_eq_right₀ hΔ).1 hAe, one_smul]

/-- The Weil representation $`\omega_{\mathcal{H}}` as a homomorphism to the unitary group of the
completion with the strong operator topology. -/
def hilbertWeilStrongUnitary : G →* StrongUnitary ℂ (HilbertCompletion β μ e) :=
  StrongUnitary.mulEquivUnitary.symm.toMonoidHom.comp (hilbertWeilRep Δ hc)

/-- {lean}`hilbertWeilStrongUnitary Δ hc g` acts as $`\omega_{\mathcal{H}}(g)`. -/
@[simp]
theorem hilbertWeilStrongUnitary_apply (g : G) (f : HilbertCompletion β μ e) :
    hilbertWeilStrongUnitary Δ hc g f =
      (hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e) f := by
  simp [hilbertWeilStrongUnitary]

/-- *The Weil representation on the completion is strongly continuous*: for a first countable group
{lean}`G`, $`\omega_{\mathcal{H}}` is continuous into the unitary group with the strong operator
topology. In particular $`(g, f) \mapsto \omega_{\mathcal{H}}(g) f` is jointly continuous. -/
theorem continuous_hilbertWeilStrongUnitary [FirstCountableTopology G] :
    Continuous (hilbertWeilStrongUnitary Δ hc) := by
  refine (StrongUnitary.continuous_iff_forall_continuous_of_dense
    denseRange_toHilbertCompletion).2 fun v ↦ ?_
  simp only [hilbertWeilStrongUnitary_apply, hilbertWeilRep_toHilbertCompletion]
  exact continuous_toHilbertCompletion.comp
    ((continuous_weilRep Δ hc).comp (continuous_id.prodMk continuous_const))

end WeilRep

end ReproducingModel

end TauCeti
