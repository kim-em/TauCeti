/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Topology.Homotopy.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The contractible almost existence property

Let $`\sigma` be a two-form on a manifold $`M`, $`W \subseteq M` and $`F : M \to \mathbb{R}`. The
level $`F^{-1}(c)` *carries a closed characteristic contractible in $`W`*
({forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic`) when the Hamiltonian vector
field $`X_F` has a nonconstant $`T`-periodic integral curve $`\gamma`, $`T > 0`, lying in
$`F^{-1}(c)`, whose loop $`\mathbb{R}/T\mathbb{Z} \to W` is contractible in $`W`. On a regular level
of a nondegenerate form such orbits trace the closed leaves of the characteristic foliation, and
they do not depend on the defining function of the level up to reparametrization
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Characteristic")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_homeomorph_isMIntegralCurve_comp`).

The level $`F^{-1}(c)` has the *contractible almost existence property* in $`W`
({forward}`TauCeti.SmoothTwoForm.HasContractibleAlmostExistence`) when for some $`\varepsilon > 0`,
almost every regular level $`F^{-1}(c')` with $`c' \in (c - \varepsilon, c + \varepsilon)` carries a
closed characteristic contractible in $`W`. This is Definition 1.1 of Barraud, Damian, Humilière and
Oancea, where $`F` is a proper smooth function on a symplectic manifold $`W` and $`F^{-1}(c)` is a
regular level in the interior of $`W`; here $`W` is a subset of an ambient manifold, and these
standing assumptions are hypotheses of the theorems that establish the property rather than part of
its definition. By the Hofer–Zehnder monotonicity argument, finiteness of the $`\pi_1`-sensitive
Hofer–Zehnder capacity
({name (scope := "TauCeti.Geometry.Symplectic.Capacity.HoferZehnder")}`TauCeti.SmoothTwoForm.contractibleHZCapacity`)
of $`W` gives the property for every such level.

Closed characteristics survive every change of the Hamiltonian which rescales the Hamiltonian vector
field along the level by a nonzero constant
({forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic.of_hamiltonianVectorField_eq_smul`):
the orbit is run at constant speed $`a`, or backwards when $`a < 0`, and its loop stays
contractible. In particular a closed characteristic on $`F^{-1}(c)` is one on the level
$`\varphi(c)` of $`\varphi \circ F` whenever $`\varphi'(c) \ne 0`
({forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic.comp`), which is how the
monotonicity argument passes from the Hamiltonians $`\varphi \circ F` competing for the capacity to
the levels of $`F`. Rescaling the form by $`a \ne 0` changes neither notion
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_smul_iff`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleAlmostExistence_smul_iff`), and both
are monotone in $`W`.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic`: a level carries a closed
  characteristic contractible in $`W`.
* {forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristicOfPeriodLE`: a level carries a
  closed characteristic contractible in $`W` of period at most $`\tau`.
* {forward}`TauCeti.SmoothTwoForm.HasContractibleAlmostExistence`: the contractible almost existence
  property of a level.

## Main results

* {forward}`TauCeti.SmoothTwoForm.hasContractibleClosedCharacteristicOfPeriodLE_of_isMIntegralCurve_smul`:
  a contractible periodic orbit of a rescaled Hamiltonian vector field, run at the compensating
  speed, is a closed characteristic, with the period rescaled accordingly.
* {forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic.of_hamiltonianVectorField_eq_smul`:
  closed characteristics are preserved by constant rescalings of the Hamiltonian vector field along
  the level.
* {forward}`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic.comp`: closed characteristics
  of $`F^{-1}(c)` are closed characteristics of the level $`\varphi(c)` of $`\varphi \circ F` when
  $`\varphi'(c) \ne 0`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.eq_of_isMIntegralCurve_comp`: a contractible
  periodic orbit of $`\varphi \circ F` is constant when its level carries no short closed
  characteristic of $`F`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleAlmostExistence_smul_iff`: the
  property is conformally invariant.
* {forward}`TauCeti.SmoothTwoForm.HasContractibleAlmostExistence.exists_hasContractibleClosedCharacteristic`:
  when the nearby values are regular, almost existence gives closed characteristics on levels
  arbitrarily close to the given one.
* {forward}`TauCeti.SmoothTwoForm.not_hasContractibleAlmostExistence_of_ae`: conversely, the
  property fails when almost every value is regular with a level carrying no contractible closed
  characteristic.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_image_iff`:
  closed characteristics are invariant under symplectic diffeomorphisms, and by its variant
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleClosedCharacteristic_image_iff_of_mpullback_eq_smul)}`IsNondegenerate.hasContractibleClosedCharacteristic_image_iff_of_mpullback_eq_smul`
  under conformally symplectic ones.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasContractibleAlmostExistence_image_iff`: so is
  the contractible almost existence property.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 1.1.
* H. Hofer, E. Zehnder, _Symplectic Invariants and Hamiltonian Dynamics_, Birkhäuser, 1994,
  Section 4.2 (the almost existence theorem).
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ σ' : SmoothTwoForm I M} {W W' : Set M} {F G : M → ℝ} {c c' : ℝ}

/-! ### Closed characteristics contractible in $`W` -/

variable (σ W F c) in
/-- The level $`F^{-1}(c)` *carries a closed characteristic contractible in {lean}`W`*: the
Hamiltonian vector field of {lean}`F` has a nonconstant $`T`-periodic integral curve with $`T > 0`,
contained in the level, whose loop $`\mathbb{R}/T\mathbb{Z} \to W` is contractible in {lean}`W`. -/
def HasContractibleClosedCharacteristic : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField F) ∧
    Periodic γ T ∧ (∃ t, γ t ≠ γ 0) ∧ (∀ t, F (γ t) = c) ∧
    ∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t

theorem hasContractibleClosedCharacteristic_iff :
    σ.HasContractibleClosedCharacteristic W F c ↔
      ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField F) ∧
        Periodic γ T ∧ (∃ t, γ t ≠ γ 0) ∧ (∀ t, F (γ t) = c) ∧
        ∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t :=
  Iff.rfl

/-- A closed characteristic contractible in {lean}`W` is contractible in every larger set. -/
theorem HasContractibleClosedCharacteristic.mono
    (h : σ.HasContractibleClosedCharacteristic W F c) (hW : W ⊆ W') :
    σ.HasContractibleClosedCharacteristic W' F c := by
  obtain ⟨T, γ, hT, hγ, hper, hne, hlev, g, hg, hgγ⟩ := h
  exact ⟨T, γ, hT, hγ, hper, hne, hlev,
    (⟨inclusion hW, continuous_inclusion hW⟩ : C(W, W')).comp g,
    hg.comp_right _, hgγ⟩

/-! ### Closed characteristics of bounded period -/

variable (σ W F c) in
/-- The level $`F^{-1}(c)` *carries a closed characteristic contractible in {lean}`W` of period at
most {lean}`τ`*: the Hamiltonian vector field of {lean}`F` has a nonconstant $`T`-periodic integral
curve with $`0 < T \le \tau`, contained in the level, whose loop $`\mathbb{R}/T\mathbb{Z} \to W` is
contractible in {lean}`W`. A bound on the period is what the Hofer–Zehnder monotonicity argument
produces near a level, and what a limit of closed characteristics on nearby levels needs. -/
def HasContractibleClosedCharacteristicOfPeriodLE (τ : ℝ) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ T ≤ τ ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField F) ∧
    Periodic γ T ∧ (∃ t, γ t ≠ γ 0) ∧ (∀ t, F (γ t) = c) ∧
    ∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t

theorem hasContractibleClosedCharacteristicOfPeriodLE_iff {τ : ℝ} :
    σ.HasContractibleClosedCharacteristicOfPeriodLE W F c τ ↔
      ∃ (T : ℝ) (γ : ℝ → M), 0 < T ∧ T ≤ τ ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField F) ∧
        Periodic γ T ∧ (∃ t, γ t ≠ γ 0) ∧ (∀ t, F (γ t) = c) ∧
        ∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t :=
  Iff.rfl

/-- A level carries a closed characteristic contractible in {lean}`W` exactly when it carries one of
some bounded period. -/
theorem hasContractibleClosedCharacteristic_iff_exists_ofPeriodLE :
    σ.HasContractibleClosedCharacteristic W F c ↔
      ∃ τ, σ.HasContractibleClosedCharacteristicOfPeriodLE W F c τ := by
  refine ⟨fun ⟨T, γ, hT, h⟩ ↦ ⟨T, T, γ, hT, le_rfl, h⟩, fun ⟨_, T, γ, hT, _, h⟩ ↦ ⟨T, γ, hT, h⟩⟩

/-- A closed characteristic of bounded period is a closed characteristic. -/
theorem HasContractibleClosedCharacteristicOfPeriodLE.hasContractibleClosedCharacteristic
    {τ : ℝ} (h : σ.HasContractibleClosedCharacteristicOfPeriodLE W F c τ) :
    σ.HasContractibleClosedCharacteristic W F c :=
  hasContractibleClosedCharacteristic_iff_exists_ofPeriodLE.2 ⟨τ, h⟩

/-- A closed characteristic contractible in {lean}`W` of period at most {lean}`τ` is contractible in
every larger set and has period at most every $`\tau' \ge \tau`. -/
theorem HasContractibleClosedCharacteristicOfPeriodLE.mono {τ τ' : ℝ}
    (h : σ.HasContractibleClosedCharacteristicOfPeriodLE W F c τ) (hW : W ⊆ W') (hτ : τ ≤ τ') :
    σ.HasContractibleClosedCharacteristicOfPeriodLE W' F c τ' := by
  obtain ⟨T, γ, hT, hTτ, hγ, hper, hne, hlev, g, hg, hgγ⟩ := h
  exact ⟨T, γ, hT, hTτ.trans hτ, hγ, hper, hne, hlev,
    (⟨inclusion hW, continuous_inclusion hW⟩ : C(W, W')).comp g, hg.comp_right _, hgγ⟩

/-- *Rescaling a contractible periodic orbit.* Let {lean}`γ` be a nonconstant integral curve of
$`a^{-1} X_F`, $`a \ne 0`, lying in the level $`F^{-1}(c)` and lifting a loop
$`\mathbb{R}/T\mathbb{Z} \to W`, $`T > 0`, which is contractible in {lean}`W`. Then
{lean}`fun t : ℝ => γ (t * a)` is a closed characteristic of $`F^{-1}(c)` contractible in {lean}`W`
of period $`T / |a|`. -/
theorem hasContractibleClosedCharacteristicOfPeriodLE_of_isMIntegralCurve_smul {T a : ℝ}
    {γ : ℝ → M} (hT : 0 < T) (ha : a ≠ 0)
    (hγ : IsMIntegralCurve γ (a⁻¹ • σ.hamiltonianVectorField F)) (hne : ∃ t, γ t ≠ γ 0)
    (hlev : ∀ t, F (γ t) = c)
    (hg : ∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t) :
    σ.HasContractibleClosedCharacteristicOfPeriodLE W F c (T / |a|) := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨g, hg, hgγ⟩ := hg
  obtain ⟨g', hg', hgg'⟩ := hg.exists_addCircle_comp_mul hT.ne' ha
  have hgγ' (t : ℝ) : (g' t : M) = γ (t * a) := by rw [hgg', hgγ]
  have hγa := hγ.comp_mul a
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul] at hγa
  refine ⟨T / |a|, fun t ↦ γ (t * a), div_pos hT (abs_pos.2 ha), le_rfl, hγa, fun t ↦ ?_,
    ⟨t₀ / a, ?_⟩, fun t ↦ hlev _, g', hg', hgγ'⟩
  · simp only [← hgγ', AddCircle.coe_add_period]
  · simpa [div_mul_cancel₀ _ ha] using ht₀

/-! ### Rescaling closed characteristics -/

/-- *Closed characteristics under rescaled Hamiltonian vector fields.* Let the level $`F^{-1}(c)`
lie in the level $`G^{-1}(c')`, and let the Hamiltonian vector field of {lean}`G` for a second form
{lean}`σ'` be {lean}`a` times that of {lean}`F` along $`F^{-1}(c)`, for a constant $`a \ne 0`. Then
every closed characteristic of $`F^{-1}(c)` contractible in {lean}`W`, run at speed {lean}`a`, is
one of $`G^{-1}(c')`. -/
theorem HasContractibleClosedCharacteristic.of_hamiltonianVectorField_eq_smul
    (h : σ.HasContractibleClosedCharacteristic W F c) {a : ℝ} (ha : a ≠ 0)
    (hG : ∀ x, F x = c → G x = c')
    (hX : ∀ x, F x = c →
      σ'.hamiltonianVectorField G x = a • σ.hamiltonianVectorField F x) :
    σ'.HasContractibleClosedCharacteristic W G c' := by
  obtain ⟨T, γ, hT, hγ, -, hne, hlev, hg⟩ := h
  refine (hasContractibleClosedCharacteristicOfPeriodLE_of_isMIntegralCurve_smul hT ha
    (fun t ↦ ?_) hne (fun t ↦ hG _ (hlev t)) hg).hasContractibleClosedCharacteristic
  rw [Pi.smul_apply, hX _ (hlev t), inv_smul_smul₀ ha]
  exact hγ t

/-- *Closed characteristics under reparametrization of the energy.* If $`\varphi'(c) \ne 0` (so
{lean}`φ` is differentiable at {lean}`c`) and {lean}`F` is differentiable along $`F^{-1}(c)`, then a
closed characteristic of $`F^{-1}(c)` contractible in {lean}`W` is one of the level $`\varphi(c)` of
$`\varphi \circ F`, since $`X_{\varphi \circ F} = \varphi'(c) X_F` along $`F^{-1}(c)`. -/
theorem HasContractibleClosedCharacteristic.comp
    (h : σ.HasContractibleClosedCharacteristic W F c) {φ : ℝ → ℝ}
    (hφ' : deriv φ c ≠ 0) (hF : ∀ x, F x = c → MDifferentiableAt I 𝓘(ℝ) F x) :
    σ.HasContractibleClosedCharacteristic W (φ ∘ F) (φ c) :=
  h.of_hamiltonianVectorField_eq_smul hφ' (fun x hx ↦ by simp [hx]) fun x hx ↦ by
    rw [hamiltonianVectorField_comp (hx ▸ differentiableAt_of_deriv_ne_zero hφ')
      (hF x hx), hx]

/-- *Orbits of $`\varphi \circ F`.* Let {lean}`σ` be nondegenerate on a manifold modelled on a
finite-dimensional space, {lean}`F` differentiable and $`\varphi : \mathbb{R} \to \mathbb{R}`
differentiable. A {lean}`T`-periodic orbit {lean}`γ` of $`X_{\varphi \circ F}` whose loop is
contractible in {lean}`W` is constant as soon as, writing $`c = \varphi'(F (\gamma 0))`, the level
of {lean}`γ 0` carries no closed characteristic contractible in {lean}`W` of period at most $`T |c|`
when $`c \ne 0`. -/
theorem IsNondegenerate.eq_of_isMIntegralCurve_comp [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hF : MDifferentiable I 𝓘(ℝ) F) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) {T : ℝ} (hT : 0 < T) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (φ ∘ F)))
    {g : C(AddCircle T, W)} (hg : g.Nullhomotopic) (hgγ : ∀ t : ℝ, (g t : M) = γ t)
    (horb : deriv φ (F (γ 0)) ≠ 0 → ¬σ.HasContractibleClosedCharacteristicOfPeriodLE W F (F (γ 0))
      (T * |deriv φ (F (γ 0))|)) :
    ∀ t, γ t = γ 0 := by
  set c := deriv φ (F (γ 0))
  have hX (x : M) :
      σ.hamiltonianVectorField (φ ∘ F) x = deriv φ (F x) • σ.hamiltonianVectorField F x :=
    hamiltonianVectorField_comp (hφ _) (hF x)
  -- `F` is constant along `γ`, since `dF(X_{φ ∘ F}) = φ'(F) dF(X_F) = 0`.
  have hlev (t : ℝ) : F (γ t) = F (γ 0) :=
    (hγ.isMIntegralCurveOn univ).apply_eq_of_mvfderiv_apply_eq_zero
      isPreconnected_univ (fun u _ ↦ hF _) (fun u _ ↦ by
        rw [hX, map_smul,
          (hσ.isHamiltonianVectorField_hamiltonianVectorField F).mvfderiv_apply_self, smul_zero])
      (mem_univ 0) (mem_univ t)
  -- Along the level of `γ 0`, `X_{φ ∘ F} = c X_F`; if `c = 0` the field vanishes along `γ`.
  have hXγ (t : ℝ) :
      σ.hamiltonianVectorField (φ ∘ F) (γ t) = c • σ.hamiltonianVectorField F (γ t) := by
    rw [hX, hlev]
  by_cases hc : c = 0
  · exact fun t ↦ hγ.apply_eq_of_forall_eq_zero (fun u ↦ by rw [hXγ, hc, zero_smul]) 0 t
  -- Otherwise `t ↦ γ (t / c)` is a closed characteristic of period `T |c|`, which is excluded.
  by_contra hne
  have hγc : IsMIntegralCurve γ (c⁻¹⁻¹ • σ.hamiltonianVectorField F) := fun t ↦ by
    rw [inv_inv, Pi.smul_apply, ← hXγ]
    exact hγ t
  have h := hasContractibleClosedCharacteristicOfPeriodLE_of_isMIntegralCurve_smul hT
    (inv_ne_zero hc) hγc (not_forall.1 hne) hlev ⟨g, hg, hgγ⟩
  rw [abs_inv, div_inv_eq_mul] at h
  exact horb hc h

/-- *Conformal invariance of closed characteristics.* For a nondegenerate form on a
finite-dimensional manifold and $`a \ne 0`, the closed characteristics contractible in {lean}`W` of
$`a\sigma` and of {lean}`σ` are the same: $`X^{a\sigma}_F = a^{-1} X^\sigma_F`. -/
theorem IsNondegenerate.hasContractibleClosedCharacteristic_smul_iff [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {a : ℝ} (ha : a ≠ 0) :
    (a • σ).HasContractibleClosedCharacteristic W F c ↔
      σ.HasContractibleClosedCharacteristic W F c := by
  refine ⟨fun h ↦ h.of_hamiltonianVectorField_eq_smul ha (fun _ ↦ id) fun x _ ↦ ?_,
    fun h ↦ h.of_hamiltonianVectorField_eq_smul (inv_ne_zero ha) (fun _ ↦ id) fun x _ ↦ ?_⟩
  · rw [hσ.hamiltonianVectorField_smul ha, Pi.smul_apply, smul_inv_smul₀ ha]
  · rw [hσ.hamiltonianVectorField_smul ha, Pi.smul_apply]

/-! ### The contractible almost existence property -/

variable (σ W F c) in
/-- The level $`F^{-1}(c)` has the *contractible almost existence property* in {lean}`W` when for
some $`\varepsilon > 0`, almost every regular level $`F^{-1}(c')` with
$`c' \in (c - \varepsilon, c + \varepsilon)` carries a closed characteristic contractible in
{lean}`W` (Barraud–Damian–Humilière–Oancea, Definition 1.1). -/
def HasContractibleAlmostExistence : Prop :=
  ∃ ε > 0, ∀ᵐ c' : ℝ, c' ∈ Ioo (c - ε) (c + ε) → IsRegularValue I 𝓘(ℝ) F c' →
    σ.HasContractibleClosedCharacteristic W F c'

theorem hasContractibleAlmostExistence_iff :
    σ.HasContractibleAlmostExistence W F c ↔
      ∃ ε > 0, ∀ᵐ c' : ℝ, c' ∈ Ioo (c - ε) (c + ε) → IsRegularValue I 𝓘(ℝ) F c' →
        σ.HasContractibleClosedCharacteristic W F c' :=
  Iff.rfl

/-- The contractible almost existence property in {lean}`W` implies it in every larger set. -/
theorem HasContractibleAlmostExistence.mono (h : σ.HasContractibleAlmostExistence W F c)
    (hW : W ⊆ W') : σ.HasContractibleAlmostExistence W' F c := by
  obtain ⟨ε, hε, hae⟩ := h
  exact ⟨ε, hε, hae.mono fun _ hc' hmem hreg ↦ (hc' hmem hreg).mono hW⟩

/-- *Almost existence gives nearby closed characteristics.* If a level $`F^{-1}(c)` has the
contractible almost existence property in {lean}`W`, and every value in $`(c - \delta, c + \delta)`
is regular, then some level $`F^{-1}(c')` with $`c' \in (c - \delta, c + \delta)` carries a closed
characteristic contractible in {lean}`W`. -/
theorem HasContractibleAlmostExistence.exists_hasContractibleClosedCharacteristic
    (h : σ.HasContractibleAlmostExistence W F c) {δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ c' ∈ Ioo (c - δ) (c + δ), IsRegularValue I 𝓘(ℝ) F c') :
    ∃ c' ∈ Ioo (c - δ) (c + δ), σ.HasContractibleClosedCharacteristic W F c' := by
  obtain ⟨ε, hε, hae⟩ := h
  set η := min δ ε
  have hηδ : η ≤ δ := min_le_left δ ε
  have hηε : η ≤ ε := min_le_right δ ε
  -- Almost every value of the nonempty interval `(c - η, c + η)` gives such a level.
  obtain ⟨c', hc', h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (c - η) (c + η))
    (by rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith [lt_min hδ hε])
    (ae_restrict_of_ae hae)
  have hcδ : c' ∈ Ioo (c - δ) (c + δ) := Ioo_subset_Ioo (by linarith) (by linarith) hc'
  have hcε : c' ∈ Ioo (c - ε) (c + ε) := Ioo_subset_Ioo (by linarith) (by linarith) hc'
  exact ⟨c', hcδ, h' hcε (hreg c' hcδ)⟩

/-- *Almost existence fails where closed characteristics are absent.* If almost every value is a
regular value of {lean}`F` whose level carries no closed characteristic contractible in {lean}`W`,
then no level of {lean}`F` has the contractible almost existence property in {lean}`W`: the property
asks for such closed characteristics on almost every regular level of an interval of positive
length. -/
theorem not_hasContractibleAlmostExistence_of_ae
    (h : ∀ᵐ c', IsRegularValue I 𝓘(ℝ) F c' ∧ ¬σ.HasContractibleClosedCharacteristic W F c') :
    ¬σ.HasContractibleAlmostExistence W F c := by
  rintro ⟨ε, hε, hae⟩
  -- Almost every value lies outside `(c - ε, c + ε)`, an interval of positive length.
  have hout : ∀ᵐ c' : ℝ, c' ∉ Ioo (c - ε) (c + ε) := by
    filter_upwards [hae, h] with c' h₁ h₂ hmem using h₂.2 (h₁ hmem h₂.1)
  have hzero := ae_iff.1 hout
  simp only [not_not, ofPred_mem_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- *Conformal invariance of almost existence.* For a nondegenerate form on a
finite-dimensional manifold and $`a \ne 0`, a level has the contractible almost existence property
for $`a\sigma` exactly when it has it for {lean}`σ`. -/
theorem IsNondegenerate.hasContractibleAlmostExistence_smul_iff [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {a : ℝ} (ha : a ≠ 0) :
    (a • σ).HasContractibleAlmostExistence W F c ↔ σ.HasContractibleAlmostExistence W F c := by
  simp only [hasContractibleAlmostExistence_iff, hσ.hasContractibleClosedCharacteristic_smul_iff ha]

/-! ### Invariance under symplectomorphisms -/

section Invariance

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] {σ₂ : SmoothTwoForm I₂ M₂}

/-- *Symplectomorphisms carry closed characteristics to closed characteristics.* If a diffeomorphism
$`\psi : M \to M_2` pulls a nondegenerate form {lean}`σ₂` back to {lean}`σ`, and {lean}`F` is
differentiable along its level $`F^{-1}(c)`, then the image under {lean}`ψ` of a closed
characteristic of $`F^{-1}(c)` contractible in {lean}`W` is a closed characteristic of the level
{lean}`c` of $`F \circ \psi^{-1}`, contractible in $`\psi(W)`. -/
theorem HasContractibleClosedCharacteristic.image (hσ₂ : σ₂.IsNondegenerate)
    (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ)
    (hF : ∀ x, F x = c → MDifferentiableAt I 𝓘(ℝ) F x)
    (h : σ.HasContractibleClosedCharacteristic W F c) :
    σ₂.HasContractibleClosedCharacteristic (ψ '' W) (F ∘ ψ.symm) c := by
  have hσ : σ.IsNondegenerate := hψ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph
    ψ.isLocalDiffeomorph
  obtain ⟨T, γ, hT, hγ, hper, ⟨t₀, ht₀⟩, hlev, g, hg, hgγ⟩ := h
  have hFψ : (F ∘ ψ.symm) ∘ ψ = F := funext fun x ↦ by simp
  refine ⟨T, ψ ∘ γ, hT, ?_, hper.comp ψ, ⟨t₀, fun h ↦ ht₀ (ψ.injective h)⟩,
    fun t ↦ by simp [hlev], (⟨fun x ↦ ⟨ψ x, mem_image_of_mem ψ x.property⟩, by fun_prop⟩ :
      C(W, ψ '' W)).comp g, hg.comp_right _, fun t ↦ by simp [hgγ]⟩
  refine hσ.isMIntegralCurve_comp_hamiltonianVectorField hσ₂ ψ.contMDiff hψ
    (fun _ ↦ (ψ.isInvertible_mfderiv (by simp)).surjective) (fun t ↦ ?_) (by rwa [hFψ])
  -- `F ∘ ψ⁻¹` is differentiable at `ψ (γ t)` because `F` is differentiable at `γ t`.
  have hFt := hF _ (hlev t)
  rw [← ψ.symm_apply_apply (γ t)] at hFt
  exact hFt.comp _ ((ψ.symm.contMDiff _).mdifferentiableAt (by simp))

/-- *Closed characteristics are symplectically invariant.* If a diffeomorphism $`\psi : M \to M_2`
pulls a nondegenerate form {lean}`σ₂` back to {lean}`σ`, and {lean}`F` is differentiable along its
level $`F^{-1}(c)`, then the level {lean}`c` of $`F \circ \psi^{-1}` carries a closed characteristic
contractible in $`\psi(W)` exactly when $`F^{-1}(c)` carries one contractible in {lean}`W`. -/
theorem IsNondegenerate.hasContractibleClosedCharacteristic_image_iff
    (hσ₂ : σ₂.IsNondegenerate) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ)
    (hF : ∀ x, F x = c → MDifferentiableAt I 𝓘(ℝ) F x) :
    σ₂.HasContractibleClosedCharacteristic (ψ '' W) (F ∘ ψ.symm) c ↔
      σ.HasContractibleClosedCharacteristic W F c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image hσ₂ ψ hψ hF⟩
  have hσ : σ.IsNondegenerate := hψ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph
    ψ.isLocalDiffeomorph
  have hF' (y : M₂) (hy : (F ∘ ψ.symm) y = c) : MDifferentiableAt I₂ 𝓘(ℝ) (F ∘ ψ.symm) y :=
    (hF _ hy).comp y ((ψ.symm.contMDiff _).mdifferentiableAt (by simp))
  have h' := h.image hσ ψ.symm (SmoothForm.mpullback_symm_eq_of_mpullback_eq hψ) hF'
  -- `Diffeomorph.symm` is involutive by definition.
  have hψ' : ψ.symm.symm = ψ := rfl
  have hFψ : (F ∘ ψ.symm) ∘ ψ = F := funext fun x ↦ by simp
  rwa [hψ', hFψ, ψ.symm_image_image] at h'

/-- *Closed characteristics are conformally invariant.* If a diffeomorphism $`\psi : M \to M_2`
pulls a nondegenerate form {lean}`σ₂` back to $`a\sigma` for a constant $`a \ne 0`, and {lean}`F` is
differentiable along its level $`F^{-1}(c)`, then the level {lean}`c` of $`F \circ \psi^{-1}`
carries a closed characteristic contractible in $`\psi(W)` for {lean}`σ₂` exactly when $`F^{-1}(c)`
carries one contractible in {lean}`W` for {lean}`σ`. -/
theorem IsNondegenerate.hasContractibleClosedCharacteristic_image_iff_of_mpullback_eq_smul
    (hσ₂ : σ₂.IsNondegenerate) (ψ : M ≃ₘ⟮I, I₂⟯ M₂) {a : ℝ} (ha : a ≠ 0)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = a • σ)
    (hF : ∀ x, F x = c → MDifferentiableAt I 𝓘(ℝ) F x) :
    σ₂.HasContractibleClosedCharacteristic (ψ '' W) (F ∘ ψ.symm) c ↔
      σ.HasContractibleClosedCharacteristic W F c := by
  have haσ : (a • σ).IsNondegenerate := hψ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph
    ψ.isLocalDiffeomorph
  have hσ : σ.IsNondegenerate := (isNondegenerate_smul_iff a ha).1 haσ
  rw [hσ₂.hasContractibleClosedCharacteristic_image_iff ψ hψ hF,
    hσ.hasContractibleClosedCharacteristic_smul_iff ha]

/-- *Almost existence is symplectically invariant.* If a diffeomorphism $`\psi : M \to M_2` pulls a
nondegenerate form {lean}`σ₂` back to {lean}`σ`, then the level {lean}`c` of $`F \circ \psi^{-1}`
has the contractible almost existence property in $`\psi(W)` for {lean}`σ₂` exactly when
$`F^{-1}(c)` has it in {lean}`W` for {lean}`σ`. The regular values of $`F \circ \psi^{-1}` are those
of {lean}`F`, and {lean}`F` is differentiable along its regular levels, so no smoothness of
{lean}`F` is assumed. -/
theorem IsNondegenerate.hasContractibleAlmostExistence_image_iff
    (hσ₂ : σ₂.IsNondegenerate) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    σ₂.HasContractibleAlmostExistence (ψ '' W) (F ∘ ψ.symm) c ↔
      σ.HasContractibleAlmostExistence W F c := by
  simp only [hasContractibleAlmostExistence_iff, ψ.symm.isRegularValue_comp_iff (by simp)]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ Filter.eventually_congr
    (Filter.Eventually.of_forall fun c' ↦ imp_congr_right fun _ ↦ imp_congr_right fun hc' ↦ ?_)
  exact hσ₂.hasContractibleClosedCharacteristic_image_iff ψ hψ fun x hx ↦
    (hc'.isRegularPoint hx).mdifferentiableAt

end Invariance

end SmoothTwoForm

end TauCeti
