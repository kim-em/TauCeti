/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import scripts.DocRoles

set_option doc.verso true

/-!
# Coset theta series on the discriminant group

Let $`L` be a lattice in a real inner product space $`E`, with dual lattice $`L^\vee` =
{name}`ZLattice.dual` $`L` and discriminant group $`A_L = L^\vee / (L \cap L^\vee)`
({name}`ZLattice.DiscriminantGroup` $`L`). The theta series $`\theta_{\gamma+L}` of a translate
depends only on the class of $`\gamma` modulo $`L` ({name}`ZLattice.thetaCoset_eq_of_sub_mem`), so
the coset theta series descend to a family $`(\theta_{\gamma})_{\gamma \in A_L}` indexed by the
discriminant group, {forward}`ZLattice.thetaCosetClass` $`L`. This descent needs no hypothesis on
$`L`. This is the family that the vector-valued inversion law of coset theta series is stated for.
It satisfies $`\theta_0 = \Theta_L` and $`\theta_{-\gamma} = \theta_{\gamma}`; in particular,
whenever $`A_L` has an element $`\gamma \ne -\gamma`, the family is not linearly independent.

For an even lattice $`L` (in arbitrary dimension, without discreteness or fullness), every coset
theta series $`\theta_{\gamma}` ($`\gamma \in A_L`) has period $`\operatorname{level}(L)` and is
invariant under $`T^{\operatorname{level}(L)}` in every weight
({forward}`ZLattice.IsEven.thetaCosetClass_slash_T_pow_level`), descending from the
representative-level invariance {name}`ZLattice.IsEven.thetaCoset_slash_T_pow_level`. When $`L` is
an even full lattice, the modular translation $`T : \tau \mapsto \tau + 1` acts on
$`\theta_{\gamma}` with eigenvalue $`e(q_L(\gamma))`
({forward}`ZLattice.IsEven.thetaCosetClass_slash_T`), where $`e(q_L(\gamma))` is
{name}`ZLattice.IsEven.discriminantQuadraticChar`, and $`\operatorname{level}(L)` is the least
positive exponent killing all of these eigenvalues
({name}`ZLattice.IsEven.level_dvd_iff_discriminantQuadraticChar_pow_eq_one`).

When $`E` is finite-dimensional and $`A_L` is finite, splitting $`L \sqcup L^\vee` into cosets of
$`L` via {name}`ZLattice.discriminantGroupEquivQuotientSup` gives
$`\Theta_{L \sqcup L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`
({forward}`ZLattice.thetaSeries_sup_dual_eq_sum`; both sides vanish if $`L` is not discrete). When
$`L` is integral with finite $`A_L` (automatic when $`L` is full), $`L \sqcup L^\vee = L^\vee`,
recovering $`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`
({forward}`ZLattice.IsIntegral.thetaSeries_dual_eq_sum`). Conversely, on the imaginary axis
$`re \tau = 0` for discrete $`L` with finite $`A_L` in finite-dimensional $`E`, sublattice
monotonicity yields
$`\operatorname{re} \Theta_{L^\vee}(\tau) \le \sum_{\gamma \in A_L} \operatorname{re} \theta_{\gamma}(\tau)`
({forward}`ZLattice.re_thetaSeries_dual_le_sum`), with strict inequality if and only if $`L` is not
integral ({forward}`ZLattice.re_thetaSeries_dual_lt_sum_iff_not_isIntegral`). Without assuming $`L`
discrete, the dual decomposition $`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}` (both as
an equality of functions on $`\mathbb{H}` and at any point of the imaginary axis) holds if and only
if $`L` is integral ({forward}`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral`,
{forward}`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`); in particular, by
{forward}`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`, it fails at every point of
the imaginary axis whenever $`L^\vee < L`. Whenever $`L^\vee \le L` the discriminant group is
trivial, so the sum over $`A_L` reduces to $`\theta_0 = \Theta_L`
({forward}`ZLattice.finsum_thetaCosetClass_of_dual_le`,
{forward}`ZLattice.sum_thetaCosetClass_of_dual_le`). Concretely, for
$`L = \tfrac{1}{2}\mathbb{Z} \subseteq \mathbb{R}` the dual $`L^\vee = 2\mathbb{Z}` is a proper
sublattice of $`L`, the discriminant group is trivial, and
$`\Theta_{2\mathbb{Z}}(i) \ne \Theta_{\frac{1}{2}\mathbb{Z}}(i)`
({forward}`ZLattice.thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I`,
{forward}`ZLattice.thetaSeries_dual_span_one_half_I_ne_sum`).

## Main definitions

* {forward}`ZLattice.thetaCosetClass` $`L`: the coset theta series $`\theta_{\gamma}` of a class
  $`\gamma` of the discriminant group of $`L`.

## Main statements

* {forward}`ZLattice.thetaCosetClass_mk`: $`\theta_{\gamma}` is the theta series of the translate
  $`\gamma + L`.
* {forward}`ZLattice.thetaCosetClass_zero`, {forward}`ZLattice.thetaCosetClass_neg`,
  {forward}`ZLattice.thetaCosetClass_eq_zero_of_not_discreteTopology`: $`\theta_0 = \Theta_L`,
  $`\theta_{-\gamma} = \theta_{\gamma}`, and $`\theta_{\gamma} = 0` when $`L` is not discrete.
* {forward}`ZLattice.IsEven.thetaCosetClass_slash_T_pow_level`: $`\theta_{\gamma}` is invariant
  under $`T^{\operatorname{level}(L)}` in every weight.
* {forward}`ZLattice.IsEven.thetaCosetClass_slash_T`,
  {forward}`ZLattice.IsEven.thetaCosetClass_slash_T_zpow`:
  $`\theta_{\gamma} \mid[k] T^n = e(q_L(\gamma))^n \cdot \theta_{\gamma}` for an even full lattice
  $`L`.
* {forward}`ZLattice.thetaSeries_sup_dual_eq_sum`: in finite-dimensional $`E`,
  $`\Theta_{L \sqcup L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}` whenever $`A_L` is finite.
* {forward}`ZLattice.IsIntegral.thetaSeries_dual_eq_sum`: in finite-dimensional $`E`,
  $`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}` for integral $`L` with finite $`A_L`
  (automatic when $`L` is full).
* {forward}`ZLattice.re_thetaSeries_dual_le_sum`,
  {forward}`ZLattice.re_thetaSeries_dual_lt_sum_iff_not_isIntegral`: in finite-dimensional $`E`, for
  discrete $`L` with finite $`A_L`, on the imaginary axis
  $`\operatorname{re} \Theta_{L^\vee}(\tau) \le \sum_{\gamma \in A_L} \operatorname{re} \theta_{\gamma}(\tau)`,
  with strict inequality iff $`L` is not integral.
* {forward}`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral`,
  {forward}`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`: in finite-dimensional
  $`E`, for any $`L` with finite $`A_L`, $`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`
  (as functions on $`\mathbb{H}`, or at any point of the imaginary axis) holds if and only if $`L`
  is integral.
* {forward}`ZLattice.finsum_thetaCosetClass_of_dual_le`,
  {forward}`ZLattice.sum_thetaCosetClass_of_dual_le`: when $`L^\vee \le L`, the sum of
  $`\theta_{\gamma}` over $`A_L` reduces to $`\Theta_L`.
* {forward}`ZLattice.thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I`,
  {forward}`ZLattice.thetaSeries_dual_span_one_half_I_ne_sum`: for
  $`L = \tfrac{1}{2}\mathbb{Z} \subseteq \mathbb{R}`,
  $`\Theta_{2\mathbb{Z}}(i) \ne \Theta_{\frac{1}{2}\mathbb{Z}}(i)` and
  $`\Theta_{L^\vee}(i) \ne \sum_{\gamma \in A_L} \theta_{\gamma}(i)`.

## References

* W. Ebeling, _Lattices and Codes_, 3rd ed., Springer, 2013, Chapter 2.
* J.-P. Serre, _A Course in Arithmetic_, Springer, 1973, Chapter VII, §6.
-/

public section

open Complex Submodule
open scoped Pointwise Real ModularForm UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coset theta series $`\theta_{\gamma} = \theta_{\gamma+L}` of a class {lean}`γ` of the
discriminant group $`L^\vee / (L \cap L^\vee)` of {lean}`L`: the theta series
$`\operatorname{thetaCoset}(L, x)` of the translate by any representative $`x \in L^\vee` of
{lean}`γ` ({forward}`thetaCosetClass_mk`). -/
noncomputable def thetaCosetClass (L : Submodule ℤ E) (γ : DiscriminantGroup L) : ℍ → ℂ :=
  Quotient.liftOn' γ (fun x : dual L => thetaCoset L (x : E)) fun x y h =>
    thetaCoset_eq_of_sub_mem L ((discriminantGroup_mk_eq_mk_iff x y).mp (Quotient.sound' h))

variable (L : Submodule ℤ E)

/-- The coset theta series of the class of $`x \in L^\vee` is the theta series of the translate
$`x + L`. -/
@[simp]
theorem thetaCosetClass_mk (x : dual L) :
    thetaCosetClass L (Submodule.Quotient.mk x) = thetaCoset L (x : E) :=
  (rfl)

/-- The coset theta series of the zero class is the theta series of {lean}`L`. -/
@[simp]
theorem thetaCosetClass_zero : thetaCosetClass L 0 = thetaSeries L := by
  rw [← Submodule.Quotient.mk_zero, thetaCosetClass_mk, ZeroMemClass.coe_zero, thetaCoset_zero]

/-- The coset theta series of the classes $`-\gamma` and {lean}`γ` agree. -/
@[simp]
theorem thetaCosetClass_neg (γ : DiscriminantGroup L) :
    thetaCosetClass L (-γ) = thetaCosetClass L γ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => rw [← Submodule.Quotient.mk_neg, thetaCosetClass_mk, thetaCosetClass_mk,
      NegMemClass.coe_neg, thetaCoset_neg]

/-- If {lean}`L` is not discrete, every coset theta series $`\theta_{\gamma}` on $`A_L` is
identically $`0`. -/
@[simp]
theorem thetaCosetClass_eq_zero_of_not_discreteTopology (hL : ¬ DiscreteTopology L)
    (γ : DiscriminantGroup L) : thetaCosetClass L γ = 0 := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => rw [thetaCosetClass_mk, thetaCoset_eq_zero_of_not_discreteTopology L hL]

/-! ### Translation invariance at the level -/

section LevelTranslation

variable {L}

namespace IsEven

/-- For an even lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`, every integer multiple of
{lean}`level L` is a period of $`\theta_{\gamma}`. -/
theorem thetaCosetClass_intCast_vadd_of_level_dvd (hL : IsEven L) (γ : DiscriminantGroup L)
    {N : ℤ} (hN : (level L : ℤ) ∣ N) (τ : ℍ) :
    thetaCosetClass L γ ((N : ℝ) +ᵥ τ) = thetaCosetClass L γ τ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => exact hL.thetaCoset_intCast_vadd_of_level_dvd x.property hN τ

/-- For an even lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`, $`\theta_{\gamma}` has period
{lean}`level L`. -/
@[simp]
theorem thetaCosetClass_level_vadd (hL : IsEven L) (γ : DiscriminantGroup L) (τ : ℍ) :
    thetaCosetClass L γ ((level L : ℝ) +ᵥ τ) = thetaCosetClass L γ τ := by
  simpa using hL.thetaCosetClass_intCast_vadd_of_level_dvd γ dvd_rfl τ

/-- For an even lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`, $`\theta_{\gamma}` is
invariant under $`T^N` in every weight whenever {lean}`(level L : ℤ) ∣ N`. -/
theorem thetaCosetClass_slash_T_zpow_of_level_dvd (hL : IsEven L) (γ : DiscriminantGroup L)
    (k : ℤ) {N : ℤ} (hN : (level L : ℤ) ∣ N) :
    thetaCosetClass L γ ∣[k] (ModularGroup.T ^ N) = thetaCosetClass L γ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x => exact hL.thetaCoset_slash_T_zpow_of_level_dvd x.property k hN

/-- For an even lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`, $`\theta_{\gamma}` is
invariant under $`T^{\operatorname{level}(L) : \mathbb{Z}}` in every weight. -/
theorem thetaCosetClass_slash_T_zpow_level (hL : IsEven L) (γ : DiscriminantGroup L) (k : ℤ) :
    thetaCosetClass L γ ∣[k] (ModularGroup.T ^ (level L : ℤ)) = thetaCosetClass L γ :=
  hL.thetaCosetClass_slash_T_zpow_of_level_dvd γ k dvd_rfl

/-- For an even lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`, $`\theta_{\gamma}` is
invariant under $`T^{\operatorname{level}(L)}` in every weight. -/
@[simp]
theorem thetaCosetClass_slash_T_pow_level (hL : IsEven L) (γ : DiscriminantGroup L) (k : ℤ) :
    thetaCosetClass L γ ∣[k] (ModularGroup.T ^ level L) = thetaCosetClass L γ := by
  rw [← zpow_natCast, hL.thetaCosetClass_slash_T_zpow_level γ k]

end IsEven

end LevelTranslation

/-! ### Coset decomposition and integrality -/

section DualDecomposition

variable {L}

/-- When {lean}`L^∨ ≤ L`, the finitely supported sum of the coset theta series over $`A_L` is
$`\Theta_L`. -/
theorem finsum_thetaCosetClass_of_dual_le (h : dual L ≤ L) (τ : ℍ) :
    ∑ᶠ γ : DiscriminantGroup L, thetaCosetClass L γ τ = thetaSeries L τ := by
  have : Subsingleton (DiscriminantGroup L) := subsingleton_discriminantGroup_iff.mpr h
  rw [finsum_eq_single _ (0 : DiscriminantGroup L) fun γ hγ => (hγ (Subsingleton.elim γ 0)).elim,
    thetaCosetClass_zero]

/-- When {lean}`L^∨ ≤ L`, the finite sum of the coset theta series over $`A_L` is $`\Theta_L`. -/
theorem sum_thetaCosetClass_of_dual_le [Fintype (DiscriminantGroup L)] (h : dual L ≤ L) (τ : ℍ) :
    ∑ γ : DiscriminantGroup L, thetaCosetClass L γ τ = thetaSeries L τ := by
  rw [← finsum_eq_sum_of_fintype, finsum_thetaCosetClass_of_dual_le h]

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space {lean}`E`, whenever the discriminant group
$`A_L = L^\vee / (L \cap L^\vee)` is finite, the theta series of {lean}`L ⊔ L^∨` is the sum of the
coset theta series over $`A_L`: $`\Theta_{L \sqcup L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`.
When {lean}`L` is not discrete both sides vanish. -/
theorem thetaSeries_sup_dual_eq_sum [Fintype (DiscriminantGroup L)] (τ : ℍ) :
    thetaSeries (L ⊔ dual L) τ = ∑ γ : DiscriminantGroup L, thetaCosetClass L γ τ := by
  by_cases hL : DiscreteTopology L
  · have := hL
    have : Fintype (↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L)) :=
      Fintype.ofEquiv _ (discriminantGroupEquivQuotientSup L).toEquiv
    rw [← (hasSum_thetaCoset_out (L ⊔ dual L) le_sup_left τ).tsum_eq, tsum_fintype,
      ← (discriminantGroupEquivQuotientSup L).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    induction γ using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearEquiv.coe_toEquiv, discriminantGroupEquivQuotientSup_mk, thetaCosetClass_mk]
      refine congrFun (thetaCoset_eq_of_sub_mem L ?_) τ
      have hq : Submodule.Quotient.mk
          (Quotient.out (Submodule.Quotient.mk (⟨x, mem_sup_right x.property⟩ : ↥(L ⊔ dual L)) :
            ↥(L ⊔ dual L) ⧸ L.submoduleOf (L ⊔ dual L))) =
          Submodule.Quotient.mk (⟨x, mem_sup_right x.property⟩ : ↥(L ⊔ dual L)) :=
        Submodule.Quotient.mk_out _
      simpa [submoduleOf] using (Submodule.Quotient.eq _).mp hq
  · have hsup : thetaSeries (L ⊔ dual L) = 0 :=
      thetaSeries_eq_zero_of_not_discreteTopology _ (discreteTopology_sup_dual_iff.not.mpr hL)
    simp [hsup, thetaCosetClass_eq_zero_of_not_discreteTopology L hL]

/-- For an integral lattice {lean}`L` in a finite-dimensional real inner product space {lean}`E`
with finite discriminant group $`A_L = L^\vee / L`, the theta series of the dual lattice is the sum
of the coset theta series over $`A_L`: $`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`.
For an integral full lattice the discriminant group is automatically finite
({name}`IsIntegral.finite_discriminantGroup`), so a {name}`Fintype` instance is always available. -/
theorem IsIntegral.thetaSeries_dual_eq_sum (h : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (τ : ℍ) : thetaSeries (dual L) τ = ∑ γ : DiscriminantGroup L, thetaCosetClass L γ τ := by
  rw [← sup_eq_right.mpr (isIntegral_iff_le_dual.mp h), thetaSeries_sup_dual_eq_sum]

/-- For a discrete lattice {lean}`L` in a finite-dimensional real inner product space {lean}`E` with
finite discriminant group $`A_L`, on the imaginary axis the real part of $`\Theta_{L^\vee}(\tau)` is
at most the sum of the real parts of the coset theta series over $`A_L`. -/
theorem re_thetaSeries_dual_le_sum [DiscreteTopology L] [Fintype (DiscriminantGroup L)]
    {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries (dual L) τ).re ≤ ∑ γ : DiscriminantGroup L, (thetaCosetClass L γ τ).re := by
  refine (re_thetaSeries_mono (L := L ⊔ dual L) le_sup_right hτ).trans_eq ?_
  rw [thetaSeries_sup_dual_eq_sum, Complex.re_sum]

/-- For a discrete lattice {lean}`L` in a finite-dimensional real inner product space {lean}`E` with
finite discriminant group $`A_L`, on the imaginary axis
$`\operatorname{re}(\operatorname{thetaSeries}(\operatorname{dual}(L), \tau)) < \sum_{\gamma \in A_L} \operatorname{re}(\operatorname{thetaCosetClass}(L, \gamma, \tau))`
holds if and only if {lean}`L` is not integral. -/
theorem re_thetaSeries_dual_lt_sum_iff_not_isIntegral [DiscreteTopology L]
    [Fintype (DiscriminantGroup L)] {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries (dual L) τ).re < ∑ γ : DiscriminantGroup L, (thetaCosetClass L γ τ).re ↔
      ¬ IsIntegral L := by
  rw [← Complex.re_sum, ← thetaSeries_sup_dual_eq_sum,
    re_thetaSeries_lt_iff_lt_of_le (L := L ⊔ dual L) le_sup_right hτ, le_sup_right.lt_iff_ne, ne_eq,
    eq_comm, sup_eq_right, ← isIntegral_iff_le_dual]

/-- For a $`\mathbb{Z}`-submodule {lean}`L` in a finite-dimensional real inner product space
{lean}`E` with finite discriminant group $`A_L`, on the imaginary axis the dual decomposition
$`\Theta_{L^\vee}(\tau) = \sum_{\gamma \in A_L} \theta_{\gamma}(\tau)` holds if and only if
{lean}`L` is integral. -/
theorem thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero [Fintype (DiscriminantGroup L)]
    {τ : ℍ} (hτ : τ.re = 0) :
    thetaSeries (dual L) τ = ∑ γ : DiscriminantGroup L, thetaCosetClass L γ τ ↔ IsIntegral L := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.thetaSeries_dual_eq_sum τ⟩
  by_cases hL : DiscreteTopology L
  · have := hL
    rw [← thetaSeries_sup_dual_eq_sum,
      thetaSeries_eq_iff_eq_of_le_of_re_eq_zero le_sup_right hτ] at heq
    exact isIntegral_iff_le_dual.mpr (le_sup_left.trans_eq heq.symm)
  · exfalso
    simp only [thetaCosetClass_eq_zero_of_not_discreteTopology L hL, Pi.zero_apply,
      Finset.sum_const_zero] at heq
    exact thetaSeries_ne_zero_of_re_eq_zero (dual L) hτ heq

/-- For a $`\mathbb{Z}`-submodule {lean}`L` in a finite-dimensional real inner product space
{lean}`E` with finite discriminant group $`A_L`, the equality of functions on $`\mathbb{H}`,
$`\Theta_{L^\vee} = \sum_{\gamma \in A_L} \theta_{\gamma}`, holds if and only if {lean}`L` is
integral. -/
theorem thetaSeries_dual_eq_sum_iff_isIntegral [Fintype (DiscriminantGroup L)] :
    thetaSeries (dual L) = ∑ γ : DiscriminantGroup L, thetaCosetClass L γ ↔ IsIntegral L :=
  ⟨fun h ↦ (thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero UpperHalfPlane.I_re).mp <| by
      simpa using congrFun h UpperHalfPlane.I,
    fun h ↦ funext fun τ ↦ by simpa using h.thetaSeries_dual_eq_sum τ⟩

end DualDecomposition

/-! ### Even full lattices -/

section EvenFull

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] {L}

namespace IsEven

/-- The translation law of a coset theta series on the discriminant group of an even full lattice:
for {lean}`γ : DiscriminantGroup L` and $`n : \mathbb{Z}`,
$`\theta_{\gamma}(\tau + n) = e(q_L(\gamma))^n \theta_{\gamma}(\tau)`. -/
theorem thetaCosetClass_intCast_vadd (hL : IsEven L) (γ : DiscriminantGroup L) (n : ℤ) (τ : ℍ) :
    thetaCosetClass L γ ((n : ℝ) +ᵥ τ) =
      hL.discriminantQuadraticChar γ ^ n * thetaCosetClass L γ τ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaCosetClass_mk, hL.thetaCoset_intCast_vadd x.property, hL.discriminantQuadraticChar_mk,
      ← Complex.exp_intCast_mul]
    congr 2
    ring

/-- For an even full lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`,
$`\theta_{\gamma}(\tau + 1) = e(q_L(\gamma)) \theta_{\gamma}(\tau)`. -/
theorem thetaCosetClass_one_vadd (hL : IsEven L) (γ : DiscriminantGroup L) (τ : ℍ) :
    thetaCosetClass L γ ((1 : ℝ) +ᵥ τ) =
      hL.discriminantQuadraticChar γ * thetaCosetClass L γ τ := by
  simpa using hL.thetaCosetClass_intCast_vadd γ 1 τ

/-- In slash form, $`\theta_{\gamma} \mid[k] T^n = e(q_L(\gamma))^n \cdot \theta_{\gamma}` for an
even full lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`. -/
theorem thetaCosetClass_slash_T_zpow (hL : IsEven L) (γ : DiscriminantGroup L) (k n : ℤ) :
    thetaCosetClass L γ ∣[k] (ModularGroup.T ^ n) =
      (hL.discriminantQuadraticChar γ ^ n) • thetaCosetClass L γ := by
  induction γ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaCosetClass_mk, hL.thetaCoset_slash_T_zpow x.property, hL.discriminantQuadraticChar_mk,
      ← Complex.exp_intCast_mul]
    congr 2
    ring

/-- In slash form, $`\theta_{\gamma} \mid[k] T = e(q_L(\gamma)) \cdot \theta_{\gamma}` for an even
full lattice {lean}`L` and {lean}`γ : DiscriminantGroup L`. -/
theorem thetaCosetClass_slash_T (hL : IsEven L) (γ : DiscriminantGroup L) (k : ℤ) :
    thetaCosetClass L γ ∣[k] ModularGroup.T =
      hL.discriminantQuadraticChar γ • thetaCosetClass L γ := by
  simpa using hL.thetaCosetClass_slash_T_zpow γ k 1

end IsEven

end EvenFull

/-! ### Dual contained in the lattice -/

section DualLe

variable {L}

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- If {lean}`L^∨ ≤ L` and {lean}`L` is not integral, then
$`\operatorname{re} \Theta_{L^\vee}(\tau) < \operatorname{re} \Theta_L(\tau)` on the imaginary axis.
-/
theorem re_thetaSeries_dual_lt_of_dual_le_of_not_isIntegral (h : dual L ≤ L)
    (hL : ¬ IsIntegral L) {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries (dual L) τ).re < (thetaSeries L τ).re :=
  re_thetaSeries_lt_of_lt (lt_of_le_not_ge h (mt isIntegral_iff_le_dual.mpr hL)) hτ

end DualLe

/-! ### Non-integral rank-one boundary example -/

section NonIntegralBoundary

/-- On the imaginary axis,
$`\operatorname{re} \Theta_{2\mathbb{Z}}(\tau) < \operatorname{re} \Theta_{\frac{1}{2}\mathbb{Z}}(\tau)`.
-/
theorem re_thetaSeries_span_two_lt_re_thetaSeries_span_one_half {τ : ℍ} (hτ : τ.re = 0) :
    (thetaSeries (span ℤ {2} : Submodule ℤ ℝ) τ).re <
      (thetaSeries (span ℤ {1 / 2} : Submodule ℤ ℝ) τ).re := by
  have : NeZero (1 / 2 : ℝ) := ⟨by norm_num⟩
  have hsmul : (span ℤ {1 / 2} : Submodule ℤ ℝ) = (1 / 2 : ℝ) • span ℤ {1} := by
    simp [smul_span]
  have : DiscreteTopology (span ℤ {1 / 2} : Submodule ℤ ℝ) := by
    rw [hsmul]
    infer_instance
  exact re_thetaSeries_lt_of_lt span_two_lt_span_one_half hτ

/-- At $`\tau = i`, $`\Theta_{2\mathbb{Z}}(i) \ne \Theta_{\frac{1}{2}\mathbb{Z}}(i)`. -/
theorem thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I :
    thetaSeries (span ℤ {2} : Submodule ℤ ℝ) UpperHalfPlane.I ≠
      thetaSeries (span ℤ {1 / 2} : Submodule ℤ ℝ) UpperHalfPlane.I := fun h =>
  (re_thetaSeries_span_two_lt_re_thetaSeries_span_one_half UpperHalfPlane.I_re).ne
    (congrArg Complex.re h)

/-- The theta series $`\Theta_{2\mathbb{Z}}` and $`\Theta_{\frac{1}{2}\mathbb{Z}}` are distinct
functions on $`\mathbb{H}`.
-/
theorem thetaSeries_span_two_ne_thetaSeries_span_one_half :
    thetaSeries (span ℤ {2} : Submodule ℤ ℝ) ≠
      thetaSeries (span ℤ {1 / 2} : Submodule ℤ ℝ) := fun h =>
  thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I (congrFun h UpperHalfPlane.I)

/-- For $`L = \tfrac{1}{2}\mathbb{Z} \subseteq \mathbb{R}`,
$`\Theta_{L^\vee}(i) \ne \sum^{f}_{\gamma \in A_L} \theta_{\gamma}(i)`: the dual theta decomposition
fails without integrality of $`L`. -/
theorem thetaSeries_dual_span_one_half_I_ne_finsum :
    thetaSeries (dual (span ℤ {1 / 2} : Submodule ℤ ℝ)) UpperHalfPlane.I ≠
      ∑ᶠ γ : DiscriminantGroup (span ℤ {1 / 2} : Submodule ℤ ℝ),
        thetaCosetClass (span ℤ {1 / 2}) γ UpperHalfPlane.I := by
  rw [dual_span_one_half, finsum_thetaCosetClass_of_dual_le dual_span_one_half_lt.le]
  exact thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I

/-- For $`L = \tfrac{1}{2}\mathbb{Z} \subseteq \mathbb{R}`,
$`\Theta_{L^\vee}(i) \ne \sum_{\gamma \in A_L} \theta_{\gamma}(i)`:
{name}`IsIntegral.thetaSeries_dual_eq_sum` fails without the hypothesis
{name (full := ZLattice.IsIntegral)}`IsIntegral` $`L`. -/
theorem thetaSeries_dual_span_one_half_I_ne_sum :
    thetaSeries (dual (span ℤ {1 / 2} : Submodule ℤ ℝ)) UpperHalfPlane.I ≠
      ∑ γ : DiscriminantGroup (span ℤ {1 / 2} : Submodule ℤ ℝ),
        thetaCosetClass (span ℤ {1 / 2}) γ UpperHalfPlane.I := by
  rw [← finsum_eq_sum_of_fintype]
  exact thetaSeries_dual_span_one_half_I_ne_finsum

end NonIntegralBoundary

end ZLattice
