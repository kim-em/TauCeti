/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted substitution operators on Tate algebras

Let $`R` be a complete ultrametric normed commutative ring. For a series $`g` and series
$`h_1, \ldots, h_k` of Gauss norm $`\|h_i\| \le r_i` in variables $`Y`, the _weighted substitution_
$`f \mapsto g \cdot f(h)` is a continuous $`R`-linear map from series in $`X_1, \ldots, X_k`
restricted at polyradii $`r` to series in $`Y`
({forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM`). It is built from the analytic
substitution $`f \mapsto f(h)` and multiplication by $`g`. Weighted substitutions such as
$`f \mapsto g \cdot f(X^p)` are building blocks of the operators of nonarchimedean spectral theory:
Dwork's operator and the $`U_p` operator on overconvergent forms are obtained by composing them with
Dwork's $`\psi` or with a trace.

At unit radius the coefficient isometry identifies the Tate algebras in $`X` and in $`Y` with the
model spaces $`C_0(\operatorname{Fin}(k) \to_0 \mathbb{N}, R)` and $`C_0(\tau \to_0 \mathbb{N}, R)`,
and the weighted substitution becomes an operator {forward}`TauCeti.MvPowerSeries.weightedSubstCLM`
between them. Its matrix has the entries

$`a_{e t} = \operatorname{coeff}(e, g \cdot h_1^{t_1} \cdots h_k^{t_k})`

({forward}`TauCeti.MvPowerSeries.matrixCoeff_weightedSubstCLM`): column $`t` is the coefficient
family of the image $`g h^t` of the monomial $`X^t`.

Weighted substitutions compose: substituting $`h'` with weight $`g'` and then $`h` with weight $`g`
is substituting $`h'(h)` with weight $`g \cdot g'(h)`
({forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM_comp`). The weight $`1` with $`h = X`
gives the identity, while $`h = 0` gives the map $`f \mapsto f(0) \cdot g`, since $`f(0)` is the
constant coefficient ({name}`TauCeti.MvPowerSeries.restrictedAnalyticSubst_zero_apply`,
{forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM_zero_apply`). This map has finite rank
({forward}`TauCeti.MvPowerSeries.isFiniteRank_restrictedWeightedSubstCLM_zero`,
{forward}`TauCeti.MvPowerSeries.isFiniteRank_weightedSubstCLM_zero`). Row compactness of weighted
substitutions converging on a larger polydisc is in
{module -checked}`TauCeti.Analysis.Normed.Operator.RowCompact.WeightedSubst`.

## Main definitions

* {forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM`: the operator
  $`f \mapsto g \cdot f(h)` between restricted-series algebras.
* {forward}`TauCeti.MvPowerSeries.weightedSubstCLM`: the same operator at unit radius, between the
  coefficient model spaces.

## Main results

* {forward}`TauCeti.MvPowerSeries.matrixCoeff_weightedSubstCLM`: the matrix entries
  $`\operatorname{coeff}(e, g h^t)`.
* {forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM_comp`,
  {forward}`TauCeti.MvPowerSeries.weightedSubstCLM_comp`: the composition law.
* {forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM_one_X`,
  {forward}`TauCeti.MvPowerSeries.weightedSubstCLM_one_X`: the identity.
* {forward}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM_zero_apply`,
  {forward}`TauCeti.MvPowerSeries.weightedSubstCLM_zero_apply`,
  {forward}`TauCeti.MvPowerSeries.isFiniteRank_restrictedWeightedSubstCLM_zero`,
  {forward}`TauCeti.MvPowerSeries.isFiniteRank_weightedSubstCLM_zero`: substitution of zero has
  finite rank.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §§2–3.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127*
  (1997), 417–479, Appendix A.
* B. Dwork, _On the zeta function of a hypersurface_, Publ. Math. IHÉS *12* (1962), 5–68.
-/

public section

open scoped ZeroAtInfty

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {k m : ℕ} {τ R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

section Restricted

variable {r : Fin k → ℝ} {s : τ → ℝ} [∀ j, Fact (0 < s j)]

variable [∀ i, Fact (0 < r i)]

/-- *Weighted substitution.* For $`g \in R\{Y/s\}` and $`h_i \in R\{Y/s\}` with $`\|h_i\| \le r_i`,
the continuous {lean}`R`-linear map $`R\{X/r\} \to R\{Y/s\}` sending $`f` to $`g \cdot f(h)`. -/
noncomputable def restrictedWeightedSubstCLM (g : IsRestricted.subring (R := R) s)
    (h : Fin k → IsRestricted.subring (R := R) s) (hh : ∀ i, ‖h i‖ ≤ r i) :
    IsRestricted.subring (R := R) r →L[R] IsRestricted.subring (R := R) s where
  toLinearMap := LinearMap.mulLeft R g ∘ₗ (restrictedAnalyticSubst h hh).toLinearMap
  cont := continuous_const.mul (continuous_restrictedAnalyticSubst h hh)

/-- The weighted substitution sends {lean}`f` to $`g \cdot f(h)`. -/
@[simp]
theorem restrictedWeightedSubstCLM_apply (g : IsRestricted.subring (R := R) s)
    (h : Fin k → IsRestricted.subring (R := R) s) (hh : ∀ i, ‖h i‖ ≤ r i)
    (f : IsRestricted.subring (R := R) r) :
    restrictedWeightedSubstCLM g h hh f = g * restrictedAnalyticSubst h hh f :=
  (rfl)

/-- The weighted substitution is bounded by the norm of its weight:
$`\|g \cdot f(h)\| \le \|g\| \|f\|`. -/
theorem norm_restrictedWeightedSubstCLM_apply_le (g : IsRestricted.subring (R := R) s)
    (h : Fin k → IsRestricted.subring (R := R) s) (hh : ∀ i, ‖h i‖ ≤ r i)
    (f : IsRestricted.subring (R := R) r) :
    ‖restrictedWeightedSubstCLM g h hh f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [restrictedWeightedSubstCLM_apply]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_restrictedAnalyticSubst_le h hh f) (norm_nonneg g))

/-- *Composition of weighted substitutions*: substituting {lean}`h'` with weight {lean}`g'`, then
{lean}`h` with weight {lean}`g`, is substituting $`h'(h)` with weight $`g \cdot g'(h)`. -/
theorem restrictedWeightedSubstCLM_comp {r' : Fin m → ℝ} [∀ j, Fact (0 < r' j)]
    (g : IsRestricted.subring (R := R) s) (h : Fin k → IsRestricted.subring (R := R) s)
    (hh : ∀ i, ‖h i‖ ≤ r i) (g' : IsRestricted.subring (R := R) r)
    (h' : Fin m → IsRestricted.subring (R := R) r) (hh' : ∀ j, ‖h' j‖ ≤ r' j) :
    (restrictedWeightedSubstCLM g h hh).comp (restrictedWeightedSubstCLM g' h' hh') =
      restrictedWeightedSubstCLM (g * restrictedAnalyticSubst h hh g')
        (fun j ↦ restrictedAnalyticSubst h hh (h' j))
        (fun j ↦ (norm_restrictedAnalyticSubst_le h hh (h' j)).trans (hh' j)) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, restrictedWeightedSubstCLM_apply, map_mul,
    restrictedAnalyticSubst_restrictedAnalyticSubst, mul_assoc]

/-- *The identity is a weighted substitution*: weight $`1` and $`h = X`. -/
theorem restrictedWeightedSubstCLM_one_X [NormOneClass R] :
    restrictedWeightedSubstCLM (s := r) 1
        (fun i ↦ ⟨X i, isRestricted_monomial r (Finsupp.single i 1) 1⟩)
        (fun i ↦ (norm_X i).le) = ContinuousLinearMap.id R _ := by
  ext1 f
  rw [restrictedWeightedSubstCLM_apply, restrictedAnalyticSubst_self, one_mul, AlgHom.id_apply,
    ContinuousLinearMap.id_apply]

/-- *Substituting zero*: the weighted substitution with $`h = 0` sends {lean}`f` to $`f(0) \cdot g`.
-/
theorem restrictedWeightedSubstCLM_zero_apply (g : IsRestricted.subring (R := R) s)
    (hh : ∀ i, ‖(0 : Fin k → IsRestricted.subring (R := R) s) i‖ ≤ r i)
    (f : IsRestricted.subring (R := R) r) :
    restrictedWeightedSubstCLM g 0 hh f = constantCoeff (f : MvPowerSeries (Fin k) R) • g := by
  rw [restrictedWeightedSubstCLM_apply, restrictedAnalyticSubst_zero_apply, mul_comm,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- *Substituting zero has finite rank* at any polyradii: the range of the weighted
substitution with $`h = 0` lies in the line spanned by the weight. -/
theorem isFiniteRank_restrictedWeightedSubstCLM_zero (g : IsRestricted.subring (R := R) s)
    (hh : ∀ i, ‖(0 : Fin k → IsRestricted.subring (R := R) s) i‖ ≤ r i) :
    (restrictedWeightedSubstCLM g 0 hh : IsRestricted.subring (R := R) r →ₗ[R]
      IsRestricted.subring (R := R) s).IsFiniteRank :=
  LinearMap.isFiniteRank_iff_forall_mem.2 ⟨R ∙ g, Submodule.fg_span_singleton g, fun f ↦ by
    rw [ContinuousLinearMap.coe_coe, restrictedWeightedSubstCLM_zero_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)⟩

end Restricted

section Coefficients

/-- *Weighted substitution on the coefficient model.* At unit radius, the weighted substitution
$`f \mapsto g \cdot f(h)`, transported along the coefficient isometries to an operator between the
model spaces $`C_0(\operatorname{Fin}(k) \to_0 \mathbb{N}, R)` and $`C_0(\tau \to_0 \mathbb{N}, R)`.
-/
noncomputable def weightedSubstCLM (g : IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ))
    (h : Fin k → IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ)) (hh : ∀ i, ‖h i‖ ≤ 1) :
    C₀(WithDiscreteTopology (Fin k →₀ ℕ), R) →L[R] C₀(WithDiscreteTopology (τ →₀ ℕ), R) :=
  restrictedCoeffLinearIsometryEquiv.toContinuousLinearEquiv.arrowCongrEquiv
    restrictedCoeffLinearIsometryEquiv.toContinuousLinearEquiv (restrictedWeightedSubstCLM g h hh)

variable (g : IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ))
  (h : Fin k → IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ)) (hh : ∀ i, ‖h i‖ ≤ 1)

/-- The coefficient-model weighted substitution is the Tate-algebra weighted substitution read
through the coefficient isometries. -/
theorem weightedSubstCLM_apply (x : C₀(WithDiscreteTopology (Fin k →₀ ℕ), R)) :
    weightedSubstCLM g h hh x = restrictedCoeffLinearIsometryEquiv
      (restrictedWeightedSubstCLM g h hh (restrictedCoeffLinearIsometryEquiv.symm x)) := by
  simp [weightedSubstCLM]

/-- The coordinate {lean}`e` of the image of {lean}`x` is the coefficient of $`Y^e` in
$`g \cdot f(h)`, where $`f` is the series with coefficient family {lean}`x`. -/
@[simp]
theorem weightedSubstCLM_apply_toTopology (x : C₀(WithDiscreteTopology (Fin k →₀ ℕ), R))
    (e : τ →₀ ℕ) :
    weightedSubstCLM g h hh x (.toTopology ⊥ e) =
      coeff e ((g : MvPowerSeries τ R) *
        (restrictedAnalyticSubst h hh (restrictedCoeffLinearIsometryEquiv.symm x) :
          MvPowerSeries τ R)) := by
  rw [weightedSubstCLM_apply, restrictedCoeffLinearIsometryEquiv_apply,
    restrictedWeightedSubstCLM_apply, Subring.coe_mul]

/-- *The matrix of a weighted substitution*: the entry in row {lean}`e` and column {lean}`t` is the
coefficient of $`Y^e` in $`g \cdot h_1^{t_1} \cdots h_k^{t_k}`, the image of the monomial $`X^t`. -/
@[simp]
theorem matrixCoeff_weightedSubstCLM [DecidableEq (WithDiscreteTopology (Fin k →₀ ℕ))]
    (e : τ →₀ ℕ) (t : Fin k →₀ ℕ) :
    (weightedSubstCLM g h hh).matrixCoeff (.toTopology ⊥ e) (.toTopology ⊥ t) =
      coeff e ((g : MvPowerSeries τ R) * ∏ i, (h i : MvPowerSeries τ R) ^ t i) := by
  have hx : (restrictedCoeffLinearIsometryEquiv.symm
      (ZeroAtInftyContinuousMap.single (.toTopology ⊥ t) (1 : R)) :
        IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) =
      ⟨monomial t 1, isRestricted_monomial _ t 1⟩ :=
    (LinearIsometryEquiv.symm_apply_eq _).2 <| by
      convert (restrictedCoeffLinearIsometryEquiv_monomial t (1 : R)).symm
  rw [ContinuousLinearMap.matrixCoeff_apply, weightedSubstCLM_apply_toTopology, hx,
    restrictedAnalyticSubst_apply, restrictedEval₂_monomial, map_one, one_mul]
  simp only [SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd]

/-- *Composition of coefficient-model weighted substitutions*: substituting {lean}`h'` with weight
{lean}`g'`, then {lean}`h` with weight {lean}`g`, is substituting $`h'(h)` with weight
$`g \cdot g'(h)`. -/
theorem weightedSubstCLM_comp (g' : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (h' : Fin m → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (hh' : ∀ j, ‖h' j‖ ≤ 1) :
    (weightedSubstCLM g h hh).comp (weightedSubstCLM g' h' hh') =
      weightedSubstCLM (g * restrictedAnalyticSubst h hh g')
        (fun j ↦ restrictedAnalyticSubst h hh (h' j))
        (fun j ↦ (norm_restrictedAnalyticSubst_le h hh (h' j)).trans (hh' j)) := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply, weightedSubstCLM_apply, weightedSubstCLM_apply,
    LinearIsometryEquiv.symm_apply_apply, ← ContinuousLinearMap.comp_apply,
    restrictedWeightedSubstCLM_comp, weightedSubstCLM_apply]

/-- *The identity is a weighted substitution* on the coefficient model: weight $`1` and
$`h = X`. -/
theorem weightedSubstCLM_one_X [NormOneClass R] :
    weightedSubstCLM (τ := Fin k) 1
        (fun i ↦ ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩)
        (fun i ↦ (norm_X i).le) = ContinuousLinearMap.id R _ := by
  ext1 x
  rw [weightedSubstCLM_apply, restrictedWeightedSubstCLM_one_X, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]

/-- *Substituting zero*: the weighted substitution with $`h = 0` sends the coefficient family
{lean}`x` of $`f` to $`f(0) \cdot g`. -/
theorem weightedSubstCLM_zero_apply (x : C₀(WithDiscreteTopology (Fin k →₀ ℕ), R)) :
    weightedSubstCLM g 0 (fun _ ↦ by simp) x =
      x (.toTopology ⊥ 0) • restrictedCoeffLinearIsometryEquiv g := by
  rw [weightedSubstCLM_apply, restrictedWeightedSubstCLM_zero_apply, map_smul,
    ← coeff_zero_eq_constantCoeff_apply, restrictedCoeffLinearIsometryEquiv_symm_apply]

/-- *Substituting zero has finite rank*: the weighted substitution with $`h = 0` is a linear map
of finite rank. -/
theorem isFiniteRank_weightedSubstCLM_zero :
    LinearMap.IsFiniteRank (weightedSubstCLM g (0 : Fin k → _) (fun _ ↦ by simp) :
      C₀(WithDiscreteTopology (Fin k →₀ ℕ), R) →ₗ[R] C₀(WithDiscreteTopology (τ →₀ ℕ), R)) :=
  LinearMap.isFiniteRank_iff_forall_mem.2
    ⟨R ∙ restrictedCoeffLinearIsometryEquiv g, Submodule.fg_span_singleton _, fun x ↦ by
      rw [ContinuousLinearMap.coe_coe, weightedSubstCLM_zero_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

end Coefficients

end TauCeti.MvPowerSeries
