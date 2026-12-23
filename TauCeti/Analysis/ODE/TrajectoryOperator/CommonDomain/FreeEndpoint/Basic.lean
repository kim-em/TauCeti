/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Integral.Exp.Decay
import scripts.DocRoles

set_option doc.verso true

/-!
# Free endpoint variables for the trajectory operator over a common domain

Let $`\iota` (a continuous $`\mathbb{R}`-linear map from $`D` to $`H`) embed a Banach space $`D`
into a Banach space $`H`, and let $`A(s)` (continuous $`\mathbb{R}`-linear maps from $`D` to $`H`)
be a family of operators converging at an end of the line to an operator $`A_0` with a kernel, as
the asymptotic operator $`A_0 = -J \partial_t - S` of a Floer cylinder or strip with domain
$`D = H^1` in $`H = L^2` has at a degenerate (Morse–Bott) end. The operator
$`D_A u = (\iota \circ u)' + A u` from $`L^p(\mathbb{R}, D) \cap W^{1,p}(\mathbb{R}, H)` to
$`L^p(\mathbb{R}, H)` is {name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` applied to ι.
On the exponentially weighted spaces
$`\{u \mid \exp w \cdot u \in L^p(\mathbb{R}, D) \cap W^{1,p}(\mathbb{R}, H)\}` it only sees the
solutions decaying to $`0`, and the solutions converging to a nonzero vector $`v \in \ker A_0` are
recovered by adjoining $`v` as a free variable, extended into the line by a cutoff $`\chi`:

$`D_{\mathrm{extended}}(u, v) = D_A u + D_A(\chi \cdot v)`.

This file carries the finite-dimensional construction of
{module}`TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint`, which is the case $`D = H`,
$`\iota = id`, over to a compactly or otherwise embedded common domain, where $`A_0` is unbounded on
$`H`.

Multiplication by $`\exp w` identifies the weighted spaces with the unweighted ones and conjugates
$`D_A` to the trajectory operator of $`A - w' \iota`. In these coordinates a free variable
$`v \in D` at an end with cutoff $`\chi` contributes the _end tail_

$`\operatorname{endTail}(w, \chi, \iota, A, v) = \exp w \cdot (\chi' \cdot \iota v + \chi \cdot A v)`,

the weighted image of $`\chi \cdot v` under $`D_A`. For a finite family of ends $`i` with cutoffs
$`\chi i` and spaces of free variables $`K i \subseteq D`, {name}`TauCeti.WeakDerivStep.endTailL`
sends $`(v i)_i` to the class of $`\sum_i \operatorname{endTail}(w, \chi_i, \iota, A, v_i)` in
$`L^p(\mathbb{R}, H)`, and the extended operator is

{name}`ContinuousLinearMap.coprod` of {name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` ι
AL and {name}`TauCeti.WeakDerivStep.endTailL` w χ ι A hmem,

with $`AL` the class of $`A - w' \cdot \iota`. The end tail, the map
{name}`TauCeti.WeakDerivStep.endTailL` and the index formula below are shared with the case
$`\iota = id` and live in {module}`TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint`. The
results are:

* *the weighted-tail condition* ({name}`TauCeti.memLp_endTail`): if $`A_0 v = 0` and
  $`\exp w \cdot |\chi| \cdot \|A - A_0\|` is bounded by a two-sided exponential
  $`C \exp (-\varepsilon |s|)`, then the end tail of $`v` lies in every $`L^p`. The bound holds when
  $`\|A - A_0\|` decays at a rate $`\kappa` larger than the growth rate $`\delta` of the weight on
  the support of the cutoff ({name}`TauCeti.exp_mul_abs_mul_norm_sub_le`);
* *the weighted conjugation*
  ({forward}`TauCeti.hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add`): a path $`\xi`
  solves the weighted equation
  $`(\iota \circ \xi)' = w' \iota \xi - A \xi - \exp w \cdot (S' + A S)` weakly exactly when
  $`u = \exp (-w) \cdot \xi + S` solves $`(\iota \circ u)' + A u = 0` weakly, for any $`S` with weak
  derivative $`(\iota \circ S)' = S'`;
* *the kernel of the extended operator*
  ({forward}`TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_hasWeakLineDerivOn`): $`(\xi, v)`
  lies in it exactly when $`u = \exp(-w) \cdot \xi + \sum_i \chi_i \cdot v_i` solves
  $`(\iota \circ u)' + A u = 0` weakly. Conversely, every weak solution $`u` whose weighted
  difference $`\exp w \cdot (u - \sum_i \chi_i \cdot v_i)` lies in $`L^p(\mathbb{R}, D)` comes from
  the kernel
  ({forward}`TauCeti.WeakDerivStep.exists_coprod_endTailL_eq_zero_of_hasWeakLineDerivOn`);
* *constant solutions* (in the namespace {name}`TauCeti.WeakDerivStep`,
  {forward (full := TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_of_injective_domainTrajectoryOperator_sub_smul)}`coprod_endTailL_eq_zero_iff_of_injective_domainTrajectoryOperator_sub_smul`):
  for a constant coefficient $`B`, free variables in $`\ker B` at two ends with cutoffs $`\chi 0`
  and $`\chi 1 = 1 - \chi 0`, and a weight beating $`\exp(c(s))` at both ends, the kernel of the
  extended operator consists of the constant solutions $`(0, (v_0, v_0))` as soon as the autonomous
  operator of $`B - c \iota` is injective. A kernel element gives a solution $`u` converging to
  $`v_0` and $`v_1` at the two ends; the rescaling $`\exp(c s) \cdot (u - v_1)` is a
  square-integrable solution for $`B - c \iota`, so it vanishes;
* *the index* ({name}`TauCeti.WeakDerivStep.index_coprod_endTailL`, for any Fredholm operator into
  $`L^p(\mathbb{R}, H)`): when the weighted operator is Fredholm, so is the extended operator
  ({name}`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`), and its index is
  $`\operatorname{index} D_{A - w' \iota} + \sum_i \dim K_i`.

*Paths of shifts.* For $`p = 2`, with $`H` a real Hilbert space and $`D` complete, let $`B` be
symmetric through a compact embedding $`\iota` and let the slope $`w'` of the weight tend at
$`\pm\infty` to values $`c\pm` at which $`B - c\pm \iota` is invertible. Then the weighted operator,
the trajectory operator $`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H) \to L^2(\mathbb{R}, H)` of
the path of shifts $`B - w' \iota`, is Fredholm
({name}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul`, in
{module}`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing`). Its index is the
signed number of eigenvalues of the pencil $`B x = c \iota x` between $`c_-` and $`c_+`
({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`),
so the extended operator has that index plus $`\sum_i \dim K_i`
({forward}`TauCeti.WeakDerivStep.index_coprod_endTailL_sub_smul_eq_finsum_sub_finsum_add`). For a
decay weight below the nonzero spectral gaps of $`B` and the free variables $`\ker B` at both ends,
this is $`\dim \ker B`, the dimension of the family of constant solutions. For a smooth weight with
these slopes and the cutoffs above, the kernel is exactly this family
({forward}`TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul`,
{forward}`TauCeti.WeakDerivStep.finrank_ker_coprod_endTailL_eq_finrank_ker`), so the extended
operator is onto
({forward}`TauCeti.WeakDerivStep.surjective_coprod_endTailL_of_forall_isInvertible_sub_smul`): the
constant solutions are cut out transversally.

## References

* R. B. Lockhart and R. C. McOwen, _Elliptic differential operators on noncompact manifolds_,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) *12* (1985), 409–447 (weighted spaces with asymptotic
  kernel elements adjoined).
* F. Bourgeois, _A Morse–Bott approach to contact homology_, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal Topology

namespace TauCeti

section Conjugation

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}

/-- *The weighted conjugation over a common domain.* Let {lean}`w` be a $`C^1` weight and {lean}`S`
a path in {lean}`D` with $`(\iota \circ S)' = S'` weakly. A path {lean}`ξ` in {lean}`D` solves the
weighted equation $`(\iota \circ \xi)' = w' \iota \xi - A \xi - \exp w \cdot (S' + A S)` weakly
exactly when $`u = \exp (-w) \cdot \xi + S` solves $`(\iota \circ u)' + A u = 0` weakly. This is the
weak counterpart, over a common domain, of
{name}`TauCeti.forall_hasDerivAt_iff_forall_hasDerivAt_exp_neg_smul_add`. -/
theorem hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) {S ξ : ℝ → D} {S' : ℝ → H}
    (hS : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (S s)) S' 1) :
    HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (ξ s))
        (fun s ↦ deriv w s • ι (ξ s) - A s (ξ s) - Real.exp (w s) • (S' s + A s (S s))) 1 ↔
      HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (Real.exp (-w s) • ξ s + S s))
        (fun s ↦ -A s (Real.exp (-w s) • ξ s + S s)) 1 := by
  have hexp (s : ℝ) : Real.exp (-w s) * Real.exp (w s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp' (s : ℝ) : Real.exp (w s) * Real.exp (-w s) = 1 := by
    rw [mul_comm, hexp]
  have hderiv (s : ℝ) : deriv (fun s ↦ -w s) s = -deriv w s := deriv.fun_neg
  -- The Leibniz rule for the factor `exp v` of a `C¹` function `v`, applied with `v = ∓w`.
  have hexp_smul {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {y y' : ℝ → H}
      (h : HasWeakLineDerivOn volume ⊤ y y' 1) :
      HasWeakLineDerivOn volume ⊤ (fun s ↦ Real.exp (v s) • y s)
        (fun s ↦ Real.exp (v s) • (y' s + deriv v s • y s)) 1 := by
    refine (h.contDiffOn_smul_of_ne_zero (ψ := fun s ↦ Real.exp (v s)) hv.exp.contDiffOn
      one_ne_zero).congr_ae_deriv (.of_forall fun s ↦ ?_)
    dsimp only
    rw [fderiv_apply_one_eq_deriv, ((hv.differentiable one_ne_zero s).hasDerivAt.exp).deriv,
      smul_add, smul_smul, mul_comm]
  constructor
  · intro h
    refine ((hexp_smul hw.neg h).add hS).congr_ae (.of_forall fun s ↦ ?_) |>.congr_ae_deriv
      (.of_forall fun s ↦ ?_)
    · simp
    · simp only [Pi.add_apply, hderiv, map_add, map_smul, smul_add, smul_sub, smul_smul, hexp,
        one_smul, neg_smul, mul_comm (Real.exp (-w s)) (deriv w s)]
      module
  · intro h
    refine (hexp_smul hw (h.sub hS)).congr_ae (.of_forall fun s ↦ ?_) |>.congr_ae_deriv
      (.of_forall fun s ↦ ?_)
    · simp [smul_smul, hexp']
    · have hd : Real.exp (w s) * deriv w s * Real.exp (-w s) = deriv w s := by
        rw [mul_right_comm, hexp', one_mul]
      simp only [Pi.sub_apply, map_add, map_smul, add_sub_cancel_right, smul_add, smul_sub,
        smul_neg, smul_smul, hexp', one_smul]
      linear_combination (norm := module) hd • ι (ξ s)

end Conjugation

namespace WeakDerivStep

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {w : ℝ → ℝ} {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] {χ : κ → ℝ → ℝ}
  {K : κ → Submodule ℝ D} [∀ i, FiniteDimensional ℝ (K i)]

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

omit [∀ i, FiniteDimensional ℝ (K i)] in
/-- The cutoff extension $`S = \sum_i \chi_i \cdot v_i` of a family of free variables has weak
derivative $`(\iota \circ S)' = \sum_i \chi_i' \cdot \iota v_i`. -/
private theorem hasWeakLineDerivOn_sum_cutoff (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (∑ i, χ i s • (v i : D)))
      (fun s ↦ ∑ i, deriv (χ i) s • ι (v i)) 1 := by
  simp only [map_sum, map_smul]
  refine HasWeakLineDerivOn.sum _ fun i _ ↦ ?_
  refine ((hasWeakLineDerivOn_const (ι (v i))).contDiffOn_smul_of_ne_zero (hχ i).contDiffOn
    one_ne_zero).congr_ae_deriv (.of_forall fun s ↦ ?_)
  simp

/-- The weak equation of the extended operator. A class $`x \in L^p(\mathbb{R}, D)` satisfies
$`(\iota \circ x)' = -\sum_i` (end tail of $`v_i`) $`- (A - w' \iota) x` weakly exactly when
$`u = \exp(-w) \cdot x + \sum_i \chi_i \cdot v_i` solves $`(\iota \circ u)' + A u = 0` weakly. -/
private theorem hasWeakLineDerivOn_compLpL_iff (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p) (x : Lp D p μ⊤)
    (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤ (ι.compLpL p μ⊤ x)
        (fun s ↦ (-endTailL w χ ι A hmem v) s - AL s (x s)) 1 ↔
      HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D)))
        (fun s ↦ -A s (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D))) 1 := by
  rw [← hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add hw
    (hasWeakLineDerivOn_sum_cutoff hχ v)]
  have hx : ⇑(ι.compLpL p μ⊤ x) =ᵐ[μ⊤] fun s ↦ ι (x s) := ι.coeFn_compLpL x
  have hd : (fun s ↦ (-endTailL w χ ι A hmem v) s - AL s (x s)) =ᵐ[μ⊤]
      fun s ↦ deriv w s • ι (x s) - A s (x s) - Real.exp (w s) •
        (∑ i, deriv (χ i) s • ι (v i) + A s (∑ i, χ i s • (v i : D))) := by
    filter_upwards [Lp.coeFn_neg (endTailL w χ ι A hmem v),
      endTailL_apply_ae hmem v, hAL] with s hneg hE hA
    rw [hneg, Pi.neg_apply, hE, hA, sum_endTail_apply]
    simp only [sub_apply, smul_apply]
    abel
  exact ⟨fun h ↦ (h.congr_ae hx).congr_ae_deriv hd,
    fun h ↦ (h.congr_ae hx.symm).congr_ae_deriv hd.symm⟩

/-- *The kernel of the extended operator.* Let {lean}`AL` be the class of $`A - w' \cdot \iota`, the
trajectory operator on the weighted space conjugated by $`\exp w`. A pair $`(\xi, v)` of a path
$`\xi \in L^p(\mathbb{R}, D) \cap W^{1,p}(\mathbb{R}, H)` and free endpoint variables {lean}`v` lies
in the kernel of the extended operator exactly when
$`u = \exp(-w) \cdot \xi + \sum_i \chi_i \cdot v_i` solves $`(\iota \circ u)' + A u = 0` weakly. -/
theorem coprod_endTailL_eq_zero_iff_hasWeakLineDerivOn (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p)
    (ξ : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤)) (v : Π i, K i) :
    (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem) (ξ, v) = 0 ↔
      HasWeakLineDerivOn volume ⊤
        (fun s ↦ ι (Real.exp (-w s) • prev (ι.compLpL p μ⊤) ξ s + ∑ i, χ i s • (v i : D)))
        (fun s ↦ -A s (Real.exp (-w s) • prev (ι.compLpL p μ⊤) ξ s + ∑ i, χ i s • (v i : D)))
        1 := by
  rw [ContinuousLinearMap.coprod_apply, add_eq_zero_iff_eq_neg,
    familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn,
    hasWeakLineDerivOn_compLpL_iff hw hχ hAL hmem]

/-- *Weak solutions with weighted asymptotics come from the kernel.* Let {lean}`AL` be the class of
$`A - w' \cdot \iota`. If {lean}`u` solves $`(\iota \circ u)' + A u = 0` weakly and its weighted
difference $`\exp w \cdot (u - \sum_i \chi_i \cdot v_i)` from the free endpoint variables {lean}`v`
lies in $`L^p(\mathbb{R}, D)`, then that difference is the value of a path $`\xi` with $`(\xi, v)`
in the kernel of the extended operator. This is the converse of
{name}`TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_hasWeakLineDerivOn`. -/
theorem exists_coprod_endTailL_eq_zero_of_hasWeakLineDerivOn (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) p) {u : ℝ → D}
    (hu : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (u s)) (fun s ↦ -A s (u s)) 1) (v : Π i, K i)
    (hv : MemLp (fun s ↦ Real.exp (w s) • (u s - ∑ i, χ i s • (v i : D))) p μ⊤) :
    ∃ ξ : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤),
      (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι A hmem) (ξ, v) = 0 ∧
        ⇑(prev (ι.compLpL p μ⊤) ξ) =ᵐ[μ⊤]
          fun s ↦ Real.exp (w s) • (u s - ∑ i, χ i s • (v i : D)) := by
  set x := hv.toLp
  -- The weighted difference `x` undoes the change of unknown `u = exp (-w) • x + ∑ i, χ i • v i`.
  have hu' : (fun s ↦ u s) =ᵐ[μ⊤] fun s ↦ Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D) := by
    filter_upwards [hv.coeFn_toLp] with s hs
    rw [hs, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_add_cancel]
  have hux : HasWeakLineDerivOn volume ⊤
      (fun s ↦ ι (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D)))
      (fun s ↦ -A s (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D))) 1 := by
    refine (hu.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hu'] with s hs
      rw [hs]
    · filter_upwards [hu'] with s hs
      rw [hs]
  obtain ⟨ξ, hξ, hDξ⟩ := exists_prev_eq_and_familyDomainTrajectoryOperator_eq_of_hasWeakLineDerivOn
    ι AL ((hasWeakLineDerivOn_compLpL_iff hw hχ hAL hmem x v).2 hux)
  refine ⟨ξ, ?_, hξ ▸ hv.coeFn_toLp⟩
  rw [ContinuousLinearMap.coprod_apply, hDξ, neg_add_cancel]

/-- *Exponentially decaying solutions of an injective shifted equation vanish.* If {lean}`u` solves
$`(\iota \circ u)' + B u = 0` weakly, its rescaling $`\exp(c(s)) \cdot u` lies in
$`L^p(\mathbb{R}, D)`, and the autonomous operator $`v \mapsto (\iota \circ v)' + (B - c \iota) v`
is injective, then $`u = 0` almost everywhere: the rescaling solves the equation of $`B - c \iota`.
-/
theorem ae_eq_zero_of_hasWeakLineDerivOn_of_memLp_exp_mul_smul {B : D →L[ℝ] H} {c : ℝ}
    (hinj : Function.Injective
      (domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := p) ι (B - c • ι)))
    {u : ℝ → D} (hu : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (u s)) (fun s ↦ -B (u s)) 1)
    (hmem : MemLp (fun s ↦ Real.exp (c * s) • u s) p μ⊤) : u =ᵐ[μ⊤] 0 := by
  set y : Lp D p μ⊤ := hmem.toLp with hy
  have hexp (s : ℝ) : Real.exp (-(c * s)) • Real.exp (c * s) • u s = u s := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have h0 : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι ((fun _ : ℝ ↦ (0 : D)) s))
      (fun _ ↦ (0 : H)) 1 := by
    simpa using hasWeakLineDerivOn_const (μ := volume) (Ω := ⊤) (v := (1 : ℝ)) (0 : H)
  -- The rescaling solves `(ι ∘ y)' = c ι y - B y`, by the weighted conjugation with weight `c s`.
  have hlin : ContDiff ℝ 1 fun s : ℝ ↦ c * s := contDiff_const.mul contDiff_id
  have key := (hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add (A := fun _ ↦ B)
    hlin h0 (ξ := fun s ↦ Real.exp (c * s) • u s)).2 <|
      (hu.congr_ae (.of_forall fun s ↦ by simp only [hexp, add_zero])).congr_ae_deriv
        (.of_forall fun s ↦ by simp only [hexp, add_zero])
  have hy' : HasWeakLineDerivOn volume ⊤ (ι.compLpL p μ⊤ y)
      (fun s ↦ (0 : Lp H p μ⊤) s - (B - c • ι) (y s)) 1 := by
    refine (key.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hmem.coeFn_toLp, ι.coeFn_compLpL y] with s hs hs'
      rw [hs', hy, hs]
    · filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero H p μ⊤] with s hs h0
      rw [hy, hs, h0, deriv_const_mul_field', deriv_id'']
      simp only [mul_one, map_zero, smul_zero, add_zero, Pi.zero_apply, zero_sub,
        sub_apply, smul_apply, map_smul]
      module
  obtain ⟨v, hvy, hDv⟩ :=
    exists_prev_eq_and_domainTrajectoryOperator_eq_of_hasWeakLineDerivOn ι (B - c • ι) hy'
  have hv0 : v = 0 := hinj (by rw [hDv, map_zero])
  have hy0 : y = 0 := by rw [← hvy, hv0, prev_zero]
  filter_upwards [hmem.coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.1 hy0] with s hs h0
  rw [hy, hs, Pi.zero_apply, smul_eq_zero] at h0
  exact h0.resolve_left (Real.exp_pos _).ne'

/-- *The kernel of the extended operator of a constant coefficient.* Let {lean}`B` be a constant
coefficient and adjoin free endpoint variables {lean}`K 0` and $`K 1 \subseteq \ker B` through
cutoffs {lean}`χ 0` and {lean}`χ 1 = 1 - χ 0`. Suppose that the weight $`\exp w` grows at both ends
faster than $`\exp(c(s))`, in the sense that $`c s - w(s)` is bounded above, that
$`\exp(c(s), \chi, 0)` lies in $`L^p` while $`\exp(w(s), \chi, 0)` does not, as for a cutoff
{lean}`χ 0` equal to $`1` near $`-\infty` and $`0` near $`+\infty`, a decay weight of slopes
$`-\delta` and $`\delta` and $`0 < c < \delta`, and that the autonomous operator
$`u \mapsto (\iota \circ u)' + (B - c \iota) u` is injective. Then the kernel of the extended
operator consists exactly of the constant solutions: $`(\xi, v)` lies in it exactly when $`\xi = 0`
and $`v_0 = v_1`. -/
theorem coprod_endTailL_eq_zero_iff_of_injective_domainTrajectoryOperator_sub_smul
    {B : D →L[ℝ] H} {χ : Fin 2 → ℝ → ℝ} {K : Fin 2 → Submodule ℝ D}
    [∀ i, FiniteDimensional ℝ (K i)] (hw : ContDiff ℝ 1 w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hsum : ∀ s, χ 0 s + χ 1 s = 1) (hK : K 1 ≤ B.ker) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ B - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι (fun _ ↦ B) v) p) {c : ℝ}
    (hinj : Function.Injective
      (domainTrajectoryOperator (mu := volume) (Omega := ⊤) (p := p) ι (B - c • ι)))
    (hbdd : ∃ M, ∀ s, c * s - w s ≤ M) (hχc : MemLp (fun s ↦ Real.exp (c * s) * χ 0 s) p)
    (hχw : ¬MemLp (fun s ↦ Real.exp (w s) * χ 0 s) p)
    (ξ : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤)) (v : Π i, K i) :
    (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι (fun _ ↦ B) hmem) (ξ, v) = 0 ↔
      ξ = 0 ∧ (v 0 : D) = v 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hv⟩ ↦ ?_⟩
  swap
  · -- The constant solutions lie in the kernel.
    rw [hξ, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
    refine endTailL_eq_zero_of_sum_eq_one hmem (fun i ↦ (hχ i).differentiable one_ne_zero)
      (fun s ↦ by rw [Fin.sum_univ_two, hsum]) (hK (v 1).property) fun i ↦ ?_
    fin_cases i
    · exact hv
    · rfl
  -- A kernel element gives the solution `u = exp (-w) • x + χ 0 • v 0 + χ 1 • v 1`, and since
  -- `B (v 1) = 0`, also `Y = u - v 1 = exp (-w) • x + χ 0 • d` with `d = v 0 - v 1`.
  rw [coprod_endTailL_eq_zero_iff_hasWeakLineDerivOn hw hχ hAL hmem] at h
  set x := prev (ι.compLpL p μ⊤) ξ
  set d : D := (v 0 : D) - v 1
  have hu (s : ℝ) : Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D) =
      (Real.exp (-w s) • x s + χ 0 s • d) + (v 1 : D) := by
    rw [Fin.sum_univ_two, eq_sub_of_add_eq' (hsum s)]
    simp only [d, smul_sub, sub_smul, one_smul]
    abel
  have hY : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (Real.exp (-w s) • x s + χ 0 s • d))
      (fun s ↦ -B (Real.exp (-w s) • x s + χ 0 s • d)) 1 := by
    refine (h.sub (hasWeakLineDerivOn_const (ι (v 1)))).congr_ae (.of_forall fun s ↦ ?_)
      |>.congr_ae_deriv (.of_forall fun s ↦ ?_)
    · simp only [Pi.sub_apply, hu, map_add, add_sub_cancel_right]
    · have hBv : B (v 1) = 0 := hK (v 1).property
      simp only [Pi.sub_apply, hu, map_add, hBv, add_zero, sub_zero]
  -- The rescaling `exp (c s) • Y` lies in `Lᵖ(ℝ, D)`, so `Y` vanishes.
  have hmemζ := memLp_exp_mul_smul_exp_neg_smul_add_smul hw.continuous hbdd (hχc.restrict _)
    (Lp.memLp x) d
  have hY0 := ae_eq_zero_of_hasWeakLineDerivOn_of_memLp_exp_mul_smul hinj hY hmemζ
  -- So `x = -(exp w • χ 0) • d` almost everywhere, which forces `d = 0` and then `x = 0`.
  have hx : ∀ᵐ s ∂μ⊤, x s = -(Real.exp (w s) * χ 0 s) • d := by
    filter_upwards [hY0] with s h0
    have h1 := congrArg (Real.exp (w s) • ·) h0
    simp only [Pi.zero_apply, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul, smul_zero] at h1
    rw [neg_smul, eq_neg_iff_add_eq_zero, h1]
  have hd : d = 0 := by
    by_contra hd
    refine hχw ((memLp_smul_const_iff hd).1 ?_)
    rw [← Measure.restrict_univ (μ := volume), ← Opens.coe_top]
    exact (Lp.memLp x).neg.ae_eq (by filter_upwards [hx] with s hs; simp [hs])
  refine ⟨prev_injective _ ?_, sub_eq_zero.1 hd⟩
  rw [prev_zero]
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [hx] with s hs
  rw [hs, hd, smul_zero, Pi.zero_apply]

section PathOfShifts

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι B : D →L[ℝ] H}
  {lam : ℝ → ℝ} {cbot ctop : ℝ}

open scoped InnerProductSpace

/-- *The index of the extended operator of a path of shifts.* Let {lean}`H` be a real Hilbert space,
$`\iota : D \to H` compact and {lean}`B` symmetric through {lean}`ι`, and let $`\lambda` be a
continuous function with limits $`c_-` at $`-\infty` and $`c_+` at $`\infty`, at which the shifts
$`B - c_- \cdot \iota` and $`B - c_+ \cdot \iota` are invertible; for $`\lambda = w'` the operator
$`u \mapsto (\iota \circ u)' + (B - \lambda(s) \cdot \iota) u` from
$`L^2(\mathbb{R}, D) \cap W^{1,2}(\mathbb{R}, H)` to $`L^2(\mathbb{R}, H)` is the trajectory
operator of {lean}`B` on the spaces weighted by $`\exp w`, for $`p = 2`. Adjoining free endpoint
variables $`K_i` gives an operator of index the number of eigenvalues of the pencil
$`B x = c \cdot \iota x` in $`(c_+, c_-)`, minus the number in $`(c_-, c_+)`, plus
$`\sum_i \dim K_i`. For a weight with slopes $`c_- < 0 < c_+` below the nonzero spectral gaps of
{lean}`B` and the free variables $`\ker B` at both ends, this is
$`-\dim \ker B + 2 \dim \ker B = \dim \ker B`, the dimension of the family of constant solutions. -/
theorem index_coprod_endTailL_sub_smul_eq_finsum_sub_finsum_add (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    {AL : Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : AL =ᵐ[μ⊤] fun s ↦ B - lam s • ι) {w : ℝ → ℝ}
    {A : ℝ → D →L[ℝ] H} {κ : Type*} [Fintype κ] {χ : κ → ℝ → ℝ} {K : κ → Submodule ℝ D}
    [∀ i, FiniteDimensional ℝ (K i)]
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) ι A v) 2) :
    ((familyDomainTrajectoryOperator (p := 2) ι AL).coprod (endTailL w χ ι A hmem)).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (Module.finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (Module.finrank ℝ (B - c • ι).ker : ℤ) +
          ∑ i, (Module.finrank ℝ (K i) : ℤ) := by
  rw [index_coprod_endTailL (isFredholm_familyDomainTrajectoryOperator_sub_smul hι hSymm
    hlam hbot htop hBbot hBtop hAL) hmem,
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      hBbot hBtop AL hAL]


section DegenerateEnd

variable {δ : ℝ} (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hδ : 0 < δ)
  (hgap : ∀ c ∈ Icc (-δ) δ, c ≠ 0 → (B - c • ι).IsInvertible) {w : ℝ → ℝ}
  (hw : ContDiff ℝ 1 w) (hbot : Tendsto (deriv w) atBot (𝓝 (-δ)))
  (htop : Tendsto (deriv w) atTop (𝓝 δ)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
  (hAL : AL =ᵐ[μ⊤] fun s ↦ B - deriv w s • ι) {χ : Fin 2 → ℝ → ℝ} (hχ : ∀ i, ContDiff ℝ 1 (χ i))
  (hsum : ∀ s, χ 0 s + χ 1 s = 1) (hχbot : ∀ᶠ s in atBot, χ 0 s = 1)
  (hχtop : ∀ᶠ s in atTop, χ 0 s = 0) [FiniteDimensional ℝ B.ker]
  (hmem : ∀ i, ∀ v ∈ B.ker, MemLp (endTail w (χ i) ι (fun _ ↦ B) v) 2)
include hSymm hδ hgap hw hbot htop hAL hχ hsum hχbot hχtop

/-- *The kernel at a degenerate end consists of the constant solutions.* Let {lean}`H` be a real
Hilbert space and {lean}`B` symmetric through {lean}`ι`, with a kernel, and let $`\delta > 0` lie
below the nonzero eigenvalues of the pencil $`B x = c \cdot \iota x`: every shift
$`B - c \cdot \iota` with $`0 < |c| \le \delta` is invertible. Give the line a decay weight
$`\exp w` with slopes $`-\delta` at $`-\infty` and {lean}`δ` at $`\infty`, and adjoin the free
variables $`\ker B` at the two ends, through a cutoff {lean}`χ 0` equal to $`1` near $`-\infty` and
$`0` near $`+\infty` and its complement {lean}`χ 1 = 1 - χ 0`. Then $`(\xi, v)` lies in the kernel
of the extended operator exactly when $`\xi = 0` and {lean}`v 0 = v 1`: the kernel is the family of
constant solutions $`u = v 0 \in \ker B`. -/
theorem coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul
    (ξ : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ⊤)) (v : Fin 2 → B.ker) :
    (familyDomainTrajectoryOperator ι AL).coprod (endTailL w χ ι (fun _ ↦ B) hmem) (ξ, v) = 0 ↔
      ξ = 0 ∧ v 0 = v 1 := by
  have hc : (B - (δ / 2) • ι).IsInvertible :=
    hgap _ ⟨by linarith, by linarith⟩ (half_pos hδ).ne'
  have hSymm' (x y : D) : ⟪(B - (δ / 2) • ι) x, ι y⟫_ℝ = ⟪ι x, (B - (δ / 2) • ι) y⟫_ℝ := by
    simp only [sub_apply, smul_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hSymm x y]
  -- At `c = δ / 2` the autonomous operator of `B - c • ι` is bijective, the weight grows faster
  -- than `exp (c s)` at both ends, and it is bounded below.
  have hd (s : ℝ) : HasDerivAt w (deriv w s) s := (hw.differentiable one_ne_zero s).hasDerivAt
  obtain ⟨M, hM⟩ := exists_forall_mul_sub_le_of_tendsto_deriv hw.continuous (.of_forall hd)
    (.of_forall hd) hbot htop (c := δ / 2) (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := exists_forall_mul_sub_le_of_tendsto_deriv hw.continuous (.of_forall hd)
    (.of_forall hd) hbot htop (c := 0) (by linarith) hδ
  rw [coprod_endTailL_eq_zero_iff_of_injective_domainTrajectoryOperator_sub_smul hw hχ hsum
    le_rfl hAL hmem (bijective_domainTrajectoryOperator hSymm' hc).1 ⟨M, hM⟩
    (memLp_exp_mul_mul_of_eventually_eq (half_pos hδ) (hχ 0).continuous hχbot hχtop 2
      two_ne_zero)
    (not_memLp_exp_mul_of_eventually_eq_one two_ne_zero ENNReal.ofNat_ne_top (m := -m)
      (.of_forall fun s ↦ by linarith [hm s]) hχbot)]
  exact Iff.rfl.and Subtype.ext_iff.symm

/-- *The kernel at a degenerate end has the dimension of $`\ker B`.* Under the hypotheses of
{name}`TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul`, the
kernel of the extended operator is the image of the injective map $`v_0 \mapsto (0, (v_0, v_0))`
from $`\ker B`, the family of constant solutions. -/
theorem finrank_ker_coprod_endTailL_eq_finrank_ker :
    Module.finrank ℝ ((familyDomainTrajectoryOperator (p := 2) ι AL).coprod
      (endTailL w χ ι (fun _ ↦ B) hmem)).ker = Module.finrank ℝ B.ker := by
  -- The constant solutions `v₀ ↦ (0, (v₀, v₀))`.
  let L : B.ker →ₗ[ℝ] WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ⊤) × (Fin 2 → B.ker) :=
    LinearMap.prod 0 (LinearMap.pi fun _ ↦ LinearMap.id)
  have hLapply (v₀ : B.ker) : L v₀ = (0, fun _ ↦ v₀) := by
    ext i
    · simp [L]
    · simp [L, LinearMap.pi_apply]
  have hL : Function.Injective L := fun v v' h ↦ by
    simpa only [hLapply, Prod.mk.injEq, true_and, funext_iff, forall_const] using h
  have hker : ((familyDomainTrajectoryOperator (p := 2) ι AL).coprod
      (endTailL w χ ι (fun _ ↦ B) hmem)).ker = LinearMap.range L := by
    ext ⟨ξ, v⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul hSymm hδ hgap hw hbot htop hAL hχ
        hsum hχbot hχtop hmem]
    refine ⟨fun ⟨hξ, hv⟩ ↦ ⟨v 0, ?_⟩, fun ⟨v₀, h⟩ ↦ ?_⟩
    · rw [hLapply]
      refine Prod.ext hξ.symm (funext fun i ↦ ?_)
      fin_cases i
      · rfl
      · exact hv
    · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 ((hLapply v₀).symm.trans h)
      exact ⟨h1.symm, by rw [← h2]⟩
  rw [hker, LinearMap.finrank_range_of_inj hL]

/-- *The extended operator at a degenerate end is onto.* Under the hypotheses of
{name}`TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul`, with
{lean}`ι` compact, the extended operator is onto: the constant solutions are cut out transversally.
Its index $`-\dim \ker B + 2 \dim \ker B` is the dimension of its kernel. -/
theorem surjective_coprod_endTailL_of_forall_isInvertible_sub_smul (hι : IsCompactOperator ι) :
    Function.Surjective ((familyDomainTrajectoryOperator (p := 2) ι AL).coprod
      (endTailL w χ ι (fun _ ↦ B) hmem)) := by
  have hlam := hw.continuous_deriv le_rfl
  have hT := isFredholm_familyDomainTrajectoryOperator_sub_smul hι hSymm hlam hbot htop
    (hgap _ (left_mem_Icc.2 (neg_le_self hδ.le)) (neg_ne_zero.2 hδ.ne'))
    (hgap _ (right_mem_Icc.2 (neg_le_self hδ.le)) hδ.ne') hAL
  have := (hT.coprod_of_finiteDimensional (endTailL w χ ι (fun _ ↦ B) hmem)).finite_coker
  refine ContinuousLinearMap.surjective_of_index_eq_finrank_ker _ ?_
  rw [finrank_ker_coprod_endTailL_eq_finrank_ker hSymm hδ hgap hw hbot htop hAL hχ hsum hχbot
      hχtop hmem, index_coprod_endTailL hT hmem,
    index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank hι hSymm hlam hbot htop
      ⟨neg_lt_zero.2 hδ, hδ⟩ hgap AL hAL, zero_smul, sub_zero, Fin.sum_univ_two]
  ring

end DegenerateEnd

end PathOfShifts

end WeakDerivStep

end TauCeti
