/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Algebra.Module.ZLattice.Summable
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta series of a lattice

For a $`\mathbb{Z}`-submodule $`L` of a real normed space $`E` and $`\tau` in the upper half-plane
$`\mathbb{H}`, the _theta series_ of $`L` is

$`\Theta_L(\tau) = \sum_{v \in L} \exp(\pi i \|v\|^2 \tau)`,

and for $`\gamma : E` the theta series of the translate $`\gamma + L` is

$`\theta_{\gamma+L}(\tau) = \sum_{v \in L} \exp(\pi i \|\gamma + v\|^2 \tau)`.

In the applications $`E` is a real inner product space, so that $`\|v\|^2` is the positive definite
quadratic form of the inner product; the definitions and the results here use only the norm. The
exponent is $`\pi i \|v\|^2 \tau` rather than $`2 \pi i \|v\|^2 \tau`: for an even lattice the
$`q`-expansion in $`q = \exp(2 \pi i \tau)` is then indexed by the half-norms $`\|v\|^2 / 2`. In
rank one, for $`L = \mathbb{Z} \subseteq \mathbb{R}`, $`\Theta_L` is the Jacobi theta function
{name (scope := "Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable")}`jacobiTheta`. When
$`\gamma` lies in the dual lattice, $`\theta_{\gamma+L}` is the coset theta series of the coset
$`\gamma + L`.

This file defines both series and proves that they converge and are holomorphic, for a discrete
subgroup $`L` (of any rank, not necessarily full) of a finite-dimensional real normed space. The
term of index $`v` has norm $`\exp(-\pi \|\gamma + v\|^2 \operatorname{im} \tau)`, so on every
half-plane {forward_lean (ns := Complex)}`{τ | y ≤ im τ}`, $`0 < y`, the terms are dominated by the
summable Gaussian $`\exp(-\pi y \|\gamma + v\|^2)` of
{name}`ZLattice.summable_exp_neg_mul_norm_add_sq`. Hence the series converge uniformly on these
half-planes and locally uniformly on $`\mathbb{H}`, and are holomorphic, both as functions of
$`z : \mathbb{C}` on {forward_lean (ns := Complex)}`{z | 0 < im z}` and in the manifold sense on
$`\mathbb{H}`, which is what a bundled modular form requires.

The series $`\theta_{\gamma+L}` depends only on the class of $`\gamma` modulo $`L`, and
$`\theta_{-\gamma+L} = \theta_{\gamma+L}`. For a subgroup $`M \le L`, splitting $`L` into the
classes of $`L` modulo $`M` writes $`\theta_{\gamma+L}` as the sum of the series
$`\theta_{\gamma+y+M}` over those classes, and in particular $`\Theta_L` as the sum of the
$`\theta_{y+M}`.

## Main definitions

* {forward}`ZLattice.thetaSeries` $`L`: the theta series $`\Theta_L : \mathbb{H} \to \mathbb{C}`.
* {forward}`ZLattice.thetaCoset` $`L` $`\gamma`: the theta series
  $`\theta_{\gamma+L} : \mathbb{H} \to \mathbb{C}` of the translate $`\gamma + L`.

## Main statements

* {forward}`Complex.norm_exp_pi_mul_I_mul_ofReal_mul`: $`\|\exp (\pi i t z)\| = \exp (-\pi t im z)`
  for real $`t`, so the term of index $`v` has norm
  $`\exp(-\pi \|\gamma + v\|^2 \operatorname{im} \tau)`.
* {forward}`ZLattice.thetaCoset_eq_zero_of_not_discreteTopology`,
  {forward}`ZLattice.thetaSeries_eq_zero_of_not_discreteTopology`: for a non-discrete subgroup $`L`,
  both $`\theta_{\gamma+L}` and $`\Theta_L` vanish identically.
* {forward}`ZLattice.thetaSeries_bot`, {forward}`ZLattice.thetaSeries_of_subsingleton`: the theta
  series of the zero lattice, and of every lattice in the zero space, is $`1`.
* {forward}`ZLattice.thetaCoset_eq_of_sub_mem`, {forward}`ZLattice.thetaCoset_neg`:
  $`\theta_{\gamma+L}` depends only on $`\gamma` modulo $`L`, and
  $`\theta_{-\gamma+L} = \theta_{\gamma+L}`.
* {forward}`ZLattice.summable_norm_thetaCoset`, {forward}`ZLattice.summable_thetaCoset`: the series
  converge absolutely at every $`\tau : \mathbb{H}`.
* {forward}`ZLattice.hasSum_thetaCoset_add_out`, {forward}`ZLattice.hasSum_thetaCoset_out`: for
  $`M \le L`, $`\theta_{\gamma+L}` is the sum of the $`\theta_{\gamma+y+M}`, and $`\Theta_L` the sum
  of the $`\theta_{y+M}`, over the classes $`y` of $`L` modulo $`M`.
* {forward}`ZLattice.hasSumUniformlyOn_thetaCoset`: uniform convergence on
  {forward_lean (ns := Complex)}`{τ | y ≤ im τ}` for $`0 < y`.
* {forward}`ZLattice.hasSumLocallyUniformly_thetaCoset`: locally uniform convergence on
  $`\mathbb{H}`.
* {forward}`ZLattice.differentiableOn_thetaCoset`, {forward}`ZLattice.mdifferentiable_thetaCoset`:
  holomorphy.

Each statement about {forward (full := ZLattice.thetaCoset)}`thetaCoset` has a
{forward (full := ZLattice.thetaSeries)}`thetaSeries` counterpart, obtained from
{forward}`ZLattice.thetaCoset_zero` :
{forward_lean (ns := ZLattice)}`thetaCoset L 0 = thetaSeries L`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* W. Ebeling, _Lattices and Codes_, Ch. 2.
-/

public section

open Complex Filter
open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos mdifferentiable_iff)
open scoped Real Manifold UpperHalfPlane

namespace Complex

/-- For real {lean}`t`, $`\|\exp (\pi i t z)\| = \exp (-\pi t im z)`; with $`t = \|\gamma + v\|^2`
this is the norm of the term of index $`v` of a theta series. -/
theorem norm_exp_pi_mul_I_mul_ofReal_mul (t : ℝ) (z : ℂ) :
    ‖cexp (π * I * t * z)‖ = Real.exp (-(π * t) * z.im) := by
  simp [Complex.norm_exp]

/-- For $`0 \le t`, on the half-plane {lean}`{z | y ≤ im z}` the function $`\exp(\pi(i, t, z))` is
bounded in norm by $`\exp(-\pi(y, t))`; this dominates the terms of a theta series by a Gaussian. -/
theorem norm_exp_pi_mul_I_mul_ofReal_mul_le {t y : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : y ≤ z.im) :
    ‖cexp (π * I * t * z)‖ ≤ Real.exp (-(π * y) * t) := by
  rw [norm_exp_pi_mul_I_mul_ofReal_mul, Real.exp_le_exp]
  have : 0 ≤ π * t := by positivity
  nlinarith

end Complex

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E]

/-- The theta series $`\Theta_L(\tau) = \sum_{v \in L} \exp(\pi i \|v\|^2 \tau)` of
{lean}`L : Submodule ℤ E`. It converges on $`\mathbb{H}` when {lean}`L` is discrete and {lean}`E` is
finite-dimensional ({forward}`ZLattice.summable_thetaSeries`). -/
noncomputable def thetaSeries (L : Submodule ℤ E) (τ : ℍ) : ℂ :=
  ∑' v : L, cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ)

/-- The theta series $`\theta_{\gamma+L}(\tau) = \sum_{v \in L} \exp(\pi i \|\gamma + v\|^2 \tau)`
of the translate $`\gamma + L` of {lean}`L : Submodule ℤ E`. For {lean}`γ` in the dual lattice this
is the coset theta series of the coset $`\gamma + L`. -/
noncomputable def thetaCoset (L : Submodule ℤ E) (γ : E) (τ : ℍ) : ℂ :=
  ∑' v : L, cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ)

variable (L : Submodule ℤ E)

/-- The value of the theta series at {lean}`τ`:
$`\Theta_L(\tau) = \sum_{v \in L} \exp(\pi i \|v\|^2 \tau)`. -/
theorem thetaSeries_apply (τ : ℍ) :
    thetaSeries L τ = ∑' v : L, cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ) :=
  (rfl)

/-- The value of the theta series of the translate $`\gamma + L` at {lean}`τ`:
$`\theta_{\gamma+L}(\tau) = \sum_{v \in L} \exp(\pi i \|\gamma + v\|^2 \tau)`. -/
theorem thetaCoset_apply (γ : E) (τ : ℍ) :
    thetaCoset L γ τ = ∑' v : L, cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ) :=
  (rfl)

/-- If the Gaussian $`\exp(-\pi y \|\gamma + v\|^2)` is summable over $`v \in L` for no height
$`y > 0`, then the series defining $`\theta_{\gamma+L}(\tau)` is not summable for any $`\tau`, so
$`\theta_{\gamma+L}` is identically $`0` (the value of a {name}`tsum` that is not summable). -/
theorem thetaCoset_eq_zero_of_forall_not_summable (γ : E)
    (h : ∀ y : ℝ, 0 < y → ¬ Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) :
    thetaCoset L γ = 0 :=
  funext fun τ => by
    rw [thetaCoset_apply, Pi.zero_apply]
    refine tsum_eq_zero_of_not_summable fun hs => h τ.im τ.im_pos <| hs.norm.congr fun v => ?_
    rw [norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
    congr 1
    ring

/-- The theta series of the translate $`0 + L` is the theta series of {lean}`L`. -/
@[simp]
theorem thetaCoset_zero : thetaCoset L 0 = thetaSeries L := by
  ext τ
  simp [thetaCoset_apply, thetaSeries_apply]

/-- If {lean}`L` is not discrete, the theta series of every translate $`\gamma + L` is identically
$`0`, since no Gaussian $`\exp(-\pi y \|\gamma + v\|^2)` ($`y > 0`) is summable over {lean}`L`. -/
@[simp]
theorem thetaCoset_eq_zero_of_not_discreteTopology (hL : ¬ DiscreteTopology L) (γ : E) :
    thetaCoset L γ = 0 :=
  thetaCoset_eq_zero_of_forall_not_summable L γ fun _ _ hs =>
    hL (discreteTopology_of_summable_exp_neg_mul_norm_add_sq L γ hs)

/-- If {lean}`L` is not discrete, the theta series of {lean}`L` is identically $`0`. -/
@[simp]
theorem thetaSeries_eq_zero_of_not_discreteTopology (hL : ¬ DiscreteTopology L) :
    thetaSeries L = 0 := by
  simpa using thetaCoset_eq_zero_of_not_discreteTopology L hL 0

/-- Translating {lean}`γ` by a vector of {lean}`L` does not change the theta series of the translate
$`\gamma + L`: the series is reindexed by $`v \mapsto w + v`. -/
theorem thetaCoset_add_mem (γ : E) {w : E} (hw : w ∈ L) :
    thetaCoset L (γ + w) = thetaCoset L γ := by
  ext τ
  simp only [thetaCoset_apply, add_assoc]
  exact (Equiv.addLeft (⟨w, hw⟩ : L)).tsum_eq
    fun v : L => cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ)

/-- The theta series of the translate $`\gamma + L` depends only on the class of {lean}`γ` modulo
{lean}`L`. -/
theorem thetaCoset_eq_of_sub_mem {γ δ : E} (h : γ - δ ∈ L) : thetaCoset L γ = thetaCoset L δ := by
  rw [← thetaCoset_add_mem L δ h, add_sub_cancel]

/-- For $`\gamma \in L` the translate $`\gamma + L` is {lean}`L` itself, with the same theta series.
-/
theorem thetaCoset_of_mem {γ : E} (hγ : γ ∈ L) : thetaCoset L γ = thetaSeries L := by
  rw [← thetaCoset_zero, thetaCoset_eq_of_sub_mem L (δ := 0) (by simpa using hγ)]

/-- The theta series of the translates $`-\gamma + L` and $`\gamma + L` agree: the series is
reindexed by $`v \mapsto -v`. -/
@[simp]
theorem thetaCoset_neg (γ : E) : thetaCoset L (-γ) = thetaCoset L γ := by
  ext τ
  rw [thetaCoset_apply, thetaCoset_apply,
    ← (Equiv.neg L).tsum_eq fun v : L => cexp (π * I * (‖-γ + (v : E)‖ ^ 2 : ℝ) * τ)]
  refine tsum_congr fun v => ?_
  rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, norm_neg]

/-- The translate $`\gamma + 0` of the zero lattice is the single vector {lean}`γ`, so its theta
series is the single term $`\exp(\pi i \|\gamma\|^2 \tau)`. -/
@[simp]
theorem thetaCoset_bot (γ : E) (τ : ℍ) :
    thetaCoset (⊥ : Submodule ℤ E) γ τ = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * τ) := by
  rw [thetaCoset_apply, tsum_eq_single 0 fun v hv ↦ (hv (Subsingleton.elim v 0)).elim]
  simp

/-- The theta series of the zero lattice is the constant function $`1`. -/
@[simp]
theorem thetaSeries_bot : thetaSeries (⊥ : Submodule ℤ E) = 1 := by
  ext τ
  simp [← thetaCoset_zero]

/-- Every lattice in the zero space has theta series $`1`, being the zero lattice. -/
@[simp]
theorem thetaSeries_of_subsingleton [Subsingleton E] (L : Submodule ℤ E) : thetaSeries L = 1 :=
  Subsingleton.elim (⊥ : Submodule ℤ E) L ▸ thetaSeries_bot

/-- The sum of the terms of $`\theta_{\gamma+L}` over the fiber of the quotient map $`L \to L / M`
is the theta series of the translate of {lean}`M` by {lean}`γ` plus a representative of that class.
-/
theorem tsum_thetaCosetTerm_fiber {M : Submodule ℤ E} (hML : M ≤ L) (γ : E)
    (y : L ⧸ M.submoduleOf L) (τ : ℍ) :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set L),
      cexp (π * I * (‖γ + ((b : L) : E)‖ ^ 2 : ℝ) * τ) =
        thetaCoset M (γ + (Quotient.out y : L)) τ := by
  -- The fiber is identified with the kernel `M.submoduleOf L`, and then with `M`.
  let f := (M.submoduleOf L).mkQ.toAddMonoidHom
  have hker (x : L) : x ∈ M.submoduleOf L ↔ x ∈ f.ker := by simp [f]
  have hset : f ⁻¹' {f (Quotient.out y)} = Submodule.Quotient.mk ⁻¹' {y} := by ext; simp [f]
  let e : M ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set L) :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans (Equiv.subtypeEquivRight hker)).trans
      ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq hset))
  -- `e v = out y + v`, by `AddMonoidHom.fiberEquivKer_symm_apply` and the definition of the
  -- inverse of `Submodule.submoduleOfEquivOfLe`.
  have he (v : M) : ((e v : L) : E) = ((Quotient.out y : L) : E) + v := by
    have hv : (((Submodule.submoduleOfEquivOfLe hML).symm v : L) : E) = v := rfl
    simp [e, AddMonoidHom.fiberEquivKer_symm_apply, hv]
  rw [thetaCoset_apply, ← e.tsum_eq]
  exact tsum_congr fun v => by rw [he, add_assoc]

/-- The sum of theta terms over the fiber of the quotient map $`L \to L / M` is the theta
series of the translate of {lean}`M` by a representative of that class. -/
theorem tsum_thetaTerm_fiber {M : Submodule ℤ E} (hML : M ≤ L)
    (y : L ⧸ M.submoduleOf L) (τ : ℍ) :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set L),
      cexp (π * I * (‖((b : L) : E)‖ ^ 2 : ℝ) * τ) =
        thetaCoset M (Quotient.out y : L) τ := by
  simpa using tsum_thetaCosetTerm_fiber L hML 0 y τ

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The theta series of a translate of a discrete subgroup converges absolutely at every point of
the upper half-plane: the norms $`\exp(-\pi \|\gamma + v\|^2 \operatorname{im} \tau)` of its terms
are summable. -/
theorem summable_norm_thetaCoset (γ : E) (τ : ℍ) :
    Summable fun v : L => ‖cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ)‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) le_rfl)
    (summable_exp_neg_mul_norm_add_sq L (c := π * τ.im) (by positivity) γ)

/-- The theta series of a translate of a discrete subgroup converges at every point of
the upper half-plane. -/
theorem summable_thetaCoset (γ : E) (τ : ℍ) :
    Summable fun v : L => cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ) :=
  (summable_norm_thetaCoset L γ τ).of_norm

/-- The theta series of a discrete subgroup converges at every point of the upper
half-plane. -/
theorem summable_thetaSeries (τ : ℍ) :
    Summable fun v : L => cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ) := by
  simpa using summable_thetaCoset L 0 τ

/-- *Splitting the theta series of a translate into cosets.* For $`M \le L` and $`\gamma : E`, the
theta series of $`\gamma + L` is the sum of the theta series of the translates $`\gamma + y + M`
over the classes $`y` of {lean}`L` modulo {lean}`M`, each class represented by {name}`Quotient.out`
(by {name}`thetaCoset_eq_of_sub_mem` the representative does not matter). The sum is finite when
{lean}`M` has finite index in {lean}`L`. -/
theorem hasSum_thetaCoset_add_out {M : Submodule ℤ E} (hML : M ≤ L) (γ : E) (τ : ℍ) :
    HasSum (fun y : L ⧸ M.submoduleOf L => thetaCoset M (γ + ((Quotient.out y : L) : E)) τ)
      (thetaCoset L γ τ) := by
  rw [← funext (fun y ↦ tsum_thetaCosetTerm_fiber L hML γ y τ), thetaCoset_apply]
  exact (summable_thetaCoset L γ τ).hasSum.tsum_fiberwise _

/-- *Splitting a theta series into cosets.* For $`M \le L`, the theta series of {lean}`L` is the sum
of the theta series of the translates $`y + M` over the classes $`y` of {lean}`L` modulo {lean}`M`,
each class represented by {name}`Quotient.out`. The sum is finite when {lean}`M` has finite index in
{lean}`L`. -/
theorem hasSum_thetaCoset_out {M : Submodule ℤ E} (hML : M ≤ L) (τ : ℍ) :
    HasSum (fun y : L ⧸ M.submoduleOf L => thetaCoset M ((Quotient.out y : L) : E) τ)
      (thetaSeries L τ) := by
  simpa using hasSum_thetaCoset_add_out L hML 0 τ

/-- The theta series of a translate converges uniformly on each half-plane {lean}`{τ | y ≤ im τ}`
with $`0 < y`. -/
theorem hasSumUniformlyOn_thetaCoset (γ : E) {y : ℝ} (hy : 0 < y) :
    HasSumUniformlyOn (fun (v : L) (τ : ℍ) => cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ))
      (thetaCoset L γ) {τ : ℍ | y ≤ τ.im} :=
  HasSumUniformlyOn.of_norm_le_summable
    (summable_exp_neg_mul_norm_add_sq L (c := π * y) (by positivity) γ)
    fun v _ hτ => norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ

/-- The theta series converges uniformly on each half-plane {lean}`{τ | y ≤ im τ}` with $`0 < y`. -/
theorem hasSumUniformlyOn_thetaSeries {y : ℝ} (hy : 0 < y) :
    HasSumUniformlyOn (fun (v : L) (τ : ℍ) => cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ))
      (thetaSeries L) {τ : ℍ | y ≤ τ.im} := by
  simpa using hasSumUniformlyOn_thetaCoset L 0 hy

/-- The theta series of a translate converges locally uniformly on the upper half-plane. -/
theorem hasSumLocallyUniformly_thetaCoset (γ : E) :
    HasSumLocallyUniformly (fun (v : L) (τ : ℍ) => cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ))
      (thetaCoset L γ) := by
  refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun τ =>
    ⟨{τ' : ℍ | τ.im / 2 ≤ τ'.im}, ?_, hasSumUniformlyOn_thetaCoset L γ (by positivity)⟩
  exact mem_of_superset ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds
    (half_lt_self τ.im_pos)) fun _ h => le_of_lt h

/-- The theta series converges locally uniformly on the upper half-plane. -/
theorem hasSumLocallyUniformly_thetaSeries :
    HasSumLocallyUniformly (fun (v : L) (τ : ℍ) => cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ))
      (thetaSeries L) := by
  simpa using hasSumLocallyUniformly_thetaCoset L 0

omit [DiscreteTopology L] in
/-- The theta series of a translate is holomorphic on the upper half-plane, as a function of
$`z : \mathbb{C}`. -/
theorem differentiableOn_thetaCoset (γ : E) :
    DifferentiableOn ℂ (thetaCoset L γ ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  by_cases hL : DiscreteTopology L
  · have := hL
    intro z hz
    set U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hzU : z ∈ U := by
      simp only [U, Set.mem_ofPred_eq]
      exact half_lt_self hz
    have hdiff : DifferentiableOn ℂ
        (fun w : ℂ => ∑' v : L, cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * w)) U :=
      differentiableOn_tsum_of_summable_norm
        (summable_exp_neg_mul_norm_add_sq L (c := π * (z.im / 2))
          (mul_pos Real.pi_pos (half_pos hz)) γ)
        (fun v => ((differentiable_id.const_mul _).cexp).differentiableOn) hU
        fun v w hw => norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) (le_of_lt hw)
    refine ((hdiff z hzU).differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
      |>.differentiableWithinAt
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hw' : 0 < w.im := lt_trans (half_pos hz) hw
    simp [thetaCoset_apply, ofComplex_apply_of_im_pos hw']
  · rw [thetaCoset_eq_zero_of_not_discreteTopology L hL]
    exact differentiableOn_const 0

omit [DiscreteTopology L] in
/-- The theta series is holomorphic on the upper half-plane, as a function of $`z : \mathbb{C}`. -/
theorem differentiableOn_thetaSeries :
    DifferentiableOn ℂ (thetaSeries L ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  simpa using differentiableOn_thetaCoset L 0

omit [DiscreteTopology L] in
/-- The theta series of a translate is holomorphic on the upper half-plane $`\mathbb{H}`. -/
theorem mdifferentiable_thetaCoset (γ : E) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaCoset L γ) :=
  mdifferentiable_iff.mpr (differentiableOn_thetaCoset L γ)

omit [DiscreteTopology L] in
/-- The theta series is holomorphic on the upper half-plane $`\mathbb{H}`. -/
theorem mdifferentiable_thetaSeries : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaSeries L) :=
  mdifferentiable_iff.mpr (differentiableOn_thetaSeries L)

end ZLattice
