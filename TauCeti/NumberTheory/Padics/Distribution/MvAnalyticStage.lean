/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage
public import TauCeti.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bilinear.Discrete
import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# The analytic stages of $`\mathbb{Z}_p^n`

For a finite set of variables $`\iota` and $`h : \mathbb{N}`, the residue classes
$`a \in (\operatorname{ZMod}(p^h))^\iota` cut $`\mathbb{Z}_p^\iota` into the polydiscs
$`a + p^h\mathbb{Z}_p^\iota`, on which $`w = (z - a) / p^h` is a coordinate running through
$`\mathbb{Z}_p^\iota`. A function analytic on each of these polydiscs is a family of restricted
power series $`\sum_n w^n \cdot c(a, n)`, $`w^n = \prod_i w_i^{n_i}`, whose coefficients tend to
zero. With coefficients in a complete ultrametric normed $`\mathbb{Z}_p`-module $`E` these
coefficient families make up the analytic stage

$`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E) = C_0((\operatorname{ZMod}(p^h))^\iota \times \mathbb{N}^\iota, E)`,

{forward}`TauCeti.MvAnalyticStage` of $`p`, $`\iota`, $`h` and $`E`, normed by the largest
coefficient. Its evaluation
{forward}`TauCeti.MvAnalyticStage.eval` is the realization {name}`TauCeti.polydiscEval` of the
polydisc charts, read through the disc decomposition
{name (scope := "TauCeti.NumberTheory.Padics.Disc")}`TauCeti.PadicInt.discHomeomorph` of each
coordinate. For one variable the stage is {name}`TauCeti.AnalyticStage`.

Products of one-variable stages land in the stage in several variables: for
$`c_i \in \operatorname{LA}_h(\mathbb{Q}_p)` and $`e \in E`, the coefficient family
$`(a, n) \mapsto (\prod_i c_i(a_i, n_i)) \cdot e` lies in
$`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E)`. This is {forward}`TauCeti.MvAnalyticStage.prodSMul`
applied to $`e`, a continuous multilinear map of norm at most $`\|e\|`; it evaluates to
$`z \mapsto (\prod_i \operatorname{eval}(c_i)(z_i)) \cdot e`, by the product formula
{name}`TauCeti.hasSum_prod_of_nonarchimedean` for series in $`\mathbb{Q}_p`, and a coordinate vector
of the stage is the product of one-variable coordinate vectors. Amice's density theorem in several
variables is deduced from these facts in
{module -checked}`TauCeti.NumberTheory.Padics.Distribution.Amice.MvPolynomial`.

## Main definitions

* {forward}`TauCeti.MvAnalyticStage` of $`p`, $`\iota`, $`h` and $`E`: the analytic stage of level
  $`h` on $`\mathbb{Z}_p^\iota`.
* {forward}`TauCeti.MvAnalyticStage.eval`: its evaluation a continuous linear map from
  $`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E)` to $`C(\mathbb{Z}_p^\iota, E)`.
* {forward}`TauCeti.MvAnalyticStage.prodSMul`: the coefficient family of
  $`z \mapsto (\prod_i f_i(z_i)) \cdot e` from one-variable coefficient vectors of the $`f_i`.

## Main results

* {forward}`TauCeti.MvAnalyticStage.hasSum_eval_apply`: the value of the evaluation at $`z` is the
  power series of the polydisc of $`z` at the polydisc coordinate of $`z`.
* {forward}`TauCeti.MvAnalyticStage.eval_prodSMul`: the evaluation of a product.
* {forward}`TauCeti.MvAnalyticStage.prodSMul_single`: a coordinate vector is a product of
  one-variable coordinate vectors.

## References

* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964), 117–180.
* G. Dospinescu, V. Paškūnas, B. Schraen, _Infinitesimal characters in arithmetic families_,
  arXiv:2012.01041 (2020), §7, proof of Theorem 7.4.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

variable (p) in
/-- The analytic stage
$`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E) = C_0((\operatorname{ZMod}(p^h))^\iota \times \mathbb{N}^\iota, E)`
of level {lean}`h` on $`\mathbb{Z}_p^\iota`: the coefficient vectors $`c(a, n)` of families of
restricted power series $`\sum_n w^n \cdot c(a, n)`, one on each polydisc
$`a + p^h\mathbb{Z}_p^\iota`, in the coordinate $`w = (z - a) / p^h`, where
$`w^n = \prod_i w_i^{n_i}`. Its norm is the largest coefficient norm. -/
abbrev MvAnalyticStage (ι : Type*) (h : ℕ) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  C₀((ι → ZMod (p ^ h)) × (ι → ℕ), E)

namespace MvAnalyticStage

variable {ι : Type*} {h : ℕ}

/-! ### Evaluation -/

section Eval

variable (p h) in
/-- The polydisc decomposition of $`\mathbb{Z}_p^\iota`: a point goes to its residue classes modulo
$`p^h` and to its polydisc coordinate. -/
private noncomputable def chart : C(ι → ℤ_[p], (ι → ZMod (p ^ h)) × (ι → ℤ_[p])) :=
  ⟨fun z ↦ (fun i ↦ ((PadicInt.discHomeomorph p h).symm (z i)).1,
    fun i ↦ ((PadicInt.discHomeomorph p h).symm (z i)).2), by fun_prop⟩

variable [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Evaluation of the analytic stage $`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E)`: the coefficient
vector $`c` defines the continuous function equal to $`\sum_n w^n \cdot c(a, n)` on the polydisc
$`a + p^h\mathbb{Z}_p^\iota`, where $`w` is the polydisc coordinate. It is linear over every scalar
ring {lean}`S` acting on {lean}`E` compatibly with $`\mathbb{Z}_p`. -/
noncomputable def eval : MvAnalyticStage p ι h E →L[S] C(ι → ℤ_[p], E) :=
  (ContinuousMap.compCLM S E (chart p h)).comp (polydiscEval p S)

/-- The value of the evaluation at {lean}`z` is the power series of the polydisc of {lean}`z`, the
classes of the coordinates $`z_i` modulo $`p^h`, at the polydisc coordinate of {lean}`z`. -/
theorem hasSum_eval_apply (c : MvAnalyticStage p ι h E) (z : ι → ℤ_[p]) :
    HasSum (fun n : ι → ℕ ↦ (∏ i, ((PadicInt.discHomeomorph p h).symm (z i)).2 ^ n i) •
      c (fun i ↦ PadicInt.toZModPow h (z i), n)) (eval S c z) := by
  simpa [eval, chart] using hasSum_polydiscEval_apply S c _ _

/-- The evaluation of {lean}`c` at {lean}`z` is the sum of the power series of the polydisc of
{lean}`z` at the polydisc coordinate of {lean}`z`. -/
theorem eval_apply (c : MvAnalyticStage p ι h E) (z : ι → ℤ_[p]) :
    eval S c z = ∑' n : ι → ℕ, (∏ i, ((PadicInt.discHomeomorph p h).symm (z i)).2 ^ n i) •
      c (fun i ↦ PadicInt.toZModPow h (z i), n) :=
  (hasSum_eval_apply S c z).tsum_eq.symm

/-- The underlying function of {lean}`eval S c` does not depend on the auxiliary scalar ring
{lean}`S`. -/
theorem eval_eq_eval_padicInt (c : MvAnalyticStage p ι h E) : eval S c = eval ℤ_[p] c := by
  ext z
  rw [eval_apply, eval_apply]

/-- Evaluation does not increase norms. -/
theorem norm_eval_le (c : MvAnalyticStage p ι h E) : ‖eval S c‖ ≤ ‖c‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun _ ↦
    ((polydiscEval p S c).norm_coe_le_norm _).trans (norm_polydiscEval_le S c)

end Eval

/-! ### Products of one-variable coefficient vectors -/

section Product

variable [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

open ZeroAtInftyContinuousMap in
/-- The *product of one-variable coefficient vectors*: for
$`c_i \in \operatorname{LA}_h(\mathbb{Q}_p)`, one for each variable, and $`e \in E`, the coefficient
vector $`(a, n) \mapsto (\prod_i c_i(a_i, n_i)) \cdot e` in
$`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E)`. It is the coefficient vector of the function
$`z \mapsto (\prod_i f_i(z_i)) \cdot e`, where $`f_i` is the function defined by $`c_i`
({forward}`TauCeti.MvAnalyticStage.eval_prodSMul`), and it is continuous and multilinear in the
factors, with norm at most $`\|e\| \cdot \prod_i \|c_i\|`. It is the outer product
{name}`ZeroAtInftyContinuousMap.piProdMul`, reindexed along
$`(\iota \to \operatorname{ZMod}(p^h) \times \mathbb{N}) \simeq (\iota \to \operatorname{ZMod}(p^h)) \times \mathbb{N}^\iota`
and scaled by {lean}`e`. -/
noncomputable def prodSMul (e : E) :
    ContinuousMultilinearMap ℚ_[p] (fun _ : ι ↦ AnalyticStage p h ℚ_[p])
      (MvAnalyticStage p ι h E) :=
  (compLeft (ContinuousLinearMap.toSpanSingleton ℚ_[p] e)
      (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le ℚ_[p] e) ∘L
    (congrLeft ℚ_[p] ℚ_[p] (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod (p ^ h))
      (fun _ ↦ ℕ)).toHomeomorphOfDiscrete : _ →L[ℚ_[p]] _)).compContinuousMultilinearMap
    (piProdMul ℚ_[p] fun _ : ι ↦ ZMod (p ^ h) × ℕ)

/-- The coefficients of {lean}`prodSMul e c` are $`(\prod_i c_i(a_i, n_i)) \cdot e`. -/
@[simp]
theorem prodSMul_apply (e : E) (c : ι → AnalyticStage p h ℚ_[p])
    (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    prodSMul e c x = (∏ i, c i (x.1 i, x.2 i)) • e := by
  simp [prodSMul, ZeroAtInftyContinuousMap.compLeft_apply, Equiv.toHomeomorphOfDiscrete]

/-- The product of one-variable coefficient vectors has norm at most $`\|e\| \cdot \prod_i \|c_i\|`.
-/
theorem norm_prodSMul_apply_le (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    ‖prodSMul e c‖ ≤ ‖e‖ * ∏ i, ‖c i‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  rw [prodSMul_apply, norm_smul, norm_prod, mul_comm]
  gcongr with i
  exact (c i).norm_coe_le_norm _

/-- A coordinate vector {lean}`ZeroAtInftyContinuousMap.single (a, n) e` of
$`\operatorname{LA}_h(\mathbb{Z}_p^\iota, E)` is the product of the one-variable coordinate vectors
$`\operatorname{single}((a_i, n_i), 1)`, scaled by {lean}`e`. -/
@[simp]
theorem prodSMul_single (e : E) (a : ι → ZMod (p ^ h)) (n : ι → ℕ) :
    prodSMul e (fun i ↦ ZeroAtInftyContinuousMap.single (a i, n i) (1 : ℚ_[p])) =
      ZeroAtInftyContinuousMap.single (a, n) e := by
  classical
  ext x
  have hx : (∀ i, (x.1 i, x.2 i) = (a i, n i)) ↔ x = (a, n) := by
    simp [Prod.ext_iff, funext_iff, forall_and]
  simp only [prodSMul_apply, ZeroAtInftyContinuousMap.single_apply, Finset.prod_boole,
    Finset.mem_univ, true_implies, hx]
  split_ifs <;> simp

variable [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- *Evaluation of a product*: the coefficient vector {lean}`prodSMul e c` defines the function
$`z \mapsto (\prod_i f_i(z_i)) \cdot e`, where $`f_i` is the function on $`\mathbb{Z}_p` defined by
$`c_i`. -/
theorem eval_prodSMul (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    eval S (prodSMul e c) =
      (∏ i, (AnalyticStage.eval ℤ_[p] (c i)).comp (ContinuousMap.eval i : C(ι → ℤ_[p], ℤ_[p]))) •
        ContinuousMap.const (ι → ℤ_[p]) e := by
  ext z
  have hprod := (hasSum_prod_of_nonarchimedean fun i ↦
    AnalyticStage.hasSum_eval_apply ℤ_[p] (c i) (z i)).smul_const e
  rw [(hasSum_eval_apply S _ z).unique (hprod.congr_fun fun n ↦ ?_)]
  · simp
  · simp only [prodSMul_apply, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod,
      ← smul_assoc]

end Product

end MvAnalyticStage

end TauCeti
