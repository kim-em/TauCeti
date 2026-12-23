/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Calculus.DSlope.Basic
public import TauCeti.Analysis.Meromorphic.Germ
import TauCeti.Analysis.Meromorphic.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal part of a meromorphic germ

Let $`\mathbb{k}` be a nontrivially normed field and $`a : \mathbb{k}`. A meromorphic germ
$`\varphi` at $`a` splits uniquely as $`\varphi = P((z - a)^{-1}) + g`, where $`P` is a polynomial
without constant term and $`g` is the germ of a function analytic at $`a`. The polynomial $`P` is
the _principal part_ $`\operatorname{principalPart}(\varphi)`; writing
$`P = \Sigma_{k \ge 1} P_k X^k`, the germ $`\varphi` has the finite principal part
$`\Sigma_k P_k (z - a)^{-k}` and a regular remainder.

Concretely, if $`\varphi` is represented by $`(z - a)^{-N} h(z)` with $`h` analytic at $`a`,
Taylor's formula with divided-difference remainder
{name}`TauCeti.sum_add_pow_sub_smul_iterate_dslope` splits
$`h z = \Sigma_{j<N} c_j (z - a)^j + (z - a)^N q z`, where $`c_j` are the Taylor coefficients of
$`h` at $`a` and $`q = (\operatorname{swap}(\operatorname{dslope}, a))^{[N]}(h)` is analytic at
$`a`. Dividing by $`(z - a)^N` gives the principal part $`\Sigma_{j<N} c_j X^{N - j}` and the
regular remainder $`q` ({forward}`TauCeti.meromorphicGerms.principalPart_eq_sum_coeff` and
{forward}`TauCeti.meromorphicGerms.coe_sub_evalInvSub_principalPart`).

Uniqueness rests on the order computation {forward}`TauCeti.meromorphicOrderAt_eval_inv_sub`: a
nonzero polynomial $`P` in $`(z - a)^{-1}` has order $`-\operatorname{natDegree}(P)` at $`a`, so
when $`P` has no constant term it has a pole at $`a` and is not the germ of an analytic function.
Hence the principal part depends only on the germ, not on the exponent $`N`, the representative or
the neighbourhood used to compute it, and it is linear over $`\mathbb{k}`.

Over $`\mathbb{C}` the regular remainder is a germ of the holomorphic structure sheaf; that version
of the splitting is
{name (scope := "TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm")}`TauCeti.holomorphicStructureSheaf.regularPart`
in {module -checked}`TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm`.

## Main declarations

* {forward}`Polynomial.meromorphicAt_eval_inv_sub`: a polynomial in $`(z - a)^{-1}` is meromorphic
  at $`a`.
* {forward}`TauCeti.meromorphicOrderAt_eval_inv_sub`: the order at $`a` of
  $`z \mapsto P((z - a)^{-1})`.
* {forward}`TauCeti.eq_zero_of_eval_inv_sub_eventuallyEq`: a polynomial without constant term in
  $`(z - a)^{-1}` that agrees near $`a` with a function continuous at $`a` is zero.
* {forward}`TauCeti.eq_zero_of_sum_div_sub_pow_eq`: polar terms $`c / (z - a)^{j + 1}` at the points
  of a multiset whose sum agrees off those points with a function continuous there have zero
  coefficients.
* {forward}`TauCeti.multiset_prod_X_sub_C_dvd_of_forall_eval_eq_mul`: a polynomial that is
  $`\prod_{a \in D} (X - a)` times a function continuous at the points of $`D` is divisible by that
  product.
* {forward}`TauCeti.meromorphicGerms.evalInvSub`: the ring homomorphism $`P \mapsto P((z - a)^{-1})`
  into the meromorphic germs at $`a`; it is injective
  ({forward (full := TauCeti.meromorphicGerms.evalInvSub_injective)}`evalInvSub_injective`).
* {forward}`TauCeti.meromorphicGerms.principalPart`: the principal part, a $`\mathbb{k}`-linear map
  to polynomials.
* {forward}`TauCeti.meromorphicGerms.principalPart_eq_iff`: its characterization:
  $`\operatorname{principalPart}(\varphi) = P` exactly when $`P` has no constant term and
  $`\varphi - P((z - a)^{-1})` has an analytic representative.
* {forward}`TauCeti.meromorphicGerms.principalPart_eq_zero_iff`,
  {forward}`TauCeti.meromorphicGerms.principalPart_eq_principalPart_iff`, and
  {forward}`TauCeti.meromorphicGerms.principalPart_mk_eq_principalPart_mk_iff`: the principal part
  vanishes exactly on the germs of analytic functions, so two meromorphic germs or functions have
  equal principal parts exactly when their difference agrees on $`\mathcal{N}[\ne] a` with an
  analytic function.
* {forward}`TauCeti.meromorphicGerms.natDegree_principalPart_mk_le`: a pole bound bounds the degree
  of the principal part.
* {forward}`TauCeti.meromorphicGerms.principalPart_eq_sum_coeff`: the principal part of
  $`(z - a)^{-N} h(z)` through the Taylor coefficients of $`h`.

## References

* Lars V. Ahlfors, _Complex Analysis_, 3rd edition, McGraw-Hill, 1979, Chapter 4, Section 3.
-/

public noncomputable section

open Filter Function Polynomial Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-! ### Polynomials in the inverse coordinate -/

/-- A polynomial in the inverse coordinate $`(z - a)^{-1}` is meromorphic at {lean}`a`. -/
theorem _root_.Polynomial.meromorphicAt_eval_inv_sub (P : 𝕜[X]) (a : 𝕜) :
    MeromorphicAt (fun z ↦ P.eval (z - a)⁻¹) a :=
  ((MeromorphicAt.id a).sub (.const a a)).inv.polynomial_eval P

/-- A nonzero polynomial {lean}`P` in the inverse coordinate has order {lean}`-(P.natDegree : ℤ)` at
{lean}`a`, since $`(z - a)^{-1}` has order $`-1` there. -/
theorem meromorphicOrderAt_eval_inv_sub {P : 𝕜[X]} (hP : P ≠ 0) (a : 𝕜) :
    meromorphicOrderAt (fun z ↦ P.eval (z - a)⁻¹) a = ((-P.natDegree : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_polynomial_eval (n := -1) ?_ (by norm_num) hP, neg_one_mul]
  rw [fun_meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
  norm_cast

/-- A polynomial without constant term in the inverse coordinate $`(z - a)^{-1}` agrees with a
function continuous at {lean}`a` on a punctured neighbourhood of {lean}`a` only if it is zero:
otherwise it has a pole at {lean}`a`, so it tends to infinity there. -/
theorem eq_zero_of_eval_inv_sub_eventuallyEq {P : 𝕜[X]} (hP : P.coeff 0 = 0) {g : 𝕜 → 𝕜}
    (hg : ContinuousAt g a) (h : (fun z ↦ P.eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] g) : P = 0 := by
  by_contra hP0
  have hd : P.natDegree ≠ 0 := fun hd ↦ hP0 (by rw [eq_C_of_natDegree_eq_zero hd, hP, C_0])
  have hord : meromorphicOrderAt (fun z ↦ P.eval (z - a)⁻¹) a < 0 := by
    rw [meromorphicOrderAt_eval_inv_sub hP0]
    exact_mod_cast (by omega : -(P.natDegree : ℤ) < 0)
  exact ((tendsto_cobounded_of_meromorphicOrderAt_neg hord).congr' h).not_tendsto
    (Metric.disjoint_cobounded_nhds (g a)) (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- *Polar terms are independent modulo continuous functions.* Let {lean}`D` be a multiset of points
of {lean}`𝕜` and let {lean}`c` assign a coefficient to each point $`\langle a, j\rangle` of
{lean}`D`, $`j` below the multiplicity of $`a` in {lean}`D`. If the sum of the polar terms
$`c \langle a, j\rangle / (z - a)^{j + 1}` agrees off the points of {lean}`D` with a function
continuous at the points of {lean}`D`, then every coefficient vanishes. -/
theorem eq_zero_of_sum_div_sub_pow_eq [DecidableEq 𝕜] {D : Multiset 𝕜} {c : D.ToType → 𝕜}
    {g : 𝕜 → 𝕜} (hg : ∀ a ∈ D, ContinuousAt g a)
    (h : ∀ z ∉ D, ∑ i : D.ToType, c i / (z - i.1) ^ ((i.2 : ℕ) + 1) = g z) : c = 0 := by
  funext i₀
  set a := i₀.1
  -- The polar part at `a`, a polynomial in `(z - a)⁻¹` without constant term, agrees off `a`
  -- with `g` minus the polar terms at the other points of `D`, which is continuous at `a`.
  set P : 𝕜[X] := ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ i.1 = a),
    C (c i) * X ^ ((i.2 : ℕ) + 1)
  have hP₀ : P.coeff 0 = 0 := by
    simp [P]
  have hG : ContinuousAt (fun z ↦ g z - ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ ¬i.1 = a),
      c i / (z - i.1) ^ ((i.2 : ℕ) + 1)) a := by
    refine (hg a Multiset.coe_mem).sub (tendsto_finsetSum _ fun i hi ↦ ?_)
    exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow _)
      (pow_ne_zero _ (sub_ne_zero.2 fun h ↦ (Finset.mem_filter.1 hi).2 h.symm))
  have hPG : (fun z ↦ P.eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] fun z ↦ g z -
      ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ ¬i.1 = a),
        c i / (z - i.1) ^ ((i.2 : ℕ) + 1) := by
    have hD : ((D.toFinset.erase a : Finset 𝕜) : Set 𝕜)ᶜ ∈ 𝓝 a :=
      (D.toFinset.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hD, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
    have hzD := h z fun hz' ↦ hz (by simp [hza, hz'])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : D.ToType ↦ i.1 = a)] at hzD
    rw [eq_sub_iff_add_eq, ← hzD, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show z - i.1 = z - a by rw [(Finset.mem_filter.1 hi).2], eval_mul, eval_C, eval_pow, eval_X,
      inv_pow, div_eq_mul_inv]
  -- Hence `P = 0`, and its coefficient of `X ^ (j + 1)` is `c ⟨a, j⟩`.
  have hP := congrArg (·.coeff ((i₀.2 : ℕ) + 1)) (eq_zero_of_eval_inv_sub_eventuallyEq hP₀ hG hPG)
  simp only [P, finsetSum_coeff, coeff_zero] at hP
  rwa [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun i : D.ToType ↦ i.1 = a) i₀
    (by simp [a]) fun i hi hne ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right]
      refine fun hk ↦ hne (D.coeEmbedding.injective ?_)
      simp only [Multiset.coeEmbedding_apply, Prod.mk.injEq]
      exact ⟨(Finset.mem_filter.1 hi).2, by simpa using hk.symm⟩,
    coeff_C_mul_X_pow, ite_eq_left rfl] at hP

/-! ### Divisibility by a split polynomial -/

/-- *A continuous quotient by a split polynomial is a polynomial.* Let
$`P = \prod_{a \in D} (X - a)` for a multiset {lean}`D` of points of {lean}`𝕜`. If a polynomial
{lean}`Q` equals $`P g` on all of {lean}`𝕜`, for a function {lean}`g` continuous at the points of
{lean}`D`, then $`P` divides {lean}`Q`. -/
theorem multiset_prod_X_sub_C_dvd_of_forall_eval_eq_mul {D : Multiset 𝕜} {Q : 𝕜[X]} {g : 𝕜 → 𝕜}
    (hg : ∀ a ∈ D, ContinuousAt g a)
    (h : ∀ z, Q.eval z = (D.map fun a ↦ X - C a).prod.eval z * g z) :
    (D.map fun a ↦ X - C a).prod ∣ Q := by
  induction D using Multiset.induction_on generalizing Q with
  | empty => simp
  | cons a D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C] at h ⊢
    have hQ : (X - C a) * (Q /ₘ (X - C a)) = Q :=
      mul_divByMonic_eq_iff_isRoot.2 (by simpa using h a)
    rw [← hQ]
    refine mul_dvd_mul_left _ (ih (fun b hb ↦ hg b (Multiset.mem_cons_of_mem hb)) fun z ↦ ?_)
    -- Off `a` the factor `z - a` cancels; at `a` both sides are continuous.
    have hne (w : 𝕜) (hw : w ≠ a) :
        (Q /ₘ (X - C a)).eval w = (D.map fun a ↦ X - C a).prod.eval w * g w := by
      have hw' := h w
      rw [← hQ, eval_mul, eval_sub, eval_X, eval_C, mul_assoc] at hw'
      exact mul_left_cancel₀ (sub_ne_zero.2 hw) hw'
    rcases eq_or_ne z a with rfl | hz
    · have hQ' := (Polynomial.continuous (Q /ₘ (X - C z))).continuousAt (x := z)
      have hP' := ((Polynomial.continuous (D.map fun a ↦ X - C a).prod).continuousAt (x := z)).mul
        (hg z (Multiset.mem_cons_self z D))
      exact tendsto_nhds_unique (hQ'.tendsto.mono_left nhdsWithin_le_nhds)
        ((hP'.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun w hw ↦
            (hne w (Set.mem_compl_singleton_iff.1 hw)).symm))
    · exact hne z hz

/-- *Principal part splitting of $`(z - a)^{-N} h`.* For every function {lean}`h` and every
{lean}`N`, off {lean}`a`, $`(z - a)^{-N} h(z) = P((z - a)^{-1}) + q(z)` with
$`P = \Sigma_{j<N} c_j X^{N - j}`, where
$`c_j = (\operatorname{swap}(\operatorname{dslope}, a))^{[j]}(h)(a)` and
$`q = (\operatorname{swap}(\operatorname{dslope}, a))^{[N]}(h)`. -/
theorem inv_pow_sub_mul_eq_eval_inv_sub_add (h : 𝕜 → 𝕜) (N : ℕ) {z : 𝕜} (hz : z ≠ a) :
    ((z - a) ^ N)⁻¹ * h z =
      (∑ j ∈ Finset.range N, C ((swap dslope a)^[j] h a) * X ^ (N - j)).eval (z - a)⁻¹ +
        (swap dslope a)^[N] h z := by
  have hz' : z - a ≠ 0 := sub_ne_zero.2 hz
  conv_lhs => rw [← sum_add_pow_sub_smul_iterate_dslope h a z N]
  rw [mul_add, Finset.mul_sum, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hz'),
    eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : (z - a) ^ N = (z - a) ^ j * (z - a) ^ (N - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hj).le]
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, hjN, inv_pow]
  field_simp

namespace meromorphicGerms

/-! ### Evaluation at the inverse coordinate -/

variable (a) in
/-- Evaluation at the inverse coordinate: the polynomial $`P` gives the meromorphic germ of
$`z \mapsto P((z - a)^{-1})` at {lean}`a`. -/
def evalInvSub : 𝕜[X] →+* meromorphicGerms 𝕜 a :=
  ((Germ.coeRingHom (𝓝[≠] a)).comp (RingHom.pi fun z ↦ evalRingHom (z - a)⁻¹)).codRestrict _
    fun P ↦ coe_mem_meromorphicGerms.2 (meromorphicAt_eval_inv_sub P a)

@[simp]
theorem _root_.Polynomial.coe_evalInvSub (P : 𝕜[X]) :
    (evalInvSub a P : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ P.eval (z - a)⁻¹ : 𝕜 → 𝕜) :=
  (rfl)

/-- Distinct polynomials in the inverse coordinate have distinct germs at {lean}`a`. -/
theorem evalInvSub_injective : Injective (evalInvSub (𝕜 := 𝕜) a) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  by_contra hP0
  have h := meromorphicOrderAt_eval_inv_sub hP0 a
  have hP' := congrArg Subtype.val hP
  rw [coe_evalInvSub, ZeroMemClass.coe_zero, ← Germ.coe_zero, Germ.coe_eq] at hP'
  rw [meromorphicOrderAt_eq_top_iff.2 hP'] at h
  exact WithTop.top_ne_coe h

/-! ### The principal part -/

/-- Every meromorphic germ is a polynomial without constant term in $`(z - a)^{-1}` plus the germ of
a function analytic at {lean}`a`. -/
private theorem exists_principalPart (φ : meromorphicGerms 𝕜 a) :
    ∃ P : 𝕜[X], P.coeff 0 = 0 ∧ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  obtain ⟨f, ⟨N, hN⟩, hφ⟩ := mem_meromorphicGerms_iff.1 φ.property
  refine ⟨_, coeff_zero_sum_C_mul_X_pow_sub
    (fun j ↦ (swap dslope a)^[j] (fun z ↦ (z - a) ^ N • f z) a) N, _,
    hN.iterate_dslope a N, ?_⟩
  rw [AddSubgroupClass.coe_sub, ← hφ, coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, sub_eq_iff_eq_add', ← inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz,
    smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.2 hz))]

/-- The polynomial part of a splitting of a meromorphic germ is unique. -/
private theorem eq_of_coe_sub_evalInvSub_eq {φ : meromorphicGerms 𝕜 a} {P Q : 𝕜[X]}
    (hP : P.coeff 0 = 0) (hQ : Q.coeff 0 = 0) {g g' : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g a)
    (hg' : AnalyticAt 𝕜 g' a)
    (hφP : ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g)
    (hφQ : ((φ - evalInvSub a Q : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g') : P = Q := by
  refine sub_eq_zero.1 <| eq_zero_of_eval_inv_sub_eventuallyEq (by rw [coeff_sub, hP, hQ, sub_zero])
    (hg'.sub hg).continuousAt (Germ.coe_eq.1 ?_)
  rw [← coe_evalInvSub, Germ.coe_sub, ← hφP, ← hφQ, ← AddSubgroupClass.coe_sub, map_sub]
  congr 1
  abel

/-- The principal part of a meromorphic germ $`\varphi` at {lean}`a`: the unique polynomial $`P`
without constant term such that $`\varphi - P((z - a)^{-1})` is the germ of a function analytic at
{lean}`a`. It is linear over {lean}`𝕜`. -/
def principalPart : meromorphicGerms 𝕜 a →ₗ[𝕜] 𝕜[X] where
  toFun φ := (exists_principalPart φ).choose
  map_add' φ ψ := by
    obtain ⟨hP, g, hg, hgφ⟩ := (exists_principalPart (φ + ψ)).choose_spec
    obtain ⟨hP₁, g₁, hg₁, hgφ₁⟩ := (exists_principalPart φ).choose_spec
    obtain ⟨hP₂, g₂, hg₂, hgφ₂⟩ := (exists_principalPart ψ).choose_spec
    refine eq_of_coe_sub_evalInvSub_eq hP (by rw [coeff_add, hP₁, hP₂, add_zero]) hg
      (hg₁.add hg₂) hgφ ?_
    rw [map_add, add_sub_add_comm, AddMemClass.coe_add, hgφ₁, hgφ₂]
    rfl
  map_smul' c φ := by
    obtain ⟨hP, g, hg, hgφ⟩ := (exists_principalPart (c • φ)).choose_spec
    obtain ⟨hP₁, g₁, hg₁, hgφ₁⟩ := (exists_principalPart φ).choose_spec
    refine eq_of_coe_sub_evalInvSub_eq (Q := c • (exists_principalPart φ).choose)
      hP (by rw [AddMonoidAlgebra.coeff_smul_apply, hP₁, smul_zero]) hg (hg₁.const_smul (c := c))
      hgφ ?_
    have heval : evalInvSub a (c • (exists_principalPart φ).choose) =
        c • evalInvSub a (exists_principalPart φ).choose := by
      apply Subtype.ext
      simp only [coe_evalInvSub, coe_smul, ← Germ.coe_smul]
      congr 1
      funext z
      simp [Polynomial.smul_eq_C_mul]
    rw [heval, ← smul_sub, coe_smul, hgφ₁, Germ.coe_smul]

/-- The principal part has no constant term. -/
@[simp]
theorem coeff_zero_principalPart (φ : meromorphicGerms 𝕜 a) : (principalPart φ).coeff 0 = 0 :=
  (exists_principalPart φ).choose_spec.1

/-- Subtracting its principal part from a meromorphic germ leaves the germ of an analytic
function. -/
theorem exists_analyticAt_coe_sub_evalInvSub_principalPart (φ : meromorphicGerms 𝕜 a) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a (principalPart φ) : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g :=
  (exists_principalPart φ).choose_spec.2

/-- *Characterization of the principal part.* {lean}`principalPart φ = P` exactly when {lean}`P` has
no constant term and $`\varphi - P((z - a)^{-1})` is the germ of a function analytic at {lean}`a`.
-/
theorem principalPart_eq_iff {φ : meromorphicGerms 𝕜 a} {P : 𝕜[X]} :
    principalPart φ = P ↔ P.coeff 0 = 0 ∧ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  refine ⟨?_, fun ⟨hP, g, hg, hgφ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨coeff_zero_principalPart φ, exists_analyticAt_coe_sub_evalInvSub_principalPart φ⟩
  · obtain ⟨g', hg', hgφ'⟩ := exists_analyticAt_coe_sub_evalInvSub_principalPart φ
    exact eq_of_coe_sub_evalInvSub_eq (coeff_zero_principalPart φ) hP hg' hg hgφ' hgφ

/-- The principal part of a polynomial in the inverse coordinate is the polynomial with its
constant term removed. -/
@[simp]
theorem principalPart_evalInvSub {P : 𝕜[X]} :
    principalPart (evalInvSub a P) = P - C (P.coeff 0) :=
  principalPart_eq_iff.2 ⟨by simp, fun _ ↦ P.coeff 0, analyticAt_const, by
    rw [map_sub, sub_sub_cancel, coe_evalInvSub]
    simp_rw [eval_C]⟩

/-- A polynomial without constant term in the inverse coordinate is its own principal part. -/
theorem principalPart_evalInvSub_of_coeff_zero {P : 𝕜[X]} (hP : P.coeff 0 = 0) :
    principalPart (evalInvSub a P) = P := by
  rw [principalPart_evalInvSub, hP, C_0, sub_zero]

/-- The principal part of a meromorphic germ vanishes exactly when the germ is that of a function
analytic at {lean}`a`. -/
theorem principalPart_eq_zero_iff {φ : meromorphicGerms 𝕜 a} :
    principalPart φ = 0 ↔ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ (φ : Germ (𝓝[≠] a) 𝕜) = g := by
  simp [principalPart_eq_iff]

/-- Two meromorphic germs at {lean}`a` have equal principal parts if and only if their difference is
the germ of a function analytic at {lean}`a`. -/
theorem principalPart_eq_principalPart_iff {φ ψ : meromorphicGerms 𝕜 a} :
    principalPart φ = principalPart ψ ↔
      ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ ((φ - ψ : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  rw [← sub_eq_zero, ← map_sub, principalPart_eq_zero_iff]

/-- Two functions meromorphic at {lean}`a` have equal principal parts at {lean}`a` if and only if
their difference agrees on $`\mathcal{N}[\ne] a` with a function analytic at {lean}`a`. -/
theorem principalPart_mk_eq_principalPart_mk_iff {f₁ f₂ : 𝕜 → 𝕜}
    (hf₁ : MeromorphicAt f₁ a) (hf₂ : MeromorphicAt f₂ a) :
    principalPart (mk f₁ hf₁) = principalPart (mk f₂ hf₂) ↔
      ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ f₁ - f₂ =ᶠ[𝓝[≠] a] g := by
  simp_rw [principalPart_eq_principalPart_iff, AddSubgroupClass.coe_sub, coe_mk,
    ← Germ.coe_sub, Germ.coe_eq]

/-- The principal part of the germ of a function meromorphic at {lean}`a` vanishes exactly when the
function has nonnegative order at {lean}`a`. -/
theorem principalPart_mk_eq_zero_iff {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    principalPart (mk f hf) = 0 ↔
      0 ≤ meromorphicOrderAt f a := by
  simp_rw [principalPart_eq_zero_iff, coe_mk, hf.meromorphicOrderAt_nonneg_iff, Germ.coe_eq]

/-- A pole bound bounds the degree of the principal part. The constant term of the principal
part is zero, so a removable singularity contributes the zero polynomial. -/
theorem natDegree_principalPart_mk_le {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f a) :
    (principalPart (mk f hf)).natDegree ≤ N := by
  let P := principalPart (mk f hf)
  by_cases hP : P = 0
  · simp [P, hP]
  obtain ⟨g, hg, hfg⟩ := exists_analyticAt_coe_sub_evalInvSub_principalPart (mk f hf)
  rw [AddSubgroupClass.coe_sub, coe_mk, coe_evalInvSub, ← Germ.coe_sub] at hfg
  have hfg' : f =ᶠ[𝓝[≠] a] (fun z ↦ P.eval (z - a)⁻¹) + g := by
    have := Germ.coe_eq.1 hfg
    filter_upwards [this] with z hz
    exact (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
  have hord : meromorphicOrderAt f a = ((-P.natDegree : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr hfg']
    apply (meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt ?_).trans
      (meromorphicOrderAt_eval_inv_sub hP a)
    rw [meromorphicOrderAt_eval_inv_sub hP a]
    have hdeg : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ hP <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h]
      simp [P]
    exact lt_of_lt_of_le (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hdeg))
      hg.meromorphicOrderAt_nonneg
  rw [hord, WithTop.coe_le_coe] at hN
  exact_mod_cast neg_le_neg_iff.mp hN

/-- *The principal part through Taylor coefficients.* If {lean}`φ` is the germ of
$`(z - a)^{-N} h(z)`, where {lean}`h` has the power series {lean}`p` at {lean}`a`, then the
principal part of {lean}`φ` is $`\Sigma_{j<N} \operatorname{coeff}(p, j) \cdot X^{N - j}`: the
Taylor coefficients of {lean}`h` of degree below {lean}`N`.
-/
theorem principalPart_eq_sum_coeff {φ : meromorphicGerms 𝕜 a} {h : 𝕜 → 𝕜}
    {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} (hp : HasFPowerSeriesAt h p a) {N : ℕ}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ ((z - a) ^ N)⁻¹ * h z : 𝕜 → 𝕜)) :
    principalPart φ = ∑ j ∈ Finset.range N, C (p.coeff j) * X ^ (N - j) := by
  simp_rw [← hp.iterate_dslope_apply_eq_coeff]
  refine principalPart_eq_iff.2 ⟨coeff_zero_sum_C_mul_X_pow_sub _ N, _,
    hp.analyticAt.iterate_dslope a N, ?_⟩
  rw [AddSubgroupClass.coe_sub, hφ, coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz, add_sub_cancel_left]

/-- *The regular remainder through divided differences.* If {lean}`φ` is the germ of
$`(z - a)^{-N} h(z)` with {lean}`h` analytic at {lean}`a`, then {lean}`φ` minus its principal part
is the germ of the analytic function {lean}`(swap dslope a)^[N] h`, the remainder in Taylor's
formula
$`h(z) = \Sigma_{j<N} c_j (z - a)^j + (z - a)^N (\operatorname{swap}(\operatorname{dslope}, a))^{[N]}(h)(z)`.
-/
theorem coe_sub_evalInvSub_principalPart {φ : meromorphicGerms 𝕜 a} {h : 𝕜 → 𝕜}
    (hh : AnalyticAt 𝕜 h a) {N : ℕ}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ ((z - a) ^ N)⁻¹ * h z : 𝕜 → 𝕜)) :
    ((φ - evalInvSub a (principalPart φ) : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (swap dslope a)^[N] h := by
  obtain ⟨p, hp⟩ := hh
  rw [principalPart_eq_sum_coeff hp hφ, AddSubgroupClass.coe_sub, hφ, coe_evalInvSub,
    ← Germ.coe_sub, Germ.coe_eq]
  simp_rw [← hp.iterate_dslope_apply_eq_coeff]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz, add_sub_cancel_left]

end meromorphicGerms

end TauCeti
