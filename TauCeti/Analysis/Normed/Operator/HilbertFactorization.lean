/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.RCLike.Finsupp
import TauCeti.Analysis.RCLike.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Factorization through a Hilbert space

A bounded operator $`T : X \to Y` between normed spaces *factors through a Hilbert space with cost
at most $`C`* ({forward}`ContinuousLinearMap.FactorsThroughHilbert` of $`T` and $`C`) if
$`T = S \circ R` for bounded operators $`R : X \to H` and $`S : H \to Y` through some Hilbert space
$`H` with $`\|S\| \|R\| \le C`.

For a Banach target $`Y` and a finite cost $`C : \mathbb{R}\ge0` this is decided by a quadratic test
on pairs of finite families ({forward}`ContinuousLinearMap.factorsThroughHilbert_iff`): $`T` factors
with cost at most $`C` exactly when $`\sum_j |f(y_j)|^2 \le \sum_i |f(x_i)|^2` for every functional
$`f` implies $`\sum_j \|T(y_j)\|^2 \le C^2 \sum_i \|x_i\|^2`. In particular the universe of the
Hilbert space does not matter there
({forward}`ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`).

Necessity ({forward}`ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`) tests the hypothesis
on the functionals $`\langle e, R(\cdot)\rangle` for an orthonormal basis $`e` of the span of the
$`R y_j` ({name}`TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le`). For sufficiency, the
sandwich theorem {name}`TauCeti.exists_linearMap_sandwich_iff` gives a linear functional $`L` on the
span of the functions $`f \mapsto |f(x)|^2` on the dual with
$`\|T(x)\|^2 \le L(|\cdot\,(x)|^2) \le C^2 \|x\|^2`. Polarization turns $`L` into a positive
semidefinite Hermitian form on $`X`, the Hilbert space $`H` is the completion of $`X` for this form,
and $`S` is the extension of $`T` from the dense image of $`X`.

## Main declarations

* {forward}`ContinuousLinearMap.FactorsThroughHilbert`: factorization through a Hilbert space with
  cost at most $`C`.
* {forward}`ContinuousLinearMap.factorsThroughHilbert_def`,
  {forward}`ContinuousLinearMap.FactorsThroughHilbert.intro` and
  {forward}`ContinuousLinearMap.FactorsThroughHilbert.mono`: unfolding, introduction and
  monotonicity in the cost.
* {forward}`ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`: for a finite cost the
  quadratic test is necessary.
* {forward}`ContinuousLinearMap.factorsThroughHilbert_iff`: for a Banach target and a finite cost it
  is also sufficient.
* {forward}`ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`: for a Banach target and a finite
  cost, a factorization through a Hilbert space in any universe gives
  {forward (full := ContinuousLinearMap.FactorsThroughHilbert)}`FactorsThroughHilbert`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Vol. II,
  Section 7.3.a, pp. 89–94.
* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972).
-/

public section

noncomputable section

open RCLike
open scoped NNReal ENNReal InnerProductSpace

universe v

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type v} {Y : Type*} [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- {lean}`T` factors through a Hilbert space with cost at most {lean}`C`: $`T = S \circ R` for
bounded operators $`R : X \to H` and $`S : H \to Y` through a Hilbert space $`H` with
$`\|S\| \|R\| \le C`. The Hilbert space is taken in the universe of {lean}`X` for definiteness. For
a Banach target {lean}`Y` and a finite cost, a factorization through a Hilbert space in any universe
also gives this predicate ({forward}`ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`). -/
def FactorsThroughHilbert (T : X →L[𝕜] Y) (C : ℝ≥0∞) : Prop :=
  ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
    (R : X →L[𝕜] H) (S : H →L[𝕜] Y), S.comp R = T ∧ ‖S‖ₑ * ‖R‖ₑ ≤ C

/-- Unfolding {name}`ContinuousLinearMap.FactorsThroughHilbert`, for any cost
$`C : \mathbb{R}\ge0\infty` and any normed target. -/
theorem factorsThroughHilbert_def {T : X →L[𝕜] Y} {C : ℝ≥0∞} :
    T.FactorsThroughHilbert C ↔ ∃ (H : Type v) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H) (R : X →L[𝕜] H) (S : H →L[𝕜] Y),
      S.comp R = T ∧ ‖S‖ₑ * ‖R‖ₑ ≤ C :=
  Iff.rfl

/-- A factorization $`T = S \circ R` through a Hilbert space {lean}`H` in the universe of {lean}`X`
with $`\|S\| \|R\| \le C` witnesses {lean}`T.FactorsThroughHilbert C`. -/
theorem FactorsThroughHilbert.intro {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {T : X →L[𝕜] Y} {C : ℝ≥0∞} (R : X →L[𝕜] H) (S : H →L[𝕜] Y)
    (hT : S.comp R = T) (hC : ‖S‖ₑ * ‖R‖ₑ ≤ C) : T.FactorsThroughHilbert C :=
  ⟨H, inferInstance, inferInstance, inferInstance, R, S, hT, hC⟩

/-- Hilbert factorization with cost at most {lean}`C` gives Hilbert factorization with any larger
cost. -/
theorem FactorsThroughHilbert.mono {T : X →L[𝕜] Y} {C C' : ℝ≥0∞}
    (hT : T.FactorsThroughHilbert C) (hC : C ≤ C') : T.FactorsThroughHilbert C' := by
  obtain ⟨H, _, _, _, R, S, hSR, hcost⟩ := hT
  exact .intro R S hSR (hcost.trans hC)

/-- The quadratic test for an explicit factorization $`S \circ R` through a Hilbert space {lean}`H`
in any universe. -/
private lemma sum_norm_sq_comp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (R : X →L[𝕜] H) (S : H →L[𝕜] Y) {C : ℝ≥0} (hSR : ‖S‖ₑ * ‖R‖ₑ ≤ C) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (x : ι → X) (y : κ → X)
    (hxy : ∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) :
    ∑ j, ‖S (R (y j))‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have hSR' : ‖S‖ * ‖R‖ ≤ C := TauCeti.enorm_mul_enorm_le_coe_iff.1 hSR
  have key := TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le (𝕜 := 𝕜) (R ∘ x) (R ∘ y)
    fun z ↦ by simpa using hxy ((innerSL 𝕜 z).comp R)
  calc ∑ j, ‖S (R (y j))‖ ^ 2 ≤ ∑ j, ‖S‖ ^ 2 * ‖R (y j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
    _ = ‖S‖ ^ 2 * ∑ j, ‖R (y j)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖S‖ ^ 2 * ∑ i, ‖R (x i)‖ ^ 2 := by gcongr; exact key
    _ ≤ ‖S‖ ^ 2 * ∑ i, ‖R‖ ^ 2 * ‖x i‖ ^ 2 := by
        gcongr with i
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
    _ = (‖S‖ * ‖R‖) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by rw [mul_pow, mul_assoc, ← Finset.mul_sum]
    _ ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSR' 2)
          (Finset.sum_nonneg fun i _ ↦ by positivity)

/-- *The quadratic test is necessary for Hilbert factorization.* If {lean}`T` factors through a
Hilbert space with finite cost at most $`C : \mathbb{R}\ge0` and
$`\sum_j |f(y_j)|^2 \le \sum_i |f(x_i)|^2` for every functional $`f`, then
$`\sum_j \|T(y_j)\|^2 \le C^2 \sum_i \|x_i\|^2`. -/
theorem FactorsThroughHilbert.sum_norm_sq_le {T : X →L[𝕜] Y} {C : ℝ≥0}
    (hT : T.FactorsThroughHilbert C) {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → X)
    (y : κ → X) (hxy : ∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) :
    ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨H, _, _, _, R, S, rfl, hSR⟩ := hT
  exact sum_norm_sq_comp_le R S hSR x y hxy

/-- A copy of {lean}`X` on which the proof of
{forward}`ContinuousLinearMap.factorsThroughHilbert_iff` places the Hilbert seminorm of the
interpolating form. -/
private def Carrier (X : Type v) : Type v := X

/-- The quadratic test for finite tuples gives the same inequality for nonnegative combinations
of the squared moduli. -/
private lemma sum_le_of_test {T : X →L[𝕜] Y} {C : ℝ≥0}
    (htest : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (a b : X →₀ ℝ≥0) (hab : ∀ f : StrongDual 𝕜 X,
      (a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) :
    (a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2) ≤ b.sum fun z r ↦ (r : ℝ) * ((C : ℝ) ^ 2 * ‖z‖ ^ 2) := by
  obtain ⟨l, y, hy⟩ := Finsupp.exists_fin_sum_eq_sum_mul 𝕜 a
  obtain ⟨k, x, hx⟩ := Finsupp.exists_fin_sum_eq_sum_mul 𝕜 b
  have := htest k l x y fun f ↦ by
    have h₁ : ∑ m, ‖f (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hy (fun z ↦ ‖f z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq f)
    have h₂ : ∑ m, ‖f (x m)‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hx (fun z ↦ ‖f z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq f)
    rw [h₁, h₂, hab f]
  have h₁ : ∑ m, ‖T (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2 :=
    hy (fun z ↦ ‖T z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq T)
  have h₂ : ∑ m, ‖x m‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖z‖ ^ 2 :=
    hx (fun z ↦ ‖z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq (ContinuousLinearMap.id 𝕜 X))
  rw [h₁, h₂] at this
  refine this.trans_eq ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun z _ ↦ by ring

/-- *The interpolating functional.* Under the quadratic test, some linear functional $`L` on the
real span of the functions $`f \mapsto \|f(z)\|^2` on the dual satisfies
$`\|T(z)\|^2 \le L(\|\cdot\,(z)\|^2) \le C^2 \|z\|^2`. -/
private lemma exists_linearMap_sq_le {T : X →L[𝕜] Y} {C : ℝ≥0}
    (htest : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ∃ L : Submodule.span ℝ (Set.range fun z (f : StrongDual 𝕜 X) ↦ ‖f z‖ ^ 2) →ₗ[ℝ] ℝ,
      ∀ z : X, ‖T z‖ ^ 2 ≤ L ⟨_, Submodule.subset_span ⟨z, rfl⟩⟩ ∧
        L ⟨_, Submodule.subset_span ⟨z, rfl⟩⟩ ≤ (C : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  set q : X → StrongDual 𝕜 X → ℝ := fun z f ↦ ‖f z‖ ^ 2
  set V := Submodule.span ℝ (Set.range q)
  let qv : X → V := fun z ↦ ⟨q z, Submodule.subset_span ⟨z, rfl⟩⟩
  have hspan (v : V) : ∃ a b : X →₀ ℝ≥0,
      v = a.sum (fun z r ↦ (r : ℝ) • qv z) - b.sum (fun z r ↦ (r : ℝ) • qv z) := by
    refine TauCeti.exists_finsupp_sub_of_mem_span ?_
    have hrange : Set.range qv = ((↑) : V → StrongDual 𝕜 X → ℝ) ⁻¹' Set.range q := by
      ext w
      exact ⟨by rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩, by rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩⟩
    rw [hrange, Submodule.span_span_coe_preimage]
    trivial
  obtain ⟨L, hLlow, hLup⟩ := (TauCeti.exists_linearMap_sandwich_iff qv qv (fun z ↦ ‖T z‖ ^ 2)
    (fun z ↦ (C : ℝ) ^ 2 * ‖z‖ ^ 2) hspan).2 fun a b hab ↦ sum_le_of_test htest a b fun f ↦ by
      simpa [Finsupp.sum, qv, q] using congrArg (fun v : V ↦ (v : StrongDual 𝕜 X → ℝ) f) hab
  exact ⟨L, fun z ↦ ⟨hLlow z, hLup z⟩⟩

/-- *Completion of a dominating form.* For an operator {lean}`T` into a Banach space, if a Hermitian
sesquilinear form {lean}`a` on {lean}`X` satisfies
$`\|T(x)\|^2 \le \operatorname{re}(a(x, x)) \le C^2 \|x\|^2`, then {lean}`T` factors through the
completion of {lean}`X` for the seminorm $`\sqrt{\operatorname{re}(a(x, x))}` with cost at most
{lean}`C`. -/
private lemma factorsThroughHilbert_of_isSymm [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0)
    (a : X →ₗ⋆[𝕜] X →ₗ[𝕜] 𝕜) (ha : a.IsSymm)
    (hlow : ∀ x, ‖T x‖ ^ 2 ≤ re (a x x)) (hup : ∀ x, re (a x x) ≤ (C : ℝ) ^ 2 * ‖x‖ ^ 2) :
    T.FactorsThroughHilbert C := by
  -- The Hilbert seminorm lives on the copy `Carrier X`, which carries no norm of its own.
  let : AddCommGroup (Carrier X) := inferInstanceAs (AddCommGroup X)
  let : Module 𝕜 (Carrier X) := inferInstanceAs (Module 𝕜 X)
  let core : PreInnerProductSpace.Core 𝕜 (Carrier X) :=
    LinearMap.sesqFormCore (V := Carrier X) a ha fun x ↦ (sq_nonneg _).trans (hlow x)
  let : SeminormedAddCommGroup (Carrier X) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let : InnerProductSpace 𝕜 (Carrier X) := InnerProductSpace.ofCore core
  let toCarrier : X →ₗ[𝕜] Carrier X :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let R₀ : X →ₗ[𝕜] UniformSpace.Completion (Carrier X) :=
    (UniformSpace.Completion.toComplL :
      Carrier X →L[𝕜] UniformSpace.Completion (Carrier X)).toLinearMap ∘ₗ toCarrier
  have hR₀ (x : X) : ‖R₀ x‖ ^ 2 = re (a x x) := by
    -- `R₀ x` is the image of `x` in the completion; its squared norm is the form at `x`.
    change ‖((toCarrier x : Carrier X) : UniformSpace.Completion (Carrier X))‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe, @norm_sq_eq_re_inner 𝕜]
    -- The inner product of `Carrier X` is `core.inner`, which is `a` by `sesqFormCore_inner`.
    exact congrArg re (LinearMap.sesqFormCore_inner (V := Carrier X) a ha _ x x)
  have hdense : DenseRange R₀ := by
    -- `toCarrier` is the identity, so `R₀` is the inclusion into the completion.
    change DenseRange ((↑) : Carrier X → UniformSpace.Completion (Carrier X))
    exact UniformSpace.Completion.denseRange_coe
  have hbound (x : X) : ‖T x‖ ≤ 1 * ‖R₀ x‖ := by
    rw [one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hR₀]
    exact hlow x
  have hRbound (x : X) : ‖R₀ x‖ ≤ C * ‖x‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hR₀, mul_pow]
    exact hup x
  let R : X →L[𝕜] UniformSpace.Completion (Carrier X) := R₀.mkContinuous C hRbound
  let S : UniformSpace.Completion (Carrier X) →L[𝕜] Y := (T : X →ₗ[𝕜] Y).extendOfNorm R₀
  refine ⟨UniformSpace.Completion (Carrier X), inferInstance, inferInstance, inferInstance, R, S,
    ?_, ?_⟩
  · ext x
    exact LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ x
  · have hS : ‖S‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
    have hR : ‖R‖ ≤ C := LinearMap.mkContinuous_norm_le _ C.coe_nonneg _
    exact TauCeti.enorm_mul_enorm_le_coe_iff.2 <| by
      simpa using mul_le_mul hS hR (norm_nonneg _) zero_le_one

/-- *Hilbert factorization by a quadratic test.* A bounded operator into a Banach space factors
through a Hilbert space with finite cost at most $`C : \mathbb{R}\ge0` exactly when, for all finite
families $`x` and $`y`, $`\sum_j |f(y_j)|^2 \le \sum_i |f(x_i)|^2` for every functional $`f` implies
$`\sum_j \|T(y_j)\|^2 \le C^2 \sum_i \|x_i\|^2`. -/
theorem factorsThroughHilbert_iff [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0) :
    T.FactorsThroughHilbert C ↔ ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
  ⟨fun hT _ _ x y hxy ↦ hT.sum_norm_sq_le x y hxy, fun htest ↦ by
    obtain ⟨L, hL⟩ := exists_linearMap_sq_le htest
    obtain ⟨a, ha, h_re⟩ := LinearMap.exists_isSymm_re_apply_self_eq
      (fun f : StrongDual 𝕜 X ↦ (f : X →ₗ[𝕜] 𝕜)) L
    exact factorsThroughHilbert_of_isSymm T C a ha
      (fun x ↦ (h_re x).symm ▸ (hL x).1) fun x ↦ (h_re x).symm ▸ (hL x).2⟩

/-- *Hilbert factorization in any universe.* For a Banach target and a finite cost
$`C : \mathbb{R}\ge0`, a factorization $`T = S \circ R` through a Hilbert space {lean}`H` in any
universe with $`\|S\| \|R\| \le C` witnesses {lean}`T.FactorsThroughHilbert C`. -/
theorem FactorsThroughHilbert.of_comp_eq [CompleteSpace Y] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : X →L[𝕜] Y} {C : ℝ≥0} (R : X →L[𝕜] H) (S : H →L[𝕜] Y)
    (hT : S.comp R = T) (hC : ‖S‖ₑ * ‖R‖ₑ ≤ C) : T.FactorsThroughHilbert C :=
  (factorsThroughHilbert_iff T C).2 fun _ _ x y hxy ↦ hT ▸ sum_norm_sq_comp_le R S hC x y hxy

end ContinuousLinearMap
