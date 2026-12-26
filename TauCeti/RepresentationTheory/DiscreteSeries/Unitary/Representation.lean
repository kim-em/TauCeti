/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary representations of $`U(J)`, derived actions and coefficient maps

Let $`J` be a complex matrix, $`U(J)` = {name}`Matrix.unitaryGroupOf` $`J` its unitary group and
$`\mathfrak{u}(J)` = {name}`Matrix.unitaryLieAlgebraOf` $`J` its Lie algebra, with exponential
{name}`TauCeti.expU`. A representation of $`U(J)` is a monoid homomorphism $`\pi` from $`U(J)` to
the bounded operators on a complex normed space $`X`, which need not be complete; a
$`\mathfrak{gl}_n`-module is a Lie homomorphism $`\rho` from the $`n \times n` complex matrices to
$`\operatorname{End}_{\mathbb{C}}(M)`, with the commutator bracket on both sides.

* {forward}`TauCeti.DiscreteSeries.IsUnitaryRep` A π B: $`\pi` is strongly continuous, the bounded
  sesquilinear form $`B` is hermitian, positive definite and $`\pi`-invariant, and
  $`\|\pi g\| \le C\|g\|^A` for the operator norm $`\|g\|` of the matrix $`g`.
* {forward}`TauCeti.DiscreteSeries.IsDerivedAction` π ι ρ: $`\rho` is the derivative of $`\pi` along
  a linear map $`\iota : M \to X`, that is
  $`\frac{d}{dt} \pi(\exp(tY))(\iota(v)) = \iota(\rho(Y)(v))` at $`t = 0` for
  $`Y \in \mathfrak{u}(J)`.
* {forward}`TauCeti.DiscreteSeries.IsCoeffMap` ρ c: maps $`c g : M \to X` form a coefficient map for
  $`\rho`, that is $`\frac{d}{dt} c(g \exp(tY))(v) = c(g \exp(tY))(\rho(Y)(v))` for all $`g`, $`Y`,
  $`v` and $`t`.

The operator $`\pi(f) = \int f(g)\, \pi(g)\, d\mu(g)` is the pointwise integral
{name}`ContinuousLinearMap.pointwiseIntegral` of μ and fun g ↦ f g • π g.

These notions relate unitary representations of $`U(J)` to functions on $`U(J)`. The coefficient
maps $`g \mapsto \varphi \circ \pi g \circ \iota` of a vector that is of highest weight for the
maximal compact subgroup are holomorphic of a fixed weight, and the operators $`\pi(f)` for test
functions $`f` on $`U(J)` are used to show that a representation vanishes when its coefficients are
orthogonal to these functions.

## Main results

* {forward}`TauCeti.DiscreteSeries.isDerivedAction_iff`,
  {forward}`TauCeti.DiscreteSeries.isCoeffMap_iff`: the defining differential equations of derived
  actions and coefficient maps.
* {forward}`TauCeti.DiscreteSeries.IsUnitaryRep.apply_apply_eq_inv`: the adjoint of $`\pi g` for
  $`B` is $`\pi g^{-1}`.
* {forward}`TauCeti.DiscreteSeries.IsDerivedAction.isCoeffMap`: if $`\rho` is the derivative of
  $`\pi` along $`\iota`, then $`g \mapsto \varphi \circ \pi g \circ \iota` is a coefficient map for
  every bounded linear map $`\varphi`.
* {forward}`TauCeti.DiscreteSeries.isCoeffMap_mulVecLin`: the defining representation
  $`g \mapsto (v \mapsto g v)` is a coefficient map for the $`\mathfrak{gl}_n`-module
  $`n \to \mathbb{C}` with $`Y` acting by $`v \mapsto Y v`.
* {forward}`TauCeti.DiscreteSeries.integrable_smul_apply_of_norm_le`: for a strongly continuous
  representation with $`\|\pi g\| \le C \|g\|^A`, the integrands $`g \mapsto f(g) \cdot \pi g x` of
  $`\pi(f) x` are integrable as soon as $`f(g) \|g\|^A` is.
  {forward}`TauCeti.DiscreteSeries.IsUnitaryRep.integrable_smul_apply` is the case of a unitary
  representation of exponent $`A`.
* {forward}`TauCeti.DiscreteSeries.map_pointwiseIntegral_of_norm_le`: under the same hypotheses, a
  bounded linear map $`T` takes $`\pi(f) x` to $`\int f(g) \cdot T(\pi g x)\, d\mu`;
  {forward}`TauCeti.DiscreteSeries.IsUnitaryRep.map_pointwiseIntegral` is the unitary case.

## Provenance

Adapted from the source's predicate New.IsUnitaryRep, the source's predicate New.IsDerivedAction and
the source's predicate New.GlModule.IsCoeffMap in
[src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean][RepresentationsAndCasimirs], the
source's lemma New.IsDerivedAction.isCoeffMap and the source's lemma
New.IsUnitaryRep.form_apply_eq_form_inv_apply in
[src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean][HighestVectorsAndFiltration], and
the source's lemma New.integrable_smul_rep and the source's lemma New.map_integratedRep in
[src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean][KernelFixes], of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The group is {name}`Matrix.unitaryGroupOf` $`J` for an
arbitrary matrix $`J` rather than the sign-matrix group of the source, the $`\mathfrak{gl}_n`-module
is a bare Lie homomorphism rather than the source's bundled GlModule structure, and $`\pi(f)` is the
general {name}`ContinuousLinearMap.pointwiseIntegral` for an arbitrary measure on an arbitrary
measurable space, rather than the source's integrated representation New.integratedRep for the Haar
measure.

[RepresentationsAndCasimirs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean
[HighestVectorsAndFiltration]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean
[KernelFixes]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries

section Defs

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]

variable (A : ℕ) (π : Matrix.unitaryGroupOf J →* X →L[ℂ] X) (B : X →L⋆[ℂ] X →L[ℂ] ℂ) in
/-- A *unitary representation of exponent {lean}`A`* of $`U(J)` on a normed space {lean}`X`:
{lean}`π` is strongly continuous, the bounded sesquilinear form {lean}`B` is hermitian, positive
definite and {lean}`π`-invariant, and $`\|\pi g\| \le C \|g\|^A` for some constant $`C`, with
$`\|g\|` the operator norm of the matrix $`g`. The space {lean}`X` need not be complete for
{lean}`B`, and $`\pi g` need not be an isometry of the norm of {lean}`X`. -/
structure IsUnitaryRep : Prop where
  /-- {lean}`π` is strongly continuous: each orbit map $`g \mapsto \pi g x` is continuous. -/
  continuous (x : X) : Continuous fun g ↦ π g x
  /-- The form {lean}`B` is invariant under {lean}`π`. -/
  invariant (g : Matrix.unitaryGroupOf J) (x y : X) : B (π g x) (π g y) = B x y
  /-- The form {lean}`B` is hermitian. -/
  conj_symm (x y : X) : starRingEnd ℂ (B x y) = B y x
  /-- The form {lean}`B` is positive definite. -/
  pos (x : X) (hx : x ≠ 0) : 0 < (B x x).re
  /-- Polynomial growth: $`\|\pi g\| \le C \|g\|^A` for a constant $`C`. -/
  growth : ∃ C : ℝ, ∀ g : Matrix.unitaryGroupOf J,
    ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A

variable (π : Matrix.unitaryGroupOf J →* X →L[ℂ] X) (ι : M →ₗ[ℂ] X)
  (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) in
/-- The $`\mathfrak{gl}_n`-module {lean}`ρ` on {lean}`M` is the *derivative of {lean}`π` along
$`\iota : M \to X`*: for every $`Y` in the Lie algebra $`\mathfrak{u}(J)` and $`v \in M`, the curve
$`t \mapsto \pi(\exp(tY))(\iota(v))` has derivative $`\iota(\rho(Y)(v))` at $`t = 0`. -/
def IsDerivedAction : Prop :=
  ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M),
    HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0

variable (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (c : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X) in
/-- Linear maps $`c g : M \to X`, for $`g \in U(J)`, form a *coefficient map* for the
$`\mathfrak{gl}_n`-module {lean}`ρ`: for all $`g \in U(J)`, $`Y \in \mathfrak{u}(J)`, $`v \in M` and
$`t : \mathbb{R}`, the curve $`s \mapsto c(g \exp(sY))(v)` has derivative
$`c(g \exp(tY))(\rho(Y)(v))` at $`t`. -/
def IsCoeffMap : Prop :=
  ∀ (g : Matrix.unitaryGroupOf J) (Y : Matrix.unitaryLieAlgebraOf J) (v : M) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t

section Unfold

variable {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {ι : M →ₗ[ℂ] X}
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {c : Matrix.unitaryGroupOf J → M →ₗ[ℂ] X}

/-- Unfolding {name}`IsDerivedAction`: $`t \mapsto \pi(\exp(tY))(\iota(v))` has derivative
$`\iota(\rho(Y)(v))` at $`0` for all $`Y \in \mathfrak{u}(J)` and $`v \in M`. -/
theorem isDerivedAction_iff : IsDerivedAction π ι ρ ↔
    ∀ (Y : Matrix.unitaryLieAlgebraOf J) (v : M),
      HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0 :=
  Iff.rfl

/-- Unfolding {name}`IsCoeffMap`: $`s \mapsto c(g \exp(sY))(v)` has derivative
$`c(g \exp(tY))(\rho(Y)(v))` at $`t` for all $`g \in U(J)`, $`Y \in \mathfrak{u}(J)`, $`v \in M` and
$`t : \mathbb{R}`. -/
theorem isCoeffMap_iff : IsCoeffMap ρ c ↔
    ∀ (g : Matrix.unitaryGroupOf J) (Y : Matrix.unitaryLieAlgebraOf J) (v : M) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t :=
  Iff.rfl

end Unfold

end Defs

section Basic

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The adjoint of {lean}`π g` for the invariant form {lean}`B` is {lean}`π g⁻¹`. -/
theorem IsUnitaryRep.apply_apply_eq_inv (hπ : IsUnitaryRep A π B)
    (g : Matrix.unitaryGroupOf J) (x y : X) : B x (π g y) = B (π g⁻¹ x) y := by
  rw [← hπ.invariant g (π g⁻¹ x) y, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
    map_one, one_apply_eq_self]

/-- If {lean}`ρ` is the derivative of {lean}`π` along {lean}`ι`, then
$`g \mapsto \varphi \circ \pi g \circ \iota` is a coefficient map for {lean}`ρ`, for every bounded
linear map $`\varphi : X \to H`. -/
theorem IsDerivedAction.isCoeffMap (hd : IsDerivedAction π ι ρ) (φ : X →L[ℂ] H) :
    IsCoeffMap ρ fun g ↦ (φ ∘L π g).toLinearMap ∘ₗ ι := by
  refine isCoeffMap_iff.2 fun g Y v t ↦ ?_
  -- Move the base point of the derivative at `0` to `t` with the one-parameter group law.
  have h_shift : HasDerivAt (fun s : ℝ ↦ π (expU ((s - t) • Y)) (ι v)) (ι (ρ Y v)) t := by
    have h := isDerivedAction_iff.1 hd Y v
    rw [← sub_self t] at h
    exact h.comp_sub_const t t
  have h_fun (s : ℝ) : (φ ∘L π (g * expU (s • Y))) (ι v) =
      (φ ∘L π (g * expU (t • Y))) (π (expU ((s - t) • Y)) (ι v)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← mul_apply_eq_comp, ← map_mul, mul_assoc, ← TauCeti.expU_add_smul,
      add_sub_cancel]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (((φ ∘L π (g * expU (t • Y))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    h_shift).congr_of_eventuallyEq (.of_forall h_fun)

end Basic

section DefiningRep

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- The defining representation gives a coefficient map: $`g \mapsto (v \mapsto g v)` is a
coefficient map for the $`\mathfrak{gl}_n`-module $`n \to \mathbb{C}` on which {lean}`Y` acts by
$`v \mapsto Y v`. -/
theorem isCoeffMap_mulVecLin :
    IsCoeffMap (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toAlgHom.toLieHom
      fun g : Matrix.unitaryGroupOf J ↦ ((g : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
  refine isCoeffMap_iff.2 fun g Y v t ↦ ?_
  -- Apply the linear map `M ↦ M *ᵥ v` to the derivative of `s ↦ g * expU (s • Y)`.
  let L : Matrix n n ℂ →ₗ[ℝ] n → ℂ :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M v }
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
    (TauCeti.hasDerivAt_const_mul_expU_smul_const Y g t)
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk,
    AddHom.coe_mk] at h
  simp only [AlgHom.toLieHom_apply, AlgEquiv.coe_toAlgHom,
    Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  exact h

end DefiningRep

section Integrated

open scoped Matrix.Norms.L2Operator

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [MeasurableSpace (Matrix.unitaryGroupOf J)] [OpensMeasurableSpace (Matrix.unitaryGroupOf J)]
  {A : ℕ} {C : ℝ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  {μ : Measure (Matrix.unitaryGroupOf J)} {f : Matrix.unitaryGroupOf J → ℂ}

/-- For a strongly continuous representation of $`U(J)` with $`\|\pi g\| \le C \|g\|^A` for all
$`g`, if $`g \mapsto f(g) \|g\|^A` is integrable then so is each $`g \mapsto f g \cdot \pi g x`. -/
theorem integrable_smul_apply_of_norm_le (hcont : ∀ x, Continuous fun g ↦ π g x)
    (hC : ∀ g, ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    Integrable (fun g ↦ f g • π g x) μ := by
  by_cases hpos : ∀ g : Matrix.unitaryGroupOf J, 0 < ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A
  swap
  · -- Some `‖g₀‖ ^ A` vanishes (this happens for empty `n` and `A ≠ 0`). Then the growth bound
    -- gives `π g₀ = 0`, hence `π g = π (g g₀⁻¹) π g₀ = 0` for every `g`.
    push Not at hpos
    obtain ⟨g₀, hg₀⟩ := hpos
    have h₀ : π g₀ = 0 := by
      refine norm_le_zero_iff.1 ((hC g₀).trans ?_)
      rw [le_antisymm hg₀ (by positivity), mul_zero]
    have hπ₀ (g : Matrix.unitaryGroupOf J) : π g = 0 := by
      rw [← inv_mul_cancel_right g g₀, map_mul, h₀, mul_zero]
    simp [hπ₀]
  -- The integrand is `f g * ‖g‖ ^ A` times `(‖g‖ ^ A)⁻¹ • π g x`, which is bounded by `C ‖x‖`.
  have : SecondCountableTopology (Matrix.unitaryGroupOf J) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have h_cont : Continuous fun g : Matrix.unitaryGroupOf J ↦
      ((‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A : ℝ) : ℂ)⁻¹ • π g x :=
    (Complex.continuous_ofReal.comp ((Units.continuous_val.comp continuous_induced_dom).norm.pow
      A)).inv₀ (fun g ↦ Complex.ofReal_ne_zero.2 (hpos g).ne') |>.smul (hcont x)
  have h_bound (g : Matrix.unitaryGroupOf J) :
      ‖((‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A : ℝ) : ℂ)⁻¹ • π g x‖ ≤ C * ‖x‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos g).le,
      inv_mul_le_iff₀ (hpos g)]
    calc ‖π g x‖ ≤ ‖π g‖ * ‖x‖ := (π g).le_opNorm x
      _ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A * ‖x‖ := by gcongr; exact hC g
      _ = _ := by ring
  refine (hf.smul_bdd _ h_cont.aestronglyMeasurable (.of_forall h_bound)).congr
    (.of_forall fun g ↦ ?_)
  simp only [Pi.smul_apply', smul_smul]
  rw [mul_assoc, ← Complex.ofReal_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hpos g).ne'),
    mul_one]

/-- For a unitary representation of exponent {lean}`A` of $`U(J)`, if $`g \mapsto f(g) \|g\|^A` is
integrable then so is each $`g \mapsto f g \cdot \pi g x`. -/
theorem IsUnitaryRep.integrable_smul_apply (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    Integrable (fun g ↦ f g • π g x) μ := by
  obtain ⟨C, hC⟩ := hπ.growth
  exact integrable_smul_apply_of_norm_le hπ.continuous hC hf x

/-- A bounded linear map {lean}`T` takes $`\pi(f) x = \int f(g) \cdot \pi g x \, d\mu(g)` to
$`\int f(g) \cdot T(\pi g x)\, d\mu(g)`, for a strongly continuous representation of $`U(J)` on a
Banach space with $`\|\pi g\| \le C \|g\|^A` for all $`g`, and $`g \mapsto f(g) \|g\|^A` integrable.
-/
theorem map_pointwiseIntegral_of_norm_le [CompleteSpace X] [CompleteSpace Y]
    (hcont : ∀ x, Continuous fun g ↦ π g x)
    (hC : ∀ g, ‖π g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ)
    (T : X →L[ℂ] Y) (x : X) :
    T (ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x) =
      ∫ g, f g • T (π g x) ∂μ := by
  simpa using
    ContinuousLinearMap.map_pointwiseIntegral (F := fun g ↦ f g • π g)
      (integrable_smul_apply_of_norm_le hcont hC hf) T x

/-- A bounded linear map {lean}`T` takes $`\pi(f) x = \int f(g) \cdot \pi g x \, d\mu(g)` to
$`\int f(g) \cdot T(\pi g x)\, d\mu(g)`, for a unitary representation of exponent {lean}`A` on a
Banach space and $`g \mapsto f(g) \|g\|^A` integrable. -/
theorem IsUnitaryRep.map_pointwiseIntegral [CompleteSpace X] [CompleteSpace Y]
    (hπ : IsUnitaryRep A π B)
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ)
    (T : X →L[ℂ] Y) (x : X) :
    T (ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x) =
      ∫ g, f g • T (π g x) ∂μ := by
  obtain ⟨C, hC⟩ := hπ.growth
  exact map_pointwiseIntegral_of_norm_le hπ.continuous hC hf T x

end Integrated

end TauCeti.DiscreteSeries
