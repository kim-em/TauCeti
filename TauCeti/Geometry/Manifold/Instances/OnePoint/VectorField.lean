/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic vector fields on the Riemann sphere

A vector field on the Riemann sphere {lean}`OnePoint ℂ` is a section $`X` of its holomorphic tangent
bundle; it is holomorphic when $`x \mapsto (x, X x)` is a holomorphic map into the tangent bundle.
In Mathlib the tangent space at $`x`, given by
{lean}`(TangentSpace (modelWithCornersSelf ℂ ℂ) : OnePoint ℂ → Type)`, is $`\mathbb{C}`, a
tangent vector at $`x` being read in the preferred chart at $`x`, so a vector field is a function
$`X` of type {lean}`OnePoint ℂ → ℂ`. This file shows that the holomorphic vector fields are exactly
the fields $`(a + b z + c z^2)\,\partial_z`: in the affine chart $`X` reads as a polynomial of
degree at most $`2`, and its value at $`\infty`, read in the inverted chart $`w = z^{-1}`, is $`-c`
({forward}`OnePoint.mdifferentiable_tangent_iff`). They form a complex vector space isomorphic to
the polynomials of degree less than $`3` ({forward}`OnePoint.holomorphicVectorFieldsEquiv`), of
complex dimension $`3` and real dimension $`6`.

The proof reads $`X` in the two charts. In the affine chart it is an entire function $`f`. In the
inverted chart the derivative of the transition $`z \mapsto z^{-1}` is $`-z^{-2}`, so $`X` reads
there as $`h w = -w^2 f(w^{-1})` for $`w \ne 0`, and $`h` is holomorphic at $`0`. Hence
$`f(z) = -z^2 h(z^{-1})` is $`O(|z|^2)` at infinity, and by Liouville's theorem for functions of
polynomial growth $`f` is a polynomial of degree at most $`2`. Conversely
$`-w^2 (a + b w^{-1} + c w^{-2}) = -(a w^2 + b w + c)` is entire.

The holomorphic vector fields form the Lie algebra of $`\operatorname{PSL}_2(\mathbb{C})`, and they
are the kernel of the Cauchy–Riemann operator $`\bar\partial` on $`TS^2`. Their real dimension $`6`
({forward}`OnePoint.finrank_real_holomorphicVectorFields`) agrees with the value
$`n \chi + 2 c_1 = 1 \cdot 2 + 2 \cdot 2` of the Riemann–Roch index formula. This file only computes
the dimension of the kernel: identifying it with the index also needs the vanishing of the cokernel
of $`\bar\partial` and the evaluation $`c_1(TS^2)[S^2] = 2`. The clutching form of that evaluation,
the clutching number $`2` of $`TS^2`, is
{name (scope := "TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Clutching")}`TauCeti.clutchingNumber_tangentSpace_riemannSphereSquare`;
neither the vanishing of the cokernel nor the comparison of the clutching number with the $`c_1` of
the index formula is proved here.

## Main declarations

* {forward}`OnePoint.polynomialVectorField`: the vector field $`p(z)\,\partial_z` of a polynomial
  $`p`, with value {forward_lean}`-(p : Polynomial ℂ).coeff 2` at $`\infty`.
* {forward}`OnePoint.mdifferentiable_tangent_iff`: a vector field is holomorphic exactly when it is
  $`p(z)\,\partial_z` for a polynomial $`p` of degree less than $`3`.
* {forward}`OnePoint.holomorphicVectorFields` and {forward}`OnePoint.holomorphicVectorFieldsEquiv`:
  the space of holomorphic vector fields and its isomorphism with {lean}`Polynomial.degreeLT ℂ 3`.
* {forward}`OnePoint.finrank_holomorphicVectorFields` and
  {forward}`OnePoint.finrank_real_holomorphicVectorFields`: complex dimension $`3` and real
  dimension $`6`.

## References

* Dusa McDuff and Dietmar Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Appendix C.1.
* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81,
  Springer, 1981, §1.5 (c).
-/

public section

open Bornology Bundle Filter Function Polynomial Set Topology

open scoped Manifold

noncomputable section

namespace OnePoint

/-! ### The tangent bundle read in the two charts -/

/-- A vector field on the Riemann sphere is holomorphic at a finite point {lean}`z₀` exactly when
its coefficient in the affine chart is complex differentiable at {lean}`z₀`. -/
theorem mdifferentiableAt_tangent_coe_iff (X : OnePoint ℂ → ℂ) (z₀ : ℂ) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) (z₀ : OnePoint ℂ) ↔
      DifferentiableAt ℂ (fun z : ℂ ↦ X z) z₀ := by
  refine (mdifferentiableAt_section_iff (IB := 𝓘(ℂ, ℂ)) (F := ℂ) (E := TangentSpace 𝓘(ℂ, ℂ))
    X).trans ?_
  rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm]
  refine Iff.of_eq (congrArg₂ _ (funext fun z ↦ ?_) (by simp [chartAt_coe]))
  have hz : (extChartAt 𝓘(ℂ, ℂ) (z₀ : OnePoint ℂ)).symm z = z := by simp [chartAt_coe]
  rw [Function.comp_apply, hz]
  exact trivializationAt_coe_apply_coe z₀ z (X z)

/-- The coefficient of a vector field on the Riemann sphere in the inverted chart: at $`w \ne 0` it
is $`-w^2 X(w^{-1})`, where $`z \mapsto X z` is the coefficient in the affine chart
({forward}`OnePoint.invChartCoeff_of_ne_zero`), and at $`w = 0` it is the value at $`\infty`
({forward}`OnePoint.invChartCoeff_zero`). -/
def invChartCoeff (X : OnePoint ℂ → ℂ) (w : ℂ) : ℂ :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (∞ : OnePoint ℂ)
    ⟨invChart.symm w, X (invChart.symm w)⟩).2

@[simp]
theorem invChartCoeff_zero (X : OnePoint ℂ → ℂ) : invChartCoeff X 0 = X ∞ := by
  rw [invChartCoeff, invChart_symm_zero]
  exact trivializationAt_infty_apply_infty _

theorem invChartCoeff_of_ne_zero (X : OnePoint ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    invChartCoeff X w = -w ^ 2 * X (w⁻¹ : ℂ) := by
  rw [invChartCoeff, invChart_symm_of_ne_zero hw, trivializationAt_infty_apply_coe (inv_ne_zero hw),
    inv_pow, inv_inv]

/-- A vector field on the Riemann sphere is holomorphic at $`\infty` exactly when its coefficient in
the inverted chart is complex differentiable at $`0`. -/
theorem mdifferentiableAt_tangent_infty_iff (X : OnePoint ℂ → ℂ) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) (∞ : OnePoint ℂ) ↔
      DifferentiableAt ℂ (invChartCoeff X) 0 := by
  refine (mdifferentiableAt_section_iff (IB := 𝓘(ℂ, ℂ)) (F := ℂ) (E := TangentSpace 𝓘(ℂ, ℂ))
    X).trans ?_
  have h0 : extChartAt 𝓘(ℂ, ℂ) (∞ : OnePoint ℂ) ∞ = 0 := by simp [chartAt_infty]
  rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm, h0]
  rfl

/-! ### Polynomial vector fields -/

/-- The vector field $`p(z)\,\partial_z` on the Riemann sphere attached to a polynomial $`p`: its
coefficient in the affine chart is $`p`, and its value at $`\infty`, read in the inverted chart, is
{forward_lean}`-(p : Polynomial ℂ).coeff 2`. For $`p = a + b z + c z^2` it is the holomorphic vector
field $`(a + b z + c z^2)\,\partial_z`, which reads as $`-(a w^2 + b w + c)\,\partial_w` in the
inverted chart $`w = z^{-1}`. -/
def polynomialVectorField : ℂ[X] →ₗ[ℂ] OnePoint ℂ → ℂ where
  toFun p x := x.elim (-p.coeff 2) p.eval
  map_add' p q := by
    funext x
    induction x using OnePoint.rec with
    | infty => simp [add_comm]
    | coe z => simp
  map_smul' c p := by
    funext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp [Polynomial.eval_smul, smul_eq_mul]

@[simp]
theorem polynomialVectorField_coe (p : ℂ[X]) (z : ℂ) :
    polynomialVectorField p z = p.eval z :=
  (rfl)

@[simp]
theorem polynomialVectorField_infty (p : ℂ[X]) :
    polynomialVectorField p ∞ = -p.coeff 2 :=
  (rfl)

theorem polynomialVectorField_injective : Injective polynomialVectorField := fun p q h ↦
  Polynomial.funext fun z ↦ by simpa using congrFun h z

/-- The inverted-chart coefficient of $`p(z)\,\partial_z` for $`p = a + b z + c z^2` is
$`-(a w^2 + b w + c)`. -/
@[simp]
theorem invChartCoeff_polynomialVectorField {p : ℂ[X]} (hp : p ∈ degreeLT ℂ 3) (w : ℂ) :
    invChartCoeff (polynomialVectorField p) w =
      -(p.coeff 0 * w ^ 2 + p.coeff 1 * w + p.coeff 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [invChartCoeff_of_ne_zero _ hw, polynomialVectorField_coe, eval_eq_sum_degreeLTEquiv hp]
  simp [Fin.sum_univ_three, degreeLTEquiv]
  field_simp
  ring

/-! ### Holomorphic vector fields -/

/-- *Holomorphic vector fields on the Riemann sphere.* A vector field {name}`X` on
{lean}`OnePoint ℂ` is holomorphic exactly when it is $`p(z)\,\partial_z` for a polynomial
$`p = a + b z + c z^2` of degree less than $`3`; at $`\infty` it then takes the value $`-c` in the
inverted chart. -/
theorem mdifferentiable_tangent_iff (X : OnePoint ℂ → ℂ) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) ↔
      ∃ p ∈ degreeLT ℂ 3, polynomialVectorField p = X := by
  have hsplit : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) ↔
      Differentiable ℂ (fun z : ℂ ↦ X z) ∧ DifferentiableAt ℂ (invChartCoeff X) 0 := by
    refine ⟨fun h ↦ ⟨fun z ↦ (mdifferentiableAt_tangent_coe_iff X z).1 (h z),
      (mdifferentiableAt_tangent_infty_iff X).1 (h ∞)⟩, fun ⟨hf, hh⟩ x ↦ ?_⟩
    induction x using OnePoint.rec with
    | infty => exact (mdifferentiableAt_tangent_infty_iff X).2 hh
    | coe z => exact (mdifferentiableAt_tangent_coe_iff X z).2 (hf z)
  rw [hsplit]
  constructor
  · rintro ⟨hf, hh⟩
    -- In the affine chart `X z = -z² h(z⁻¹)`, which is `O(|z|²)` since `h` is continuous at `0`.
    have hbound : (fun z ↦ invChartCoeff X z⁻¹) =O[cobounded ℂ] (fun _ ↦ (1 : ℂ)) :=
      (hh.continuousAt.tendsto.comp tendsto_inv₀_cobounded).isBigO_one ℂ
    have hgrowth : (fun z : ℂ ↦ X z) =O[cobounded ℂ] (· ^ 2) := by
      refine ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ 2) _).neg_left.mul hbound).congr' ?_ ?_
      · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
        rw [invChartCoeff_of_ne_zero _ (inv_ne_zero hz), inv_inv]
        field_simp
      · filter_upwards with z using mul_one _
    obtain ⟨p, hpn, hp⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow hgrowth
    have hp' (z : ℂ) : X z = p.eval z := congrFun hp z
    have hpmem : p ∈ degreeLT ℂ 3 := mem_degreeLT.2 <| degree_le_natDegree.trans_lt
      (by exact_mod_cast (show p.natDegree < 3 by omega) : (p.natDegree : WithBot ℕ) < 3)
    refine ⟨p, hpmem, funext fun x ↦ ?_⟩
    induction x using OnePoint.rec with
    | coe z => exact (hp' z).symm
    | infty =>
      -- The value at `∞` is the limit of `h w = -(a w² + b w + c)` as `w → 0`.
      have hq : Continuous fun w : ℂ ↦ -(p.coeff 0 * w ^ 2 + p.coeff 1 * w + p.coeff 2) := by
        fun_prop
      have heq : invChartCoeff X =ᶠ[𝓝[≠] 0]
          fun w ↦ -(p.coeff 0 * w ^ 2 + p.coeff 1 * w + p.coeff 2) := by
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
        rw [invChartCoeff_of_ne_zero _ hw, hp', eval_eq_sum_degreeLTEquiv hpmem]
        simp [Fin.sum_univ_three, degreeLTEquiv]
        field_simp
        ring
      have h0 := tendsto_nhds_unique
        (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((hq.tendsto 0).mono_left nhdsWithin_le_nhds).congr' heq.symm)
      rw [polynomialVectorField_infty, ← invChartCoeff_zero X, h0]
      simp
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun z ↦ by simpa using p.differentiable z, ?_⟩
    rw [funext (invChartCoeff_polynomialVectorField hp)]
    fun_prop

/-- The complex vector space of *holomorphic vector fields* on the Riemann sphere: the vector
fields {name}`X` for which $`x \mapsto (x, X x)` is a holomorphic map into the tangent bundle. -/
def holomorphicVectorFields : Submodule ℂ (OnePoint ℂ → ℂ) where
  carrier := {X | MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
    (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ)))}
  add_mem' hX hY := mdifferentiable_add_section hX hY
  zero_mem' := mdifferentiable_zeroSection ℂ (TangentSpace 𝓘(ℂ, ℂ))
  smul_mem' _ _ hX := mdifferentiable_smul_const_section hX

theorem mem_holomorphicVectorFields {X : OnePoint ℂ → ℂ} :
    X ∈ holomorphicVectorFields ↔ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℂ, ℂ) (OnePoint ℂ))) :=
  (Iff.rfl)

/-- The holomorphic vector fields are the images of the polynomials of degree less than $`3`. -/
theorem holomorphicVectorFields_eq_map :
    holomorphicVectorFields = (degreeLT ℂ 3).map polynomialVectorField := by
  ext X
  rw [mem_holomorphicVectorFields, mdifferentiable_tangent_iff, Submodule.mem_map]

/-- The holomorphic vector fields on the Riemann sphere are the fields
$`(a + b z + c z^2)\,\partial_z`: the space they form is isomorphic to the space of polynomials of
degree less than $`3`. -/
def holomorphicVectorFieldsEquiv : holomorphicVectorFields ≃ₗ[ℂ] degreeLT ℂ 3 :=
  (LinearEquiv.ofEq _ _ holomorphicVectorFields_eq_map).trans
    (Submodule.equivMapOfInjective _ polynomialVectorField_injective _).symm

/-- The holomorphic vector field corresponding to a polynomial of degree less than $`3` is its
polynomial vector field. -/
@[simp]
theorem coe_holomorphicVectorFieldsEquiv_symm_apply (p : degreeLT ℂ 3) :
    (holomorphicVectorFieldsEquiv.symm p : OnePoint ℂ → ℂ) = polynomialVectorField p := by
  simp [holomorphicVectorFieldsEquiv]

/-- The polynomial corresponding to a holomorphic vector field is its coefficient in the affine
chart. -/
@[simp]
theorem eval_holomorphicVectorFieldsEquiv_apply (X : holomorphicVectorFields) (z : ℂ) :
    (holomorphicVectorFieldsEquiv X : ℂ[X]).eval z = (X : OnePoint ℂ → ℂ) z := by
  conv_rhs => rw [← holomorphicVectorFieldsEquiv.symm_apply_apply X]
  rw [coe_holomorphicVectorFieldsEquiv_symm_apply, polynomialVectorField_coe]

/-- The holomorphic vector fields on the Riemann sphere form a finite-dimensional complex vector
space. -/
instance : FiniteDimensional ℂ holomorphicVectorFields :=
  (holomorphicVectorFieldsEquiv.trans (degreeLTEquiv ℂ 3)).symm.finiteDimensional

/-- The holomorphic vector fields on the Riemann sphere form a complex vector space of
dimension $`3`. -/
theorem finrank_holomorphicVectorFields : Module.finrank ℂ holomorphicVectorFields = 3 := by
  rw [holomorphicVectorFieldsEquiv.finrank_eq, (degreeLTEquiv ℂ 3).finrank_eq,
    Module.finrank_fin_fun]

/-- The holomorphic vector fields on the Riemann sphere form a real vector space of dimension $`6`,
the real dimension of $`\operatorname{PSL}_2(\mathbb{C})`. -/
theorem finrank_real_holomorphicVectorFields : Module.finrank ℝ holomorphicVectorFields = 6 := by
  rw [finrank_real_of_complex, finrank_holomorphicVectorFields]

end OnePoint
