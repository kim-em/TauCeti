/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.LinearAlgebra.Prod.Diagonal
public import TauCeti.Geometry.Symplectic.Cotangent.Basic
public import TauCeti.Geometry.Symplectic.Duality
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# The linear diagonal chart and the Cayley transform of linear symplectic maps

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space. On $`V \times V` take the
form $`\operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega`,
$`((u, v), (u', v')) \mapsto \omega(v, v') - \omega(u, u')`, the negative of the twisted product
form {name}`TauCeti.SymplecticForm.twistedProd` applied to ω and ω. Both forms have the same
isotropic and Lagrangian subspaces, and the graph of an endomorphism $`h` is isotropic for them
exactly when $`h` preserves $`\omega`
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Constructions")}`TauCeti.SymplecticForm.isIsotropic_graph_iff`).
The *diagonal chart*

$`(u, v) \mapsto ((u + v) / 2, \omega(\cdot, v - u))`

({forward}`TauCeti.SymplecticForm.diagonalChart`) is a linear symplectomorphism from $`V \times V`
with this form onto the linear cotangent space $`V \times V^*` with its canonical form
$`\beta(a) - \alpha(b)`
({forward}`TauCeti.SymplecticForm.cotangentSymplecticForm_diagonalChart_diagonalChart`). It carries
the diagonal onto the zero section and the antidiagonal onto the cotangent fibre. Its second
component $`\omega(\cdot, v - u)` only depends on $`(u, v)` modulo the diagonal: it identifies the
normal space of the diagonal with $`V^*` by $`[(u, v)] \mapsto \omega(\cdot, v - u)`. This is the
linear model, at a point $`(x, x)`, of the Weinstein chart of the diagonal of
$`(M \times M, \operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega)` for a symplectic
manifold $`(M, \omega)`, in which symplectomorphisms near the identity become closed one-forms; the
order $`v - u` fixes the sign of the flux of a path of such maps.

The chart turns graphs of endomorphisms into graphs of maps $`V \to V^*`, through the Cayley
transform. For an endomorphism $`h` with $`1 + h` invertible, let

$`C = (1 - h)(1 + h)^{-1}` ({name}`TauCeti.cayleyCoord` applied to $`1` and $`h`).

The chart carries the graph of $`h` onto the graph of $`a \mapsto \omega(2 C a, \cdot)`
({forward}`TauCeti.SymplecticForm.map_diagonalChart_graph`). Since the chart is symplectic and the
graph of a map $`A : V \to V^*` is isotropic exactly when $`A` is symmetric
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Graph")}`TauCeti.isIsotropic_cotangent_graph_iff`),
$`h` preserves $`\omega` exactly when $`a \mapsto \omega(C a, \cdot)` is symmetric, that is when
$`C` is skew-adjoint for $`\omega`, an element of the symplectic Lie algebra $`sp(V, \omega)`. The
Cayley transform is an involution on the elements $`x` with $`1 + x` invertible
({name}`TauCeti.cayleyCoord_one_cayleyCoord_one`), so it exchanges the linear symplectic maps $`h`
with $`1 + h` invertible and the elements $`X` of $`sp(V, \omega)` with $`1 + X` invertible. Both
statements hold for any bilinear form over a commutative ring, the first when $`2` is invertible,
and are proved directly in that generality
({name (scope := "TauCeti.LinearAlgebra.BilinearForm.Cayley")}`LinearMap.BilinForm.cayleyCoord_one_mem_skewAdjointLieSubalgebra_iff_isOrthogonal`,
{name (scope := "TauCeti.LinearAlgebra.BilinearForm.Cayley")}`LinearMap.BilinForm.isOrthogonal_cayleyCoord_one`).
This is the linear form of the statement that the graph of a map near the identity is Lagrangian
exactly when the one-form it corresponds to in the Weinstein chart is closed.

To first order, for $`h = 1 + \varepsilon Y`, the Cayley transform is
$`C = -\varepsilon Y / 2 + O(\varepsilon^2)`, and the chart sends the graph of $`h` to the graph of
$`a \mapsto -\omega(\varepsilon Y a, \cdot) = \omega(\cdot, \varepsilon Y a)`.

## Main definitions

* {forward}`TauCeti.SymplecticForm.diagonalChart`: the linear isomorphism
  $`(u, v) \mapsto ((u + v) / 2, \omega(\cdot, v - u))` from $`V \times V` onto $`V \times V^*`.

## Main results

* {forward}`TauCeti.SymplecticForm.isSymplectomorphism_diagonalChart`: the chart is a
  symplectomorphism from $`\operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega` to the
  canonical form of $`V \times V^*`.
* {forward}`TauCeti.SymplecticForm.map_diagonalChart_graph_id`,
  {forward}`TauCeti.SymplecticForm.map_diagonalChart_graph_neg_id`: the diagonal goes to the zero
  section and the antidiagonal to the cotangent fibre.
* {forward}`TauCeti.SymplecticForm.map_diagonalChart_graph`: the graph of $`h` goes to the graph of
  $`a \mapsto \omega(2 C a, \cdot)` for the Cayley transform $`C` of $`h`.
* {forward}`TauCeti.SymplecticForm.diagonalChart_symm_apply`,
  {forward}`TauCeti.SymplecticForm.diagonalChart_symm_apply_flip`: the inverse chart sends
  $`(a, \alpha)` to $`(a - w / 2, a + w / 2)` for the vector $`w`, the image of $`\alpha` under the
  inverse ({name}`LinearEquiv.symm`) of {name}`TauCeti.SymplecticForm.rightDualEquiv` for ω, with
  $`\omega(\cdot, w) = \alpha`.

## References

* A. Weinstein, _Symplectic manifolds and their Lagrangian submanifolds_, Advances in
  Mathematics 6 (1971), 329–346.
* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 10 (the flux homomorphism and the Weinstein chart of the diagonal).
-/

public section

open LinearMap

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- *The linear diagonal chart* $`(u, v) \mapsto ((u + v) / 2, \omega(\cdot, v - u))`, a linear
isomorphism of $`V \times V` with the linear cotangent space $`V \times V^*`. It is a
symplectomorphism from the form $`\operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega` to
the canonical form of $`V \times V^*`
({forward}`TauCeti.SymplecticForm.isSymplectomorphism_diagonalChart`). It is built from the
polarization coordinates $`(u, v) \mapsto ((u - v) / 2, (u + v) / 2)` of
{name}`TauCeti.antidiagDiagEquiv`, followed by $`x \mapsto \omega(\cdot, -2 x)` on the antidiagonal
coordinate. -/
noncomputable def diagonalChart : (V × V) ≃ₗ[ℝ] V × Module.Dual ℝ V :=
  ((antidiagDiagEquiv ℝ V).symm.trans (LinearEquiv.prodComm ℝ V V)).trans
    ((LinearEquiv.refl ℝ V).prodCongr
      ((LinearEquiv.smulOfNeZero ℝ V (-2) (by norm_num)).trans ω.rightDualEquiv))

/-- The diagonal chart sends $`(u, v)` to $`((u + v) / 2, \omega(\cdot, v - u))`. -/
theorem diagonalChart_apply (p : V × V) :
    ω.diagonalChart p = ((2 : ℝ)⁻¹ • (p.1 + p.2), ω.toBilinForm.flip (p.2 - p.1)) := by
  simp only [diagonalChart, LinearEquiv.trans_apply, antidiagDiagEquiv_symm_apply,
    LinearEquiv.prodComm_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearEquiv.smulOfNeZero_apply, rightDualEquiv_apply, invOf_eq_inv, Prod.swap_prod_mk,
    smul_smul]
  congr 2
  module

/-- The base point of the image of $`(u, v)` is the midpoint $`(u + v) / 2`. -/
@[simp]
theorem diagonalChart_apply_fst (p : V × V) :
    (ω.diagonalChart p).1 = (2 : ℝ)⁻¹ • (p.1 + p.2) := by
  rw [diagonalChart_apply]

/-- The covector of the image of $`(u, v)` is $`\omega(\cdot, v - u)`. -/
@[simp]
theorem diagonalChart_apply_snd_apply (p : V × V) (w : V) :
    (ω.diagonalChart p).2 w = ω w (p.2 - p.1) := by
  rw [diagonalChart_apply, LinearMap.BilinForm.flip_apply]

/-- The inverse of the diagonal chart sends $`(a, \alpha)` to $`(a - w / 2, a + w / 2)`, where $`w`,
the image of $`\alpha` under the inverse ({name}`LinearEquiv.symm`) of
{name}`TauCeti.SymplecticForm.rightDualEquiv` for ω, is the vector with
$`\omega(\cdot, w) = \alpha`, which exists and is unique since {lean}`ω` is nondegenerate and
{lean}`V` finite-dimensional. -/
theorem diagonalChart_symm_apply (a : V) (α : Module.Dual ℝ V) :
    ω.diagonalChart.symm (a, α) =
      (a - (2 : ℝ)⁻¹ • ω.rightDualEquiv.symm α, a + (2 : ℝ)⁻¹ • ω.rightDualEquiv.symm α) := by
  rw [LinearEquiv.symm_apply_eq, diagonalChart_apply, ← rightDualEquiv_apply]
  congr 1
  · module
  · set w := ω.rightDualEquiv.symm α
    rw [show a + (2 : ℝ)⁻¹ • w - (a - (2 : ℝ)⁻¹ • w) = w by module, LinearEquiv.apply_symm_apply]

/-- The inverse of the diagonal chart sends $`(a, \omega(\cdot, w))` to $`(a - w / 2, a + w / 2)`.
-/
@[simp]
theorem diagonalChart_symm_apply_flip (a w : V) :
    ω.diagonalChart.symm (a, ω.toBilinForm.flip w) = (a - (2 : ℝ)⁻¹ • w, a + (2 : ℝ)⁻¹ • w) := by
  rw [diagonalChart_symm_apply, ← rightDualEquiv_apply, LinearEquiv.symm_apply_apply]

/-- *The diagonal chart is symplectic*: it pulls the canonical form $`\beta(a) - \alpha(b)` of
$`V \times V^*` back to $`\operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega`. -/
theorem cotangentSymplecticForm_diagonalChart_diagonalChart (p q : V × V) :
    cotangentSymplecticForm (ω.diagonalChart p) (ω.diagonalChart q) = ω p.2 q.2 - ω p.1 q.1 := by
  rw [cotangentSymplecticForm_apply, diagonalChart_apply_snd_apply, diagonalChart_apply_snd_apply,
    diagonalChart_apply_fst, diagonalChart_apply_fst]
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul]
  have h₁ := ω.isAlt.neg_eq p.1 q.2
  have h₂ := ω.isAlt.neg_eq p.2 q.1
  have h₃ := ω.isAlt.neg_eq p.1 q.1
  have h₄ := ω.isAlt.neg_eq p.2 q.2
  linear_combination (2 : ℝ)⁻¹ * (-h₁ - h₃ + h₄ + h₂)

/-- *The diagonal chart is a symplectomorphism* from
$`\operatorname{pr}_2^* \omega - \operatorname{pr}_1^* \omega`, the negative of the twisted product
form, to the canonical form of the linear cotangent space $`V \times V^*`. -/
theorem isSymplectomorphism_diagonalChart :
    IsSymplectomorphism ((twistedProd ω ω).rescale (-1) (by norm_num)) cotangentSymplecticForm
      ω.diagonalChart :=
  isSymplectomorphism_iff.2 fun p q ↦ by
    rw [cotangentSymplecticForm_diagonalChart_diagonalChart, rescale_apply, twistedProd_apply]
    ring

private lemma exists_flip_eq (α : Module.Dual ℝ V) : ∃ w, ω.toBilinForm.flip w = α :=
  ⟨ω.rightDualEquiv.symm α, by rw [← rightDualEquiv_apply, LinearEquiv.apply_symm_apply]⟩

/-- *The diagonal goes to the zero section.* -/
theorem map_diagonalChart_graph_id :
    (LinearMap.id : V →ₗ[ℝ] V).graph.map ω.diagonalChart.toLinearMap = cotangentZeroSection := by
  ext ⟨a, α⟩
  obtain ⟨w, rfl⟩ := ω.exists_flip_eq α
  have hinj := LinearMap.ker_eq_bot.1 ω.nondegenerate.flip.ker_eq_bot
  rw [Submodule.mem_map_equiv, diagonalChart_symm_apply_flip, LinearMap.mem_graph_iff,
    mem_cotangentZeroSection_iff, ← map_zero ω.toBilinForm.flip, hinj.eq_iff, id_apply]
  constructor
  · intro h
    have h' : (2 : ℝ)⁻¹ • w + (2 : ℝ)⁻¹ • w = 0 := by linear_combination (norm := module) h
    rwa [← two_smul ℝ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h'
  · rintro rfl
    simp

/-- *The antidiagonal goes to the cotangent fibre.* -/
theorem map_diagonalChart_graph_neg_id :
    (-LinearMap.id : V →ₗ[ℝ] V).graph.map ω.diagonalChart.toLinearMap = cotangentFiber := by
  ext ⟨a, α⟩
  obtain ⟨w, rfl⟩ := ω.exists_flip_eq α
  rw [Submodule.mem_map_equiv, diagonalChart_symm_apply_flip, LinearMap.mem_graph_iff,
    mem_cotangentFiber_iff, LinearMap.neg_apply, id_apply]
  constructor
  · intro h
    have h' : a + a = 0 := by linear_combination (norm := module) h
    rwa [← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h'
  · rintro rfl
    simp

/-- *The diagonal chart on graphs is the Cayley transform.* If $`1 + h` is invertible, the chart
carries the graph of {lean}`h` onto the graph of the map $`a \mapsto \omega(2 C a, \cdot)` from
{lean}`V` to $`V^*`, where $`C = (1 - h)(1 + h)^{-1}` is the Cayley transform
{lean}`TauCeti.cayleyCoord 1 h`. -/
theorem map_diagonalChart_graph {h : Module.End ℝ V} (hh : IsUnit (1 + h)) :
    h.graph.map ω.diagonalChart.toLinearMap =
      (ω.toBilinForm ∘ₗ ((2 : ℝ) • cayleyCoord 1 h)).graph := by
  ext ⟨a, α⟩
  obtain ⟨w, rfl⟩ := ω.exists_flip_eq α
  rw [Submodule.mem_map_equiv, diagonalChart_symm_apply_flip, LinearMap.mem_graph_iff,
    LinearMap.mem_graph_iff]
  -- The covector `ω(2 C a, ·)` is `ω(·, -2 C a)`, so the right side says `w = -2 C a`.
  have hflip : (ω.toBilinForm ∘ₗ ((2 : ℝ) • cayleyCoord 1 h)) a =
      ω.toBilinForm.flip (-((2 : ℝ) • cayleyCoord 1 h a)) := by
    ext b
    have hb := ω.isAlt.neg_eq b (cayleyCoord 1 h a)
    simp only [comp_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, map_neg, map_smul,
      LinearMap.neg_apply, smul_eq_mul] at hb ⊢
    linarith
  have hinj := LinearMap.ker_eq_bot.1 ω.nondegenerate.flip.ker_eq_bot
  simp only [hflip, hinj.eq_iff, map_sub, map_smul]
  constructor
  · intro hw
    -- The graph condition `a + w / 2 = h (a - w / 2)` says `(1 + h) w = -2 (1 - h) a`.
    have h₁ : (1 + h) w = -((2 : ℝ) • (1 - h) a) := by
      rw [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self]
      linear_combination (norm := module) (2 : ℝ) • hw
    calc w = (Ring.inverse (1 + h) * (1 + h)) w := by
          rw [Ring.inverse_mul_cancel _ hh, one_apply_eq_self]
      _ = -((2 : ℝ) • cayleyCoord 1 h a) := by
          rw [mul_apply_eq_comp, h₁, map_neg, map_smul, cayleyCoord_one_eq_ringInverse_mul,
            mul_apply_eq_comp]
  · rintro rfl
    -- Conversely `(1 + h) C = 1 - h` gives the graph condition for `w = -2 C a`.
    have h₁ := congrArg (fun f : Module.End ℝ V ↦ f a) (one_add_mul_cayleyCoord_one hh)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self] at h₁
    simp only [map_neg, map_smul]
    linear_combination (norm := module) (-1 : ℝ) • h₁

end SymplecticForm

end TauCeti
