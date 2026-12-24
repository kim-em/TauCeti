/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint.Williamson
public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.FocusFocus
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: elliptic, hyperbolic, focus–focus and degenerate rank-zero points

A rank-zero point $`x` of an integrable system is nondegenerate when the Hamiltonian endomorphisms
$`A_{\frac{1}{2} \operatorname{Hess} F_i(x)}` span a Cartan subalgebra of $`sp(T_x M, \sigma_x)`,
and its Williamson type $`(k_e, k_h, k_f)` counts the elliptic, hyperbolic and focus–focus blocks of
that subalgebra ({name}`TauCeti.SymplecticForm.HasWilliamsonTypeAt`). This file works out the three
model computations which separate these notions from their naive replacements. All declarations are
in the namespace TauCeti.Examples.Williamson.

*The plane.* On $`\mathbb{R}^2 = \mathbb{R} \times \mathbb{R}` with coordinates $`(q, p)` and
$`\omega = dq \land dp` ({name}`TauCeti.stdSymplecticForm` for $`V = \mathbb{R}`):

* the oscillator $`H = (q^2 + p^2) / 2`
  ({forward (full := TauCeti.Examples.Williamson.ellipticHamiltonian)}`ellipticHamiltonian`) has
  Hamiltonian vector field $`X_H = (p, -q)`, whose square is $`-1`, so its eigenvalues are $`\pm i`
  ({forward (full := TauCeti.Examples.Williamson.hamiltonianVectorField_ellipticHamiltonian)}`hamiltonianVectorField_ellipticHamiltonian`,
  {forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_ellipticForm_mul_self)}`hamiltonianEnd_ellipticForm_mul_self`);
  the origin is a point of type $`(1, 0, 0)`
  ({forward (full := TauCeti.Examples.Williamson.hasWilliamsonTypeAt_ellipticHamiltonian)}`hasWilliamsonTypeAt_ellipticHamiltonian`);
* the saddle $`H = q p`
  ({forward (full := TauCeti.Examples.Williamson.hyperbolicHamiltonian)}`hyperbolicHamiltonian`) has
  $`X_H = (q, -p)`, whose square is $`1`, so its eigenvalues are $`\pm 1`
  ({forward (full := TauCeti.Examples.Williamson.hamiltonianVectorField_hyperbolicHamiltonian)}`hamiltonianVectorField_hyperbolicHamiltonian`,
  {forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_hyperbolicForm_mul_self)}`hamiltonianEnd_hyperbolicForm_mul_self`);
  the origin is a point of type $`(0, 1, 0)`
  ({forward (full := TauCeti.Examples.Williamson.hasWilliamsonTypeAt_hyperbolicHamiltonian)}`hasWilliamsonTypeAt_hyperbolicHamiltonian`).

Both points are nondegenerate, so each of the two lines spans a Cartan subalgebra of
$`sp(2, \mathbb{R})`. The Hessian of the oscillator at the origin is positive definite, but that of
the saddle is not
({forward (full := TauCeti.Examples.Williamson.posDef_hessianQuadraticForm_ellipticHamiltonian)}`posDef_hessianQuadraticForm_ellipticHamiltonian`,
{forward (full := TauCeti.Examples.Williamson.not_posDef_hessianQuadraticForm_hyperbolicHamiltonian)}`not_posDef_hessianQuadraticForm_hyperbolicHamiltonian`):
a definition of nondegeneracy through positive definite Hessians would accept the first and wrongly
reject the second.

* The function $`H = q^2 / 2`
  ({forward (full := TauCeti.Examples.Williamson.parabolicHamiltonian)}`parabolicHamiltonian`) is
  critical exactly along the line $`q = 0`
  ({forward (full := TauCeti.Examples.Williamson.fderiv_parabolicHamiltonian_eq_zero_iff)}`fderiv_parabolicHamiltonian_eq_zero_iff`),
  with Hamiltonian vector field $`X_H = (0, -q)`
  ({forward (full := TauCeti.Examples.Williamson.hamiltonianVectorField_parabolicHamiltonian)}`hamiltonianVectorField_parabolicHamiltonian`).
  This linearization is nilpotent but not zero
  ({forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_parabolicForm_mul_self)}`hamiltonianEnd_parabolicForm_mul_self`,
  {forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_parabolicForm_ne_zero)}`hamiltonianEnd_parabolicForm_ne_zero`),
  so its span contains no nonzero semisimple element
  ({forward (full := TauCeti.Examples.Williamson.eq_zero_of_isSemisimple_smul_hamiltonianEnd_parabolicForm)}`eq_zero_of_isSemisimple_smul_hamiltonianEnd_parabolicForm`)
  and is not a Cartan subalgebra
  ({forward (full := TauCeti.Examples.Williamson.not_isNondegenerateQuadraticFamily_parabolicForm)}`not_isNondegenerateQuadraticFamily_parabolicForm`).
  Hence no point of the line $`q = 0` is a nondegenerate point
  ({forward (full := TauCeti.Examples.Williamson.not_isNondegeneratePoint_parabolicHamiltonian)}`not_isNondegeneratePoint_parabolicHamiltonian`):
  such a point has no Williamson type
  ({forward (full := TauCeti.Examples.Williamson.not_hasWilliamsonTypeAt_parabolicHamiltonian)}`not_hasWilliamsonTypeAt_parabolicHamiltonian`).

*Four dimensions.* On
$`\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})` with
coordinates $`((q_1, p_1), (q_2, p_2))` and $`\omega = dq_1 \land dp_1 + dq_2 \land dp_2`, let
$`f_1 = q_1 p_1 + q_2 p_2` and $`f_2 = q_1 p_2 - q_2 p_1`
($`\operatorname{focusFocusMap} = (f_1, f_2)`). The Hamiltonian vector field of $`f_1` is $`+1` on
$`(q_1, q_2)` and $`-1` on $`(p_1, p_2)`, and that of $`f_2` rotates both pairs,
$`(q_1, q_2) \mapsto (-q_2, q_1)` and $`(p_1, p_2) \mapsto (-p_2, p_1)`
({forward (full := TauCeti.Examples.Williamson.hamiltonianVectorField_focusFocusFirst)}`hamiltonianVectorField_focusFocusFirst`,
{forward (full := TauCeti.Examples.Williamson.hamiltonianVectorField_focusFocusSecond)}`hamiltonianVectorField_focusFocusSecond`).
These linearizations square to $`1` and $`-1`, a hyperbolic and an elliptic generator, and they
commute
({forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_focusFocusFirstForm_mul_self)}`hamiltonianEnd_focusFocusFirstForm_mul_self`,
{forward (full := TauCeti.Examples.Williamson.hamiltonianEnd_focusFocusSecondForm_mul_self)}`hamiltonianEnd_focusFocusSecondForm_mul_self`,
{forward (full := TauCeti.Examples.Williamson.commute_hamiltonianEnd_focusFocusFirstForm_focusFocusSecondForm)}`commute_hamiltonianEnd_focusFocusFirstForm_focusFocusSecondForm`),
so the two functions Poisson-commute
({forward (full := TauCeti.Examples.Williamson.poissonBracket_focusFocusFirst_focusFocusSecond)}`poissonBracket_focusFocusFirst_focusFocusSecond`).
The origin is a point of type $`(0, 0, 1)`
({forward (full := TauCeti.Examples.Williamson.hasWilliamsonTypeAt_focusFocusMap)}`hasWilliamsonTypeAt_focusFocusMap`):
$`f_1` and $`f_2` are the focus–focus block of the Darboux basis
{forward (full := TauCeti.Examples.Williamson.planeProdBasis)}`planeProdBasis`, the standard basis
of the first plane followed by that of the second. By uniqueness of the type, it is not of type
$`(k_e, k_h, 0)` for any $`k_e` and $`k_h`
({forward (full := TauCeti.Examples.Williamson.not_hasWilliamsonTypeAt_focusFocusMap)}`not_hasWilliamsonTypeAt_focusFocusMap`):
no product of elliptic and hyperbolic planes produces it.

## References

* E. Miranda and N. T. Zung, *Equivariant normal form for nondegenerate singular orbits of
  integrable Hamiltonian systems*, Annales scientifiques de l'École Normale Supérieure 37 (2004),
  819–839, Sections 2.1–2.3.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1.
-/

public section

noncomputable section

open Module Set

namespace TauCeti.Examples.Williamson

open SymplecticForm

/-! ### The plane -/

section Plane

/-- The oscillator $`H = (q^2 + p^2) / 2`. -/
def ellipticHamiltonian (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / 2

/-- The saddle $`H = q p`. -/
def hyperbolicHamiltonian (x : ℝ × ℝ) : ℝ := x.1 * x.2

/-- The function $`H = q^2 / 2`. -/
def parabolicHamiltonian (x : ℝ × ℝ) : ℝ := x.1 ^ 2 / 2

/-- The oscillator as a quadratic form: the elliptic block of the standard basis. -/
def ellipticForm : QuadraticForm ℝ (ℝ × ℝ) := elliptic stdDarbouxBasisReal 0

/-- The saddle as a quadratic form: the hyperbolic block of the standard basis. -/
def hyperbolicForm : QuadraticForm ℝ (ℝ × ℝ) := hyperbolic stdDarbouxBasisReal 0

/-- The quadratic form $`q^2 / 2`. -/
def parabolicForm : QuadraticForm ℝ (ℝ × ℝ) :=
  (2⁻¹ : ℝ) • QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

@[simp]
theorem coe_ellipticForm : ⇑ellipticForm = ellipticHamiltonian := by
  ext x
  simp [ellipticForm, ellipticHamiltonian]

@[simp]
theorem coe_hyperbolicForm : ⇑hyperbolicForm = hyperbolicHamiltonian := by
  ext x
  simp [hyperbolicForm, hyperbolicHamiltonian]

@[simp]
theorem coe_parabolicForm : ⇑parabolicForm = parabolicHamiltonian := by
  ext x
  simp [parabolicForm, parabolicHamiltonian, sq]
  ring

/-! #### Hamiltonian vector fields -/

/-- The Hamiltonian endomorphism of the oscillator is $`(q, p) \mapsto (p, -q)`. -/
theorem hamiltonianEnd_ellipticForm_apply (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd ellipticForm x = (x.2, -x.1) := by
  refine (stdSymplecticForm (V := ℝ)).hamiltonianEnd_apply_eq_of_basis (Basis.finTwoProd ℝ)
    fun c ↦ ?_
  fin_cases c <;>
    simp [QuadraticMap.polar, coe_ellipticForm, ellipticHamiltonian] <;>
    ring

/-- The Hamiltonian endomorphism of the saddle is $`(q, p) \mapsto (q, -p)`. -/
theorem hamiltonianEnd_hyperbolicForm_apply (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd hyperbolicForm x = (x.1, -x.2) := by
  refine (stdSymplecticForm (V := ℝ)).hamiltonianEnd_apply_eq_of_basis (Basis.finTwoProd ℝ)
    fun c ↦ ?_
  fin_cases c <;>
    simp [QuadraticMap.polar, coe_hyperbolicForm, hyperbolicHamiltonian] <;>
    ring

/-- The Hamiltonian endomorphism of $`q^2 / 2` is $`(q, p) \mapsto (0, -q)`. -/
theorem hamiltonianEnd_parabolicForm_apply (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm x = (0, -x.1) := by
  refine (stdSymplecticForm (V := ℝ)).hamiltonianEnd_apply_eq_of_basis (Basis.finTwoProd ℝ)
    fun c ↦ ?_
  fin_cases c
  · simp [QuadraticMap.polar, coe_parabolicForm, parabolicHamiltonian]
    ring
  · simp [QuadraticMap.polar, coe_parabolicForm, parabolicHamiltonian]

/-- The Hamiltonian vector field of the oscillator is $`X_H = (p, -q)`. -/
theorem hamiltonianVectorField_ellipticHamiltonian (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField ellipticHamiltonian x = (x.2, -x.1) := by
  rw [← coe_ellipticForm, hamiltonianVectorField_quadraticForm, hamiltonianEnd_ellipticForm_apply]

/-- The Hamiltonian vector field of the saddle is $`X_H = (q, -p)`. -/
theorem hamiltonianVectorField_hyperbolicHamiltonian (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField hyperbolicHamiltonian x = (x.1, -x.2) := by
  rw [← coe_hyperbolicForm, hamiltonianVectorField_quadraticForm,
    hamiltonianEnd_hyperbolicForm_apply]

/-- The Hamiltonian vector field of $`q^2 / 2` is $`X_H = (0, -q)`. -/
theorem hamiltonianVectorField_parabolicHamiltonian (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField parabolicHamiltonian x = (0, -x.1) := by
  rw [← coe_parabolicForm, hamiltonianVectorField_quadraticForm,
    hamiltonianEnd_parabolicForm_apply]

/-- The linearization of the oscillator squares to $`-1`: its eigenvalues are $`\pm i`. -/
theorem hamiltonianEnd_ellipticForm_mul_self :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd ellipticForm *
      (stdSymplecticForm (V := ℝ)).hamiltonianEnd ellipticForm = -1 := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [hamiltonianEnd_ellipticForm_apply]

/-- The linearization of the saddle squares to $`1`: its eigenvalues are $`\pm 1`. -/
theorem hamiltonianEnd_hyperbolicForm_mul_self :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd hyperbolicForm *
      (stdSymplecticForm (V := ℝ)).hamiltonianEnd hyperbolicForm = 1 := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [hamiltonianEnd_hyperbolicForm_apply]

/-- The linearization of $`q^2 / 2` squares to $`0`: it is nilpotent. -/
theorem hamiltonianEnd_parabolicForm_mul_self :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm *
      (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm = 0 := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [hamiltonianEnd_parabolicForm_apply]

/-- The linearization of $`q^2 / 2` is not zero. -/
theorem hamiltonianEnd_parabolicForm_ne_zero :
    (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm ≠ 0 := fun h ↦ by
  simpa [hamiltonianEnd_parabolicForm_apply] using congrArg (fun A ↦ A (1, 0)) h

/-- *No nonzero semisimple element.* The only semisimple element of the line spanned by the
linearization of $`q^2 / 2` is $`0`, since that linearization is nilpotent. -/
theorem eq_zero_of_isSemisimple_smul_hamiltonianEnd_parabolicForm {c : ℝ}
    (h : (c • (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm).IsSemisimple) :
    c • (stdSymplecticForm (V := ℝ)).hamiltonianEnd parabolicForm = 0 :=
  Module.End.eq_zero_of_isNilpotent_isSemisimple
    ⟨2, by simp [sq, hamiltonianEnd_parabolicForm_mul_self]⟩ h

/-! #### Williamson types -/

/-- *The oscillator is elliptic.* The origin is a nondegenerate point of $`(q^2 + p^2) / 2` of
Williamson type $`(1, 0, 0)`. -/
theorem hasWilliamsonTypeAt_ellipticHamiltonian :
    (stdSymplecticForm (V := ℝ)).HasWilliamsonTypeAt ellipticHamiltonian 0 1 0 0 := by
  have hspan : Submodule.span ℝ (range fun _ : Unit ↦ ellipticForm) =
      Submodule.span ℝ (range (elliptic stdDarbouxBasisReal)) := by
    rw [range_const, range_unique, Fin.default_eq_zero, ellipticForm]
  rw [← coe_ellipticForm, hasWilliamsonTypeAt_quadraticForm_iff ellipticForm.fderiv_at_zero,
    isNondegenerateQuadraticFamily_iff_of_span_eq hspan, hasWilliamsonType_iff_of_span_eq hspan]
  exact ⟨isDarbouxBasis_stdDarbouxBasisReal.isNondegenerateQuadraticFamily_elliptic,
    isDarbouxBasis_stdDarbouxBasisReal.hasWilliamsonType_elliptic⟩

/-- *The saddle is hyperbolic.* The origin is a nondegenerate point of $`q p` of Williamson type
$`(0, 1, 0)`. -/
theorem hasWilliamsonTypeAt_hyperbolicHamiltonian :
    (stdSymplecticForm (V := ℝ)).HasWilliamsonTypeAt hyperbolicHamiltonian 0 0 1 0 := by
  have hspan : Submodule.span ℝ (range fun _ : Unit ↦ hyperbolicForm) =
      Submodule.span ℝ (range (hyperbolic stdDarbouxBasisReal)) := by
    rw [range_const, range_unique, Fin.default_eq_zero, hyperbolicForm]
  rw [← coe_hyperbolicForm, hasWilliamsonTypeAt_quadraticForm_iff hyperbolicForm.fderiv_at_zero,
    isNondegenerateQuadraticFamily_iff_of_span_eq hspan, hasWilliamsonType_iff_of_span_eq hspan]
  exact ⟨isDarbouxBasis_stdDarbouxBasisReal.isNondegenerateQuadraticFamily_hyperbolic,
    isDarbouxBasis_stdDarbouxBasisReal.hasWilliamsonType_hyperbolic⟩

/-- The Hessian of the oscillator at the origin is positive definite. -/
theorem posDef_hessianQuadraticForm_ellipticHamiltonian :
    (hessianQuadraticForm ellipticHamiltonian 0).PosDef := by
  rw [← coe_ellipticForm, hessianQuadraticForm_quadraticForm]
  intro x hx
  have h : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra! h
    exact hx (Prod.ext h.1 h.2)
  simp only [smul_apply, coe_ellipticForm, ellipticHamiltonian, smul_eq_mul]
  rcases h with h | h <;> positivity

/-- *Nondegeneracy is not positive definiteness.* The Hessian of the saddle at the origin is
not positive definite, although the origin is a nondegenerate point of type $`(0, 1, 0)`. -/
theorem not_posDef_hessianQuadraticForm_hyperbolicHamiltonian :
    ¬ (hessianQuadraticForm hyperbolicHamiltonian 0).PosDef := fun h ↦ by
  have := h (1, -1) (by simp)
  rw [← coe_hyperbolicForm, hessianQuadraticForm_quadraticForm] at this
  norm_num [coe_hyperbolicForm, hyperbolicHamiltonian] at this

/-! #### A degenerate point -/

/-- The function $`q^2 / 2` is critical exactly along the line $`q = 0`. -/
theorem fderiv_parabolicHamiltonian_eq_zero_iff {x : ℝ × ℝ} :
    fderiv ℝ parabolicHamiltonian x = 0 ↔ x.1 = 0 := by
  rw [← coe_parabolicForm]
  constructor
  · intro h
    have := DFunLike.congr_fun h (1, 0)
    rw [parabolicForm.fderiv_apply] at this
    simp [QuadraticMap.polar, coe_parabolicForm, parabolicHamiltonian] at this
    linarith
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [parabolicForm.fderiv_apply]
    simp [QuadraticMap.polar, coe_parabolicForm, parabolicHamiltonian, h]

/-- *Not a Cartan subalgebra.* The line spanned by $`q^2 / 2` is not a nondegenerate family: its
linearization is nilpotent and nonzero, so the line contains no nonzero semisimple element. -/
theorem not_isNondegenerateQuadraticFamily_parabolicForm :
    ¬ (stdSymplecticForm (V := ℝ)).IsNondegenerateQuadraticFamily fun _ : Unit ↦ parabolicForm :=
  fun h ↦ hamiltonianEnd_parabolicForm_ne_zero <| Module.End.eq_zero_of_isNilpotent_isSemisimple
    ⟨2, by rw [sq, hamiltonianEnd_parabolicForm_mul_self]⟩
    (h.isSemisimple_hamiltonianEnd (Submodule.subset_span ⟨(), rfl⟩))

/-- *A degenerate critical line.* No point of the critical line $`q = 0` of $`q^2 / 2` is a
nondegenerate point: the Hessian there spans the line of $`q^2 / 2`, which is not a Cartan
subalgebra of $`sp(2, \mathbb{R})`. -/
theorem not_isNondegeneratePoint_parabolicHamiltonian {x : ℝ × ℝ} (hx : x.1 = 0) :
    ¬ (stdSymplecticForm (V := ℝ)).IsNondegeneratePoint parabolicHamiltonian x := by
  rw [← coe_parabolicForm, isNondegeneratePoint_quadraticForm_iff
    (by rwa [coe_parabolicForm, fderiv_parabolicHamiltonian_eq_zero_iff])]
  exact not_isNondegenerateQuadraticFamily_parabolicForm

/-- A point of the critical line $`q = 0` of $`q^2 / 2` has no Williamson type. -/
theorem not_hasWilliamsonTypeAt_parabolicHamiltonian {x : ℝ × ℝ} (hx : x.1 = 0)
    (kₑ kₕ k_f : ℕ) :
    ¬ (stdSymplecticForm (V := ℝ)).HasWilliamsonTypeAt parabolicHamiltonian x kₑ kₕ k_f :=
  fun h ↦ not_isNondegeneratePoint_parabolicHamiltonian hx h.isNondegeneratePoint

end Plane

/-! ### Four dimensions -/

section FourDim

/-- The symplectic form $`\omega = dq_1 \land dp_1 + dq_2 \land dp_2` on
$`(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})`, with coordinates
$`((q_1, p_1), (q_2, p_2))`. -/
abbrev planeProdForm : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))

/-- The function $`f_1 = q_1 p_1 + q_2 p_2`. -/
def focusFocusFirst (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := y.1.1 * y.1.2 + y.2.1 * y.2.2

/-- The function $`f_2 = q_1 p_2 - q_2 p_1`. -/
def focusFocusSecond (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := y.1.1 * y.2.2 - y.2.1 * y.1.2

/-- The map $`(f_1, f_2) : \mathbb{R}^4 \to \mathbb{R}^2`. -/
def focusFocusMap (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (focusFocusFirst y, focusFocusSecond y)

/-- The Darboux basis $`(\partial_{q_1}, \partial_{p_1}, \partial_{q_2}, \partial_{p_2})` of
{name}`planeProdForm`: the standard basis of the first plane followed by that of the second. -/
def planeProdBasis : Basis (Fin 2 × Fin 2) ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (stdDarbouxBasisReal.prod stdDarbouxBasisReal).reindex
    ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))

/-- {name}`planeProdBasis` is a Darboux basis of $`dq_1 \land dp_1 + dq_2 \land dp_2`. -/
theorem isDarbouxBasis_planeProdBasis : planeProdForm.IsDarbouxBasis planeProdBasis :=
  isDarbouxBasis_stdDarbouxBasisReal.prod isDarbouxBasis_stdDarbouxBasisReal

@[simp]
theorem planeProdBasis_repr_zero (y : (ℝ × ℝ) × (ℝ × ℝ)) (j : Fin 2) :
    planeProdBasis.repr y (0, j) = stdDarbouxBasisReal.repr y.1 (0, j) := by
  rw [planeProdBasis, Basis.repr_reindex_apply]
  exact Basis.prod_repr_inl _ _ _ _

@[simp]
theorem planeProdBasis_repr_one (y : (ℝ × ℝ) × (ℝ × ℝ)) (j : Fin 2) :
    planeProdBasis.repr y (1, j) = stdDarbouxBasisReal.repr y.2 (0, j) := by
  rw [planeProdBasis, Basis.repr_reindex_apply]
  exact Basis.prod_repr_inr _ _ _ _

/-- The function $`f_1 = q_1 p_1 + q_2 p_2` as a quadratic form: the first form of the focus–focus
block of {name}`planeProdBasis`. -/
def focusFocusFirstForm : QuadraticForm ℝ ((ℝ × ℝ) × (ℝ × ℝ)) := focusFocus planeProdBasis 0

/-- The function $`f_2 = q_1 p_2 - q_2 p_1` as a quadratic form: the second form of the focus–focus
block of {name}`planeProdBasis`. -/
def focusFocusSecondForm : QuadraticForm ℝ ((ℝ × ℝ) × (ℝ × ℝ)) := focusFocus planeProdBasis 1

@[simp]
theorem coe_focusFocusFirstForm : ⇑focusFocusFirstForm = focusFocusFirst := by
  ext y
  simp [focusFocusFirstForm, focusFocusFirst]

@[simp]
theorem coe_focusFocusSecondForm : ⇑focusFocusSecondForm = focusFocusSecond := by
  ext y
  simp [focusFocusSecondForm, focusFocusSecond]

/-- The Hamiltonian endomorphism of $`f_1` is $`+1` on $`(q_1, q_2)` and $`-1` on $`(p_1, p_2)`. -/
theorem hamiltonianEnd_focusFocusFirstForm_apply (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    planeProdForm.hamiltonianEnd focusFocusFirstForm y = ((y.1.1, -y.1.2), (y.2.1, -y.2.2)) := by
  refine planeProdForm.hamiltonianEnd_apply_eq_of_basis
    ((Basis.finTwoProd ℝ).prod (Basis.finTwoProd ℝ)) fun c ↦ ?_
  rcases c with c | c <;> fin_cases c <;>
    simp [QuadraticMap.polar, coe_focusFocusFirstForm, focusFocusFirst] <;> ring

/-- The Hamiltonian endomorphism of $`f_2` rotates both pairs of coordinates:
$`(q_1, q_2) \mapsto (-q_2, q_1)` and $`(p_1, p_2) \mapsto (-p_2, p_1)`. -/
theorem hamiltonianEnd_focusFocusSecondForm_apply (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    planeProdForm.hamiltonianEnd focusFocusSecondForm y = ((-y.2.1, -y.2.2), (y.1.1, y.1.2)) := by
  refine planeProdForm.hamiltonianEnd_apply_eq_of_basis
    ((Basis.finTwoProd ℝ).prod (Basis.finTwoProd ℝ)) fun c ↦ ?_
  rcases c with c | c <;> fin_cases c <;>
    simp [QuadraticMap.polar, coe_focusFocusSecondForm, focusFocusSecond] <;> ring

/-- The Hamiltonian vector field of $`f_1 = q_1 p_1 + q_2 p_2` is $`+1` on $`(q_1, q_2)` and $`-1`
on $`(p_1, p_2)`. -/
theorem hamiltonianVectorField_focusFocusFirst (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    planeProdForm.hamiltonianVectorField focusFocusFirst y =
      ((y.1.1, -y.1.2), (y.2.1, -y.2.2)) := by
  rw [← coe_focusFocusFirstForm, hamiltonianVectorField_quadraticForm,
    hamiltonianEnd_focusFocusFirstForm_apply]

/-- The Hamiltonian vector field of $`f_2 = q_1 p_2 - q_2 p_1` rotates both pairs of coordinates. -/
theorem hamiltonianVectorField_focusFocusSecond (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    planeProdForm.hamiltonianVectorField focusFocusSecond y =
      ((-y.2.1, -y.2.2), (y.1.1, y.1.2)) := by
  rw [← coe_focusFocusSecondForm, hamiltonianVectorField_quadraticForm,
    hamiltonianEnd_focusFocusSecondForm_apply]

/-- The linearization of $`f_1` squares to $`1`: it is a hyperbolic generator. -/
theorem hamiltonianEnd_focusFocusFirstForm_mul_self :
    planeProdForm.hamiltonianEnd focusFocusFirstForm *
      planeProdForm.hamiltonianEnd focusFocusFirstForm = 1 :=
  isDarbouxBasis_planeProdBasis.hamiltonianEnd_focusFocus_zero_mul_self

/-- The linearization of $`f_2` squares to $`-1`: it is an elliptic generator. -/
theorem hamiltonianEnd_focusFocusSecondForm_mul_self :
    planeProdForm.hamiltonianEnd focusFocusSecondForm *
      planeProdForm.hamiltonianEnd focusFocusSecondForm = -1 :=
  isDarbouxBasis_planeProdBasis.hamiltonianEnd_focusFocus_one_mul_self

/-- The linearizations of $`f_1` and $`f_2` commute. -/
theorem commute_hamiltonianEnd_focusFocusFirstForm_focusFocusSecondForm :
    Commute (planeProdForm.hamiltonianEnd focusFocusFirstForm)
      (planeProdForm.hamiltonianEnd focusFocusSecondForm) :=
  (quadraticPoissonBracket_eq_zero_iff _).1
    isDarbouxBasis_planeProdBasis.quadraticPoissonBracket_focusFocus

/-- *The two functions Poisson-commute*: $`\{f_1, f_2\} = 0`. -/
theorem poissonBracket_focusFocusFirst_focusFocusSecond :
    planeProdForm.poissonBracket focusFocusFirst focusFocusSecond = 0 := by
  rw [← coe_focusFocusFirstForm, ← coe_focusFocusSecondForm, poissonBracket_quadraticForm,
    focusFocusFirstForm, focusFocusSecondForm,
    isDarbouxBasis_planeProdBasis.quadraticPoissonBracket_focusFocus]
  ext
  simp

/-- *The focus–focus type.* The origin is a nondegenerate point of $`(f_1, f_2)` of Williamson type
$`(0, 0, 1)`: $`f_1` and $`f_2` form the focus–focus block of the Darboux basis
{name}`planeProdBasis`. -/
theorem hasWilliamsonTypeAt_focusFocusMap :
    planeProdForm.HasWilliamsonTypeAt focusFocusMap 0 0 0 1 := by
  have hF : focusFocusMap = fun y ↦ (focusFocusFirstForm y, focusFocusSecondForm y) :=
    funext fun y ↦ by simp [focusFocusMap]
  have hFc : ContDiffAt ℝ 2 focusFocusMap 0 := by
    rw [hF]
    fun_prop
  have h0 : fderiv ℝ focusFocusMap 0 = 0 := by
    rw [hF, DifferentiableAt.fderiv_prodMk (focusFocusFirstForm.differentiable 0)
      (focusFocusSecondForm.differentiable 0), focusFocusFirstForm.fderiv_at_zero,
      focusFocusSecondForm.fderiv_at_zero]
    ext <;> simp
  -- The Hessians of `f₁` and `f₂` span the plane of the focus–focus block.
  have hspan : Submodule.span ℝ
      (range fun ℓ : ℝ × ℝ →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ focusFocusMap) 0) =
      Submodule.span ℝ (range (focusFocus planeProdBasis)) := by
    rw [hF]
    exact span_range_hessianQuadraticForm_prod_quadraticForm _ 0
  rw [hasWilliamsonTypeAt_iff_of_fderiv_eq_zero h0]
  exact ⟨⟨hFc, h0, (isNondegenerateQuadraticFamily_iff_of_span_eq hspan).2
    isDarbouxBasis_planeProdBasis.isNondegenerateQuadraticFamily_focusFocus⟩,
    (hasWilliamsonType_iff_of_span_eq hspan).2
      isDarbouxBasis_planeProdBasis.hasWilliamsonType_focusFocus⟩

/-- *No product of elliptic and hyperbolic planes.* The origin is not a point of $`(f_1, f_2)` of
type $`(k_e, k_h, 0)` for any {lean}`kₑ` and {lean}`kₕ`: by uniqueness of the Williamson type, its
focus–focus component cannot be replaced by elliptic and hyperbolic blocks. -/
theorem not_hasWilliamsonTypeAt_focusFocusMap (kₑ kₕ : ℕ) :
    ¬ planeProdForm.HasWilliamsonTypeAt focusFocusMap 0 kₑ kₕ 0 := fun h ↦
  one_ne_zero (hasWilliamsonTypeAt_focusFocusMap.unique h).2.2

end FourDim

end TauCeti.Examples.Williamson
