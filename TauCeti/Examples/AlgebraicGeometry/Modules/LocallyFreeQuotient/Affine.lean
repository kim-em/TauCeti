/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Spec
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Kaehler.Polynomial

set_option doc.verso true

/-!
# Checks for locally free quotients of the differentials of affine schemes

* For the affine plane $`\mathbb{A}^2_k = \operatorname{Spec} k[x, y]` and $`d = 1`, the two
  coordinate quotients $`dx \mapsto 1, dy \mapsto 0` and $`dx \mapsto 0, dy \mapsto 1` of
  $`\Omega_{\mathbb{A}^2/k} = \mathcal{O} dx \oplus \mathcal{O} dy` onto $`\mathcal{O}` both witness
  the predicate, and they have the different kernels $`\mathcal{O} dy` and $`\mathcal{O} dx`: no
  morphism of sheaves carries the first quotient to the second. Here the smooth locus of dimension
  $`1` is empty, and the uniqueness of locally free quotients of rank $`d`, which assumes that the
  smooth locus of dimension $`d` is dense, fails.
* For the dual numbers $`X = \operatorname{Spec} k[\varepsilon]/(\varepsilon^2)` over a field $`k`
  of characteristic $`2`, $`\Omega_{X/k}` is free on $`d\varepsilon`: $`a + b\varepsilon \mapsto b`
  is a derivation, so $`d\varepsilon \mapsto 1` is a locally free quotient of rank $`1`. The
  predicate records neither the dimension ($`X` is zero-dimensional) nor reducedness.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry KaehlerDifferential

namespace TauCeti.LocallyFreeQuotientAffineExample

universe u

noncomputable section

variable (k : Type u) [Field k]

/-- The coordinate ring $`k[x, y]` of the affine plane. -/
abbrev planeRing : CommRingCat.{u} := .of (MvPolynomial (Fin 2) k)

/-- The quotient $`\Omega_{k[x, y]/k} \to k[x, y]` sending $`d x_j` to $`1` if $`j = i` and to $`0`
otherwise: the {lean}`i`-th coordinate in the basis $`dx, dy`. -/
def coordinateQuotient (i : Fin 2) : Ω[planeRing k⁄k] →ₗ[planeRing k] (Fin 1 → planeRing k) :=
  LinearMap.pi fun _ ↦ (mvPolynomialBasis k (Fin 2)).coord i

/-- The coordinate quotients are surjective. -/
theorem coordinateQuotient_surjective (i : Fin 2) :
    Function.Surjective (coordinateQuotient k i) := fun v ↦
  ⟨v 0 • mvPolynomialBasis k (Fin 2) i, funext fun j ↦ by
    simp [coordinateQuotient, Subsingleton.elim j 0]⟩

-- **Check.** Each coordinate quotient witnesses the predicate for `𝔸²_k` and `d = 1`.
example (i : Fin 2) : HasLocallyFreeQuotientOfDifferentials k (Spec (planeRing k)) 1 :=
  hasLocallyFreeQuotientOfDifferentials_Spec_of_surjective k _ _
    (coordinateQuotient_surjective k i)

/-- $`dy` lies in the kernel of the first coordinate quotient. -/
theorem dy_mem_ker_coordinateQuotient_zero :
    mvPolynomialBasis k (Fin 2) 1 ∈ LinearMap.ker (coordinateQuotient k 0) := by
  rw [LinearMap.mem_ker]
  funext j
  simp [coordinateQuotient]

/-- $`dy` does not lie in the kernel of the second coordinate quotient. -/
theorem dy_notMem_ker_coordinateQuotient_one :
    mvPolynomialBasis k (Fin 2) 1 ∉ LinearMap.ker (coordinateQuotient k 1) := fun h ↦ by
  simpa [coordinateQuotient] using congrFun (LinearMap.mem_ker.mp h) 0

-- **Check.** The two coordinate quotients have different kernels.
example : LinearMap.ker (coordinateQuotient k 0) ≠ LinearMap.ker (coordinateQuotient k 1) :=
  fun h ↦ dy_notMem_ker_coordinateQuotient_one k (h ▸ dy_mem_ker_coordinateQuotient_zero k)

-- **Check.** No morphism of sheaves carries the first coordinate quotient to the second.
example : ¬ ∃ φ, differentialsSpecToTilde k _ (coordinateQuotient k 0) ≫ φ =
    differentialsSpecToTilde k _ (coordinateQuotient k 1) := by
  rintro ⟨φ, hφ⟩
  exact dy_notMem_ker_coordinateQuotient_one k
    (ker_le_ker_of_differentialsSpecToTilde_comp_eq k _ _ _ φ hφ
      (dy_mem_ker_coordinateQuotient_zero k))

/-- The ring $`k[\varepsilon]/(\varepsilon^2)` of dual numbers. -/
abbrev dualNumberRing : CommRingCat.{u} := .of (DualNumber k)

/-- In characteristic $`2`, $`a + b\varepsilon \mapsto b` is a {lean}`k`-derivation of
$`k[\varepsilon]/(\varepsilon^2)`: the Leibniz rule holds up to the term $`2bb'\varepsilon`. -/
def dualNumberDerivation (h2 : (2 : k) = 0) : Derivation k (DualNumber k) (DualNumber k) where
  toFun x := TrivSqZeroExt.inl x.snd
  map_add' x y := by simp
  map_smul' c x := by ext <;> simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    ext
    · simp [mul_comm]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, TrivSqZeroExt.snd_add,
        LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination (-(x.snd * y.snd)) * h2

/-- The derivation $`a + b\varepsilon \mapsto b`. -/
@[simp]
lemma dualNumberDerivation_apply (h2 : (2 : k) = 0) (x : DualNumber k) :
    dualNumberDerivation k h2 x = TrivSqZeroExt.inl x.snd :=
  (rfl)

/-- In characteristic $`2`, the quotient
$`\Omega_{(k[\varepsilon]/(\varepsilon^2))/k} \to k[\varepsilon]/(\varepsilon^2)` induced by
$`a + b\varepsilon \mapsto b`, sending $`d\varepsilon` to $`1`. -/
def dualNumberQuotient (h2 : (2 : k) = 0) :
    Ω[dualNumberRing k⁄k] →ₗ[dualNumberRing k] (Fin 1 → dualNumberRing k) :=
  LinearMap.pi fun _ ↦ (dualNumberDerivation k h2).liftKaehlerDifferential

/-- The quotient induced by $`a + b\varepsilon \mapsto b` is surjective. -/
theorem dualNumberQuotient_surjective (h2 : (2 : k) = 0) :
    Function.Surjective (dualNumberQuotient k h2) := fun v ↦
  ⟨v 0 • D k (DualNumber k) DualNumber.eps, funext fun j ↦ by
    simp [dualNumberQuotient, Subsingleton.elim j 0]⟩

-- **Check.** Over a field of characteristic `2`, `Ω_{X/k}` for `X = Spec k[ε]/(ε²)` has a locally
-- free quotient of rank `1`.
example (h2 : (2 : k) = 0) :
    HasLocallyFreeQuotientOfDifferentials k (Spec (dualNumberRing k)) 1 :=
  hasLocallyFreeQuotientOfDifferentials_Spec_of_surjective k _ _
    (dualNumberQuotient_surjective k h2)

end

end TauCeti.LocallyFreeQuotientAffineExample
