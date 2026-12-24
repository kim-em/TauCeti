/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Spec
public import TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Basic
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.Algebra.CharP.Two

set_option doc.verso true

/-!
# The cusp in characteristic $`2` has a locally free quotient of its differentials

Let $`k` be a field of characteristic $`2` and $`A = k[x, y]/(y^2 - x^3)` the coordinate ring of the
cusp. The partial derivative $`\partial/\partial y` descends to a $`k`-derivation of $`A`: it kills
$`x` and sends $`y^2 - x^3` to $`2y = 0`. It is constructed as the $`\varepsilon`-component of the
$`k`-algebra map $`A \to A[\varepsilon]`, $`x \mapsto x`, $`y \mapsto y + \varepsilon`, which exists
because $`(y + \varepsilon)^2 = y^2 + 2y\varepsilon = x^3` and lies over the identity of $`A`. The
induced map $`\Omega[A/k] \to A` sends $`dx \mapsto 0` and $`dy \mapsto 1`, so it is surjective, and
$`\operatorname{Spec} A` satisfies the property of having a locally free rank-$`1` quotient of its
differentials over $`k`.

This rank-$`1` quotient exists even though $`\Omega[A/k]` has the torsion relation $`x^2 dx = 0`
({name (full := TauCeti.CuspDifferentialsExample.cuspX_sq_smul_D_cuspX_eq_zero)}`cuspX_sq_smul_D_cuspX_eq_zero`,
in {module}`TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Basic`), so a
locally free quotient of the differentials need not come from the differentials themselves being
locally free.
-/

public section

open AlgebraicGeometry Polynomial KaehlerDifferential TauCeti.AlgebraicGeometry

namespace TauCeti.CuspDifferentialsExample

universe u

noncomputable section

variable {k : Type u} [Field k]

/-- The {lean}`k`-algebra map $`A \to A[\varepsilon]` from the cusp ring to its dual numbers,
$`x \mapsto x`, $`y \mapsto y + \varepsilon`, which exists in characteristic $`2`:
$`(y + \varepsilon)^2 = y^2 + 2y\varepsilon = x^3`. -/
def cuspDualMap (h2 : (2 : k) = 0) : CuspRing k →ₐ[k] TrivSqZeroExt (CuspRing k) (CuspRing k) :=
  AdjoinRoot.liftAlgHom _
    ((TrivSqZeroExt.inlAlgHom k (CuspRing k) (CuspRing k)).comp (AdjoinRoot.ofAlgHom k _))
    (TrivSqZeroExt.inl (cuspY k) + TrivSqZeroExt.inr 1) (by
      simp only [cuspPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
      ext
      · simp [← cuspX_def, sq]
        linear_combination cuspY_sq k
      · simp [← cuspX_def, sq, MulOpposite.smul_eq_mul_unop]
        linear_combination cuspY k * (two_eq_zero_of_algebra h2 : (2 : CuspRing k) = 0))

/-- The ring map $`A \to A[\varepsilon]` sends $`a \in k[x]` to {lean}`a`. -/
@[simp]
theorem cuspDualMap_of (h2 : (2 : k) = 0) (a : Polynomial k) :
    cuspDualMap h2 (AdjoinRoot.of _ a) = TrivSqZeroExt.inl (AdjoinRoot.of _ a) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

/-- The ring map $`A \to A[\varepsilon]` sends $`x` to $`x`. -/
@[simp]
theorem cuspDualMap_cuspX (h2 : (2 : k) = 0) :
    cuspDualMap h2 (cuspX k) = TrivSqZeroExt.inl (cuspX k) := by
  rw [cuspX_def, cuspDualMap_of]

/-- The ring map $`A \to A[\varepsilon]` sends $`y` to $`y + \varepsilon`. -/
@[simp]
theorem cuspDualMap_cuspY (h2 : (2 : k) = 0) :
    cuspDualMap h2 (cuspY k) = TrivSqZeroExt.inl (cuspY k) + TrivSqZeroExt.inr 1 := by
  simp [cuspDualMap, cuspY_def]

/-- In characteristic $`2`, the partial derivative $`\partial/\partial y` of the cusp ring, as a
{lean}`k`-derivation: the $`\varepsilon`-component of the {lean}`k`-algebra map
$`A \to A[\varepsilon]`, $`x \mapsto x`, $`y \mapsto y + \varepsilon`, which lies over the identity
of $`A`. -/
def cuspDerivationY (h2 : (2 : k) = 0) : Derivation k (CuspRing k) (CuspRing k) :=
  (derivationToTrivSqZeroExtEquivLift k (CuspRing k) (CuspRing k)).symm ⟨cuspDualMap h2, by
    ext
    · simp
    · simp [← cuspY_def]⟩

/-- $`\partial/\partial y` sends {lean}`a` to the $`\varepsilon`-component of its image in
$`A[\varepsilon]`. -/
theorem cuspDerivationY_apply (h2 : (2 : k) = 0) (a : CuspRing k) :
    cuspDerivationY h2 a = (cuspDualMap h2 a).snd :=
  derivationToTrivSqZeroExtEquivLift_symm_apply _ a

/-- $`\partial y/\partial y = 1`. -/
@[simp]
theorem cuspDerivationY_cuspY (h2 : (2 : k) = 0) : cuspDerivationY h2 (cuspY k) = 1 := by
  simp [cuspDerivationY_apply]

/-- $`\partial x/\partial y = 0`. -/
@[simp]
theorem cuspDerivationY_cuspX (h2 : (2 : k) = 0) : cuspDerivationY h2 (cuspX k) = 0 := by
  simp [cuspDerivationY_apply]

/-- In characteristic $`2`, the quotient $`\Omega[A/k] \to A^1` of the differentials of the cusp
ring induced by $`\partial/\partial y`: $`dx \mapsto 0`, $`dy \mapsto 1`. -/
def cuspQuotient (h2 : (2 : k) = 0) :
    Ω[CuspRing k⁄k] →ₗ[CuspRing k] (Fin 1 → CuspRing k) :=
  LinearMap.pi fun _ ↦ (cuspDerivationY h2).liftKaehlerDifferential

/-- The quotient induced by $`\partial/\partial y` sends $`dx` to $`0`. -/
@[simp]
theorem cuspQuotient_D_cuspX (h2 : (2 : k) = 0) :
    cuspQuotient h2 (D k (CuspRing k) (cuspX k)) = 0 := by
  funext j
  simp [cuspQuotient]

/-- The quotient induced by $`\partial/\partial y` sends $`dy` to $`1`. -/
@[simp]
theorem cuspQuotient_D_cuspY (h2 : (2 : k) = 0) :
    cuspQuotient h2 (D k (CuspRing k) (cuspY k)) = 1 := by
  funext j
  simp [cuspQuotient]

/-- The quotient induced by $`\partial/\partial y` is surjective. -/
theorem cuspQuotient_surjective (h2 : (2 : k) = 0) : Function.Surjective (cuspQuotient h2) :=
  fun v ↦ ⟨v 0 • D k (CuspRing k) (cuspY k), funext fun j ↦ by
    rw [map_smul, cuspQuotient_D_cuspY, Subsingleton.elim j 0]
    simp⟩

/-- *The cusp over a field of characteristic $`2` has a locally free quotient of rank $`1` of its
differentials*: $`dx \mapsto 0`, $`dy \mapsto 1`. -/
theorem hasLocallyFreeQuotientOfDifferentials_cusp (h2 : (2 : k) = 0) :
    HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 :=
  hasLocallyFreeQuotientOfDifferentials_Spec_of_surjective k (.of (CuspRing k)) _
    (cuspQuotient_surjective h2)

-- The differentials still have the torsion relation `x² dx = 0`.
example (h2 : (2 : k) = 0) : cuspX k ^ 2 • D k (CuspRing k) (cuspX k) = 0 :=
  cuspX_sq_smul_D_cuspX_eq_zero h2

end

end TauCeti.CuspDifferentialsExample
