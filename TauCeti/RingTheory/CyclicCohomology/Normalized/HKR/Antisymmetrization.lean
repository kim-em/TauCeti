/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.One
public import TauCeti.RingTheory.Kaehler.AlternatingLift
import TauCeti.RingTheory.CyclicCohomology.Normalized.Leibniz
import scripts.DocRoles

set_option doc.verso true

/-!
# The antisymmetrization map on Kähler forms

For a commutative $`R`-algebra $`A`, the antisymmetrized Hochschild classes
$`\varepsilon(a_0; a_1, \ldots, a_n)`, the classes of
$`\sum_{\sigma} \operatorname{sgn}(\sigma) a_0 \otimes a_{\sigma}(1) \otimes \cdots \otimes a_{\sigma}(n)`,
are alternating in $`a_1, \ldots, a_n`, linear in $`a_0` for the zeroth-factor action, and satisfy
the Leibniz rule in every slot. So they descend to the exterior powers of the Kähler differentials:
the antisymmetrization map

$`\varepsilon_n : \bigwedge_A^n \Omega_{A/R} \to \operatorname{HH}_n(A/R)`,
$`a_0 \, da_1 \land \cdots \land da_n \mapsto \varepsilon(a_0; a_1, \ldots, a_n)`,

is $`A`-linear for the zeroth-factor module structure on Hochschild homology. Composed with the HKR
projection $`\pi_n` it is multiplication by $`n!`, so $`\varepsilon_n` is injective when $`n!` is a
unit in $`A`, and in degree one it is the inverse of the HKR isomorphism
{forward_lean (ns := TauCeti.normalizedHochschildChains)}`hkrOneEquiv`.

## Main results

* {forward}`TauCeti.normalizedHochschildChains.hkrAntisymmetrization`: the map $`\varepsilon_n`.
* {forward}`TauCeti.normalizedHochschildChains.hkrAntisymmetrization_smul_ιMulti`: its value on
  $`a_0 da_1 \land \cdots \land da_n`.
* {forward}`TauCeti.normalizedHochschildChains.hkrHomologyProjection_hkrAntisymmetrization`:
  $`\pi_n \circ \varepsilon_n = n!`.
* {forward}`TauCeti.normalizedHochschildChains.hkrAntisymmetrization_injective`: injectivity when
  $`n!` is a unit.
* {forward}`TauCeti.normalizedHochschildChains.hkrOneEquiv_hkrAntisymmetrization`: the degree-one
  case.

## References

* V. Ginzburg, _Lectures on noncommutative geometry_, arXiv:math/0506603, §9.2.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The antisymmetrized classes with initial coefficient $`1` satisfy the Leibniz rule in every
slot, for the zeroth-factor module structure on Hochschild homology. -/
theorem antisymmetrizedClass_one_update_mul (n : ℕ) (a : Fin n → A) (i : Fin n) (x y : A) :
    letI := zerothFactorHomologyModule R A n
    antisymmetrizedClass R A n 1 (update a i (x * y)) =
      x • antisymmetrizedClass R A n 1 (update a i y) +
        y • antisymmetrizedClass R A n 1 (update a i x) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [antisymmetrizedClass_update_mul, zerothFactorHomologyModule_smul,
      zerothFactorHomologyModule_smul, zerothFactorHomologyAction_antisymmetrizedClass,
      zerothFactorHomologyAction_antisymmetrizedClass, mul_one, mul_one, one_mul, one_mul]

/-- *The antisymmetrization map*
$`\varepsilon_n : \bigwedge_A^n \Omega_{A/R} \to \operatorname{HH}_n(A/R)`, sending
$`da_1 \land \cdots \land da_n` to the class of
$`\sum_{\sigma} \operatorname{sgn}(\sigma) 1 \otimes a_{\sigma}(1) \otimes \cdots \otimes a_{\sigma}(n)`.
It is {lean}`A`-linear for the zeroth-factor module structure on Hochschild homology. -/
def hkrAntisymmetrization (n : ℕ) :
    letI := zerothFactorHomologyModule R A n
    ⋀[A]^n (Ω[A⁄R]) →ₗ[A] (chainComplex R A).homology n :=
  letI := zerothFactorHomologyModule R A n
  haveI := zerothFactorHomologyTower R A n
  KaehlerDifferential.liftExteriorPower (antisymmetrizedClass R A n 1)
    (antisymmetrizedClass_one_update_mul R A n)

/-- $`\varepsilon_n` sends $`da_1 \land \cdots \land da_n` to the antisymmetrized class
$`\varepsilon(1; a_1, \ldots, a_n)`. -/
@[simp]
theorem hkrAntisymmetrization_ιMulti (n : ℕ) (a : Fin n → A) :
    hkrAntisymmetrization R A n
        (exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D R A (a i)) =
      antisymmetrizedClass R A n 1 a :=
  letI := zerothFactorHomologyModule R A n
  haveI := zerothFactorHomologyTower R A n
  KaehlerDifferential.liftExteriorPower_ιMulti_D _ _ a

/-- $`\varepsilon_n` is linear for the zeroth-factor action on Hochschild homology. -/
theorem hkrAntisymmetrization_smul (n : ℕ) (x : A) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrAntisymmetrization R A n (x • ω) =
      zerothFactorHomologyAction R A n x (hkrAntisymmetrization R A n ω) :=
  letI := zerothFactorHomologyModule R A n
  (hkrAntisymmetrization R A n).map_smul x ω

/-- $`\varepsilon_n` sends $`a_0 da_1 \land \cdots \land da_n` to the antisymmetrized class
$`\varepsilon(a_0; a_1, \ldots, a_n)`. -/
theorem hkrAntisymmetrization_smul_ιMulti (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrAntisymmetrization R A n
        (a₀ • exteriorPower.ιMulti A n fun i ↦ KaehlerDifferential.D R A (a i)) =
      antisymmetrizedClass R A n a₀ a := by
  rw [hkrAntisymmetrization_smul, hkrAntisymmetrization_ιMulti,
    zerothFactorHomologyAction_antisymmetrizedClass, mul_one]

/-- *$`\pi_n \circ \varepsilon_n = n!`*: the HKR projection of the antisymmetrization of a form
{lean}`ω` is $`n! \cdot \omega`. -/
@[simp]
theorem hkrHomologyProjection_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrHomologyProjection R A n (hkrAntisymmetrization R A n ω) = n.factorial • ω := by
  -- `ε_n` is linear for the zeroth-factor module structure, which is not a global instance.
  let := zerothFactorHomologyModule R A n
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add ω η hω hη => rw [map_add, map_add, hω, hη, smul_add]
  | elem a₀ a =>
    rw [TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      hkrHomologyProjection_antisymmetrizedClass]

/-- When $`n!` is a unit in {lean}`A`, the antisymmetrization map $`\varepsilon_n` is injective,
since $`\pi_n \circ \varepsilon_n = n!` ({name}`hkrHomologyProjection_hkrAntisymmetrization`). -/
theorem hkrAntisymmetrization_injective {n : ℕ} (h : IsUnit (n.factorial : A)) :
    Injective (hkrAntisymmetrization R A n) := by
  intro ω η hωη
  have hπ := congrArg (hkrHomologyProjection R A n) hωη
  rw [hkrHomologyProjection_hkrAntisymmetrization, hkrHomologyProjection_hkrAntisymmetrization,
    ← Nat.cast_smul_eq_nsmul A, ← Nat.cast_smul_eq_nsmul A] at hπ
  exact h.smul_left_cancel.mp hπ

/-- *Degree one*: $`\varepsilon_1` is the inverse of the HKR isomorphism {name}`hkrOneEquiv`, read
through {lean}`⋀[A]^1 Ω[A⁄R] ≃ Ω[A⁄R]`. -/
theorem hkrOneEquiv_hkrAntisymmetrization (ω : ⋀[A]^1 (Ω[A⁄R])) :
    hkrOneEquiv R A (hkrAntisymmetrization R A 1 ω) = exteriorPower.oneEquiv A (Ω[A⁄R]) ω := by
  rw [hkrOneEquiv_apply, hkrHomologyProjection_hkrAntisymmetrization, Nat.factorial_one,
    one_smul]

/-- *Degree zero*: $`\varepsilon_0` sends {lean}`a₀`, as a $`0`-form, to the class of the zero-chain
{lean}`a₀`. -/
theorem hkrAntisymmetrization_zero (a₀ : A) :
    hkrAntisymmetrization R A 0 (exteriorPower.zeroEquiv A (Ω[A⁄R]) |>.symm a₀) =
      antisymmetrizedClass R A 0 a₀ Fin.elim0 := by
  rw [← hkrAntisymmetrization_smul_ιMulti]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

end TauCeti.normalizedHochschildChains
