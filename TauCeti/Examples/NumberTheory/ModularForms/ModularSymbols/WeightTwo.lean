/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for weight-two boundary periods at level eleven

In weight two a period of a cusp form on $`\Gamma_1(N)` vanishes on $`(D - \gamma D) \otimes P` for
every $`\gamma \in \Gamma_1(N)`, since the coefficient module $`\operatorname{Sym}^0` is trivial
({name}`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`). The check takes the
nonzero cusp form $`f = \eta(z)^2 \eta(11 z)^2` of weight two on $`\Gamma_1(11)`, for which
$`2 \langle f, f\rangle` is positive. So $`2 \langle f, f\rangle` is not a scalar multiple of a
weight-two boundary period of $`f`, and no identity of that shape expresses the Petersson norm of
$`f`.

Here $`\langle f, f\rangle` is the Petersson product of level eleven,
{name}`CuspForm.peterssonInnerCosets`: the integral of $`|f(\tau)|^2 (\operatorname{Im} \tau)^2`
over $`\Gamma_1(11) \backslash \mathbb{H}`, taken as a sum over the cosets of
$`\Gamma_1(11) \cdot \{\pm I\}` in $`\operatorname{SL}(2, \mathbb{Z})` of integrals over translates
of the fundamental domain $`\mathcal{D}` of $`\operatorname{SL}(2, \mathbb{Z})`. It is not divided
by the volume of $`\Gamma_1(11) \backslash \mathbb{H}`, which does not change its sign. The
level-one pairing {name}`CuspForm.peterssonInnerFd` integrates over $`\mathcal{D}` alone and is not
used here.

## Main results

* {forward (full := TauCeti.Examples.WeightTwoBoundaryPeriod.exists_etaQuotient_eleven_two_mul_peterssonInnerCosets_ne_mul_boundaryPeriod)}`exists_etaQuotient_eleven_two_mul_peterssonInnerCosets_ne_mul_boundaryPeriod`:
  the cusp form $`f` of weight two on $`\Gamma_1(11)` whose function is $`\eta(z)^2 \eta(11 z)^2`
  has $`0 < 2 \langle f, f\rangle`, and $`2 \langle f, f\rangle` is not $`c` times the period of
  $`f` on $`(D - \gamma D) \otimes P` for any $`c \in \mathbb{C}` and $`\gamma \in \Gamma_1(11)`.
-/

public section

open CongruenceSubgroup CuspForm Matrix.SpecialLinearGroup MvPolynomial Representation
  TauCeti.ModularForm TauCeti.ModularSymbols TensorProduct
open scoped ComplexOrder MatrixGroups

namespace TauCeti.Examples.WeightTwoBoundaryPeriod

-- For every `N`, a weight-two period of a cusp form on `Γ₁(N)` vanishes on `(D - γ D) ⊗ P` for
-- `γ ∈ Γ₁(N)`.
example (N : ℕ) [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (D : degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0) :
    periodMap ℤ (Gamma1 N) (by norm_num) f
      (Coinvariants.mk _ ((D - degreeZeroRep ℤ γ D) ⊗ₜ P)) = 0 :=
  periodMap_mk_sub_degreeZeroRep_tmul_eq_zero _ f hγ D P

/-- *$`2 \langle f, f\rangle` is not a multiple of a weight-two boundary period at level eleven.*
The eta quotient $`\eta(z)^2 \eta(11 z)^2` is a cusp form $`f` of weight two on $`\Gamma_1(11)`
({name}`TauCeti.ModularForm.etaQuotientCuspForm`: the exponents sum to $`2 \cdot 2` and both
congruence sums are $`2 + 22 = 24`). It does not vanish on the upper half-plane, so
$`2 \langle f, f\rangle` is a positive real number ({name}`CuspForm.peterssonInnerCosets_definite`),
while the period of $`f` on $`(D - \gamma D) \otimes P` is zero for every $`\gamma \in \Gamma_1(11)`
({name}`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`).

The pairing is the Petersson product of level eleven, {name}`CuspForm.peterssonInnerCosets`, an
integral over $`\Gamma_1(11) \backslash \mathbb{H}`, not the level-one pairing
{name}`CuspForm.peterssonInnerFd` over $`\mathcal{D}`. -/
theorem exists_etaQuotient_eleven_two_mul_peterssonInnerCosets_ne_mul_boundaryPeriod :
    ∃ f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2,
      ⇑f = (fun τ : UpperHalfPlane ↦ etaQuotient 11 (fun _ ↦ 2) τ) ∧
        0 < 2 * peterssonInnerCosets f f ∧
        ∀ (c : ℂ) {γ : SL(2, ℤ)}, γ ∈ Gamma1 11 →
          ∀ (D : degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0),
            2 * peterssonInnerCosets f f ≠
              c * periodMap ℤ (Gamma1 11) (by norm_num) f
                (Coinvariants.mk _ ((D - degreeZeroRep ℤ γ D) ⊗ₜ P)) := by
  have hdiv : (11 : ℕ).divisors = {1, 11} := by decide
  let f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 :=
    etaQuotientCuspForm 11 (fun _ ↦ 2) 2 (by rw [hdiv]; decide) (by rw [hdiv]; decide)
      (by rw [hdiv]; decide) (by
        simp only [hdiv, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          etaQuotientOrder_def, Finset.sum_pair (show (1 : ℕ) ≠ 11 by decide)]
        norm_num)
  have hf : peterssonInnerCosets f f ≠ 0 := fun h ↦
    etaQuotientCuspForm_ne_zero _ _ _ _ _ _ _ (peterssonInnerCosets_definite f h)
  have him := peterssonInnerCosets_self_im f
  have hre : 0 < (peterssonInnerCosets f f).re :=
    (peterssonInnerCosets_self_re_nonneg f).lt_of_ne fun h ↦ hf (Complex.ext h.symm him)
  have hpos : 0 < 2 * peterssonInnerCosets f f :=
    mul_pos (by norm_num) (Complex.lt_def.mpr ⟨hre, him.symm⟩)
  refine ⟨f, coe_etaQuotientCuspForm .., hpos, fun c γ hγ D P ↦ ?_⟩
  rw [periodMap_mk_sub_degreeZeroRep_tmul_eq_zero _ f hγ D P, mul_zero]
  exact hpos.ne'

end TauCeti.Examples.WeightTwoBoundaryPeriod
