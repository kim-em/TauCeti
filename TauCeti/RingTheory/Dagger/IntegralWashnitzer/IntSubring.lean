/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.IntSubring
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Monsky–Washnitzer algebra is the integral subring of $`K\langle X\rangle^\dagger`

Let $`K` be a complete nontrivially normed ultrametric field and $`W = K\langle X\rangle^\dagger`
the Monsky–Washnitzer algebra in finitely many variables. Its integral subring
$`W^{\mathrm{int}} = \{f \mid |f|_{\sup} \le 1\}` ({name}`TauCeti.Dagger.intSubring`) is the Gauss
unit ball of $`W`, which is exactly the integral Monsky–Washnitzer algebra
$`K^\circ\langle X\rangle^\dagger` of overconvergent series with coefficients in $`K^\circ`.

## Main results

* {forward}`TauCeti.Dagger.intWashnitzerAlgebra.range_toWashnitzerAlgebra`:
  $`W^{\mathrm{int}} = K^\circ\langle X\rangle^\dagger` inside $`W`.
* {forward}`TauCeti.Dagger.intWashnitzerAlgebra.algEquivIntSubalgebra`: the induced isomorphism
  $`K^\circ\langle X\rangle^\dagger \simeq_{K^\circ\text{-alg}} W^{\mathrm{int}}` of
  $`K^\circ`-algebras onto the integral subalgebra, with
  {forward}`TauCeti.Dagger.intWashnitzerAlgebra.coe_algEquivIntSubalgebra` and
  {forward}`TauCeti.Dagger.intWashnitzerAlgebra.coe_algEquivIntSubalgebra_symm` describing it and
  its inverse on series.

## References

* K. Kedlaya, _Finiteness of rigid cohomology with coefficients_, Duke Math. J. 134 (2006),
  §3.2.
-/

public section

namespace TauCeti.Dagger.intWashnitzerAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (σ : Type*) [Finite σ]

/-- *$`W^{\mathrm{int}} = K^\circ\langle X\rangle^\dagger`.* The integral subring of the
Monsky–Washnitzer algebra $`W = K\langle X\rangle^\dagger` is the integral Monsky–Washnitzer algebra
of overconvergent series with coefficients in $`K^\circ`. -/
theorem range_toWashnitzerAlgebra :
    (toWashnitzerAlgebra σ K).range = intSubring K (washnitzerAlgebra σ K) := by
  have hle : (intWashnitzerAlgebra σ K : Set (MvPowerSeries σ K)) ⊆ washnitzerAlgebra σ K :=
    intWashnitzerAlgebra_le
  have h : ⇑(toWashnitzerAlgebra σ K) = Set.inclusion hle :=
    funext fun f ↦ Subtype.ext <| (coe_toWashnitzerAlgebra f).trans (Set.coe_inclusion hle f).symm
  rw [← SetLike.coe_set_eq, RingHom.coe_range, h, Set.range_inclusion hle]
  ext f
  exact mem_intWashnitzerAlgebra_iff_norm_le_one.trans
    washnitzerAlgebra.mem_intSubring_iff_norm_le_one.symm

/-- The $`K^\circ`-algebra isomorphism
$`K^\circ\langle X\rangle^\dagger \simeq_{K^\circ\text{-alg}} W^{\mathrm{int}}` between the integral
Monsky–Washnitzer algebra and the integral subalgebra of $`W = K\langle X\rangle^\dagger`: the
inclusion of $`K^\circ\langle X\rangle^\dagger` into $`W` is an isomorphism onto $`W^{\mathrm{int}}`
({name}`range_toWashnitzerAlgebra`). -/
noncomputable def algEquivIntSubalgebra :
    intWashnitzerAlgebra σ K ≃ₐ[Subring.unitClosedBall K]
      intSubalgebra K (washnitzerAlgebra σ K) :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom (Subring.unitClosedBall K)
    (intWashnitzerAlgebra σ K) (washnitzerAlgebra σ K))
    fun _ _ h ↦ toWashnitzerAlgebra_injective (by simpa using h)).trans <|
    Subalgebra.equivOfEq _ _ <| by
      ext f
      rw [AlgHom.mem_range, mem_intSubalgebra, ← range_toWashnitzerAlgebra, RingHom.mem_range]
      simp

/-- The isomorphism $`K^\circ\langle X\rangle^\dagger \simeq_{K^\circ\text{-alg}} W^{\mathrm{int}}`
is the inclusion {name}`toWashnitzerAlgebra` on series. -/
@[simp]
theorem coe_algEquivIntSubalgebra (f : intWashnitzerAlgebra σ K) :
    (algEquivIntSubalgebra σ f : washnitzerAlgebra σ K) = toWashnitzerAlgebra σ K f := by
  simp only [algEquivIntSubalgebra, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply]
  -- The injectivity proof is stored with its unfolded type, so `rw`/`simp` cannot match
  -- `AlgEquiv.ofInjective_apply`; applying the lemma as a term unifies it.
  exact (AlgEquiv.ofInjective_apply _ _ f).trans (algebraMap_apply f)

/-- The inverse isomorphism
$`W^{\mathrm{int}} \simeq_{K^\circ\text{-alg}} K^\circ\langle X\rangle^\dagger` does not change the
underlying series. -/
@[simp]
theorem coe_algEquivIntSubalgebra_symm (f : intSubalgebra K (washnitzerAlgebra σ K)) :
    (((algEquivIntSubalgebra σ).symm f : intWashnitzerAlgebra σ K) : MvPowerSeries σ K) =
      ((f : washnitzerAlgebra σ K) : MvPowerSeries σ K) := by
  rw [← coe_toWashnitzerAlgebra, ← coe_algEquivIntSubalgebra, AlgEquiv.apply_symm_apply]

end TauCeti.Dagger.intWashnitzerAlgebra
