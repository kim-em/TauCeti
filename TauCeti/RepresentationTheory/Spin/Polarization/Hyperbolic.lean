/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.LinearAlgebra.Submodule.Prod.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Complement
import scripts.DocRoles

set_option doc.verso true

/-!
# The split polarization of a hyperbolic quadratic space

{name (scope := "TauCeti.RepresentationTheory.Spin.Polarization.Exists")}`TauCeti.SpinPolarizationData.ofNondegenerate`
produces polarization data for any finite-dimensional nondegenerate quadratic space over a separably
closed field, but it does so by normalizing an arbitrary form, so its two isotropic summands are not
given by a formula. A construction that has to exhibit the carrier of the spin representation
explicitly needs the split case written down instead.

This file writes it down. For a module $`M` over a commutative ring $`K`, Mathlib's
{name}`QuadraticForm.dualProd` applied to $`K` and $`M` is the hyperbolic form $`Q(f, m) = f(m)` on
$`\operatorname{Dual}_K(M) \times M`, and its two coordinate summands {name}`Submodule.snd` and
{name}`Submodule.fst` are isotropic and dually paired by construction:

$$`\operatorname{polar}_Q((f, m), (g, x)) = f(x) + g(m).`

{forward}`TauCeti.SpinPolarizationData.hyperbolic` packages them as a
{name}`TauCeti.SpinPolarizationData`, with the copy of $`M` as the exterior summand $`W`, the copy
of its dual as the contraction summand $`W'`, and no orthogonal remainder, so the spinor module
attached to it is the full exterior algebra of $`M`; it is an instance of
{name}`TauCeti.SpinPolarizationData.ofIsComplOfPairing`. The only hypothesis is that the evaluation
map {name}`Module.Dual.eval` of $`K` and $`M` into the double dual is injective, that is, that the
functionals on $`M` separate its points. This ensures that the polar pairing has trivial left
radical; by {name}`Module.eval_apply_injective` it holds for every projective module, in particular
over a field. The identification of $`W'` with the dual of $`W` needs no such hypothesis.

Nothing here constructs a Clifford action, a Lie algebra or a group: this file supplies the
decomposition data those constructions take as input, and it asserts nothing about the quadratic
space beyond the fields of the structure and the nondegeneracy they imply.

## Main definitions

* {forward}`TauCeti.SpinPolarizationData.hyperbolic`: the polarization data of
  {name}`QuadraticForm.dualProd`.
* {forward}`TauCeti.SpinPolarizationData.hyperbolicBasis`: the basis of the exterior summand
  transported from a basis of $`M`.

## Main results

* {forward}`TauCeti.SpinPolarizationData.hyperbolic_W`,
  {forward (full := TauCeti.SpinPolarizationData.hyperbolic_W')}`hyperbolic_W'` and
  {forward (full := TauCeti.SpinPolarizationData.hyperbolic_line)}`hyperbolic_line`: the summands of
  the constructed data.

## References

* C. Chevalley, _The Algebraic Theory of Spinors_, Chapter II, for the exterior model attached to
  a split decomposition.
* N. Bourbaki, _Algèbre_, Chapter 9, §4, for hyperbolic quadratic spaces.
-/

public section

open QuadraticMap

namespace TauCeti

universe u v w

variable {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]

namespace SpinPolarizationData

/-! ## The polarization data -/

/-- *The split polarization of a hyperbolic quadratic space.* For a module {lean}`M` over a
commutative ring {lean}`K` whose functionals separate points, the hyperbolic form $`Q(f, m) = f(m)`
on {lean}`Module.Dual K M × M` is polarized by its two coordinate summands, with no orthogonal
remainder.

The exterior summand {name}`W` is the copy of {lean}`M` and the contraction summand {name}`W'` is
the copy of its dual, so the spinor module attached to this datum is the full exterior algebra of
{lean}`M`. -/
noncomputable def hyperbolic (hM : Function.Injective (Module.Dual.eval K M)) :
    SpinPolarizationData (QuadraticForm.dualProd K M) :=
  ofIsComplOfPairing (Submodule.isCompl_fst_snd K (Module.Dual K M) M).symm
    (isTotallyIsotropic_iff.mpr fun v hv => by
      rw [QuadraticForm.dualProd_apply, Submodule.mem_snd.mp hv, LinearMap.zero_apply])
    (isTotallyIsotropic_iff.mpr fun v hv => by
      rw [QuadraticForm.dualProd_apply, Submodule.mem_fst.mp hv, map_zero])
    ((Submodule.fstEquiv K (Module.Dual K M) M) ≪≫ₗ
      (Submodule.sndEquiv K (Module.Dual K M) M).dualMap)
    (fun y x => by
      rw [polar_dualProd, Submodule.mem_snd.mp x.property, LinearMap.zero_apply, zero_add,
        LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Submodule.fstEquiv_apply,
        Submodule.sndEquiv_apply])
    (fun x hx => by
      refine Subtype.ext (Prod.ext (Submodule.mem_snd.mp x.property)
        ((injective_iff_map_eq_zero _).mp hM _ (LinearMap.ext fun f => ?_)))
      have := hx ⟨(f, 0), Submodule.mem_fst.mpr rfl⟩
      rwa [polar_dualProd, Submodule.mem_snd.mp x.property, LinearMap.zero_apply,
          zero_add] at this)

variable (hM : Function.Injective (Module.Dual.eval K M))

@[simp]
theorem hyperbolic_W : (hyperbolic hM).W = Submodule.snd K (Module.Dual K M) M :=
  ofIsComplOfPairing_W ..

@[simp]
theorem hyperbolic_W' : (hyperbolic hM).W' = Submodule.fst K (Module.Dual K M) M :=
  ofIsComplOfPairing_W' ..

@[simp]
theorem hyperbolic_line : (hyperbolic hM).line = ⊥ :=
  ofIsComplOfPairing_line ..

/-! ## The basis of the exterior summand -/

section Basis

variable {R : Type u} [CommSemiring R] {N : Type v} [AddCommMonoid N] [Module R N]

/-- A basis of {lean}`N` transported to its coordinate copy in {lean}`Module.Dual R N × N`. Over a
commutative ring this is a basis of the exterior summand of the hyperbolic polarization, by
{name}`TauCeti.SpinPolarizationData.hyperbolic_W`. The transport itself only needs a commutative
semiring. -/
noncomputable def hyperbolicBasis {ι : Type w} (b : Module.Basis ι R N) :
    Module.Basis ι R (Submodule.snd R (Module.Dual R N) N) :=
  b.map (Submodule.sndEquiv R (Module.Dual R N) N).symm

@[simp]
theorem coe_hyperbolicBasis_apply {ι : Type w} (b : Module.Basis ι R N) (i : ι) :
    ((hyperbolicBasis b i : Submodule.snd R (Module.Dual R N) N) : Module.Dual R N × N) =
      (0, b i) := by
  rw [hyperbolicBasis, Module.Basis.map_apply, Submodule.sndEquiv_symm_apply_coe]

end Basis

end SpinPolarizationData

end TauCeti
