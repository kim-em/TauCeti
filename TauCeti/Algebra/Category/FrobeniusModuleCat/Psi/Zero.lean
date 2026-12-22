/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Psi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\psi = 0` decomposition of a linearized Frobenius module

Let $`M` be a linearized Frobenius module over $`(S, \sigma)` with Frobenius $`F`, and let $`\psi`
$`=` {name}`TauCeti.FrobeniusModuleCat.psi` applied to $`M` and $`r` be its operator $`\psi` along a
scalar $`\psi` $`r`. Both $`F` and $`\psi` are additive but not $`S`-linear; since
$`F (a \cdot m) = \sigma a \cdot F m` and $`\psi(\sigma(a) \cdot x) = a \cdot \psi(x)`, both are
linear over the fixed ring $`S^{\sigma = 1}`. This file records $`\psi` as an
$`S^{\sigma = 1}`-linear endomorphism, the counterpart of
{name}`TauCeti.FrobeniusModuleCat.fixedRingFrobenius`, so that the theory of linear endomorphisms
applies to it, for instance the $`\psi` complex {name}`Module.End.psiComplex`.

When $`r(1) = 1`, $`\psi` is a left inverse of $`F`, so $`M` is the direct sum of $`F(M)` and the
kernel $`M^{\psi = 0}` of $`\psi`
({name (scope := "TauCeti.LinearAlgebra.LinearMap.Comp")}`LinearMap.isCompl_range_ker_of_leftInverse`
in {module -checked}`TauCeti.LinearAlgebra.LinearMap.Comp`, applied to
{forward}`TauCeti.FrobeniusModuleCat.leftInverse_fixedRingPsi_fixedRingFrobenius`), and
$`1 - F \circ \psi` is the projection onto $`M^{\psi = 0}` along $`F(M)`
({name (scope := "TauCeti.LinearAlgebra.Projection.LeftInverse")}`LinearMap.projection_ker_range_of_comp_eq_id`
in {module -checked}`TauCeti.LinearAlgebra.Projection.LeftInverse`).

## Main definitions

* {forward}`TauCeti.FrobeniusModuleCat.fixedRingPsi`: the operator $`\psi` as an
  $`S^{\sigma = 1}`-linear endomorphism.

## Main results

* {forward}`TauCeti.FrobeniusModuleCat.leftInverse_fixedRingPsi_fixedRingFrobenius`: if $`r(1) = 1`,
  then $`\psi \circ F = id` as $`S^{\sigma = 1}`-linear endomorphisms.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
-/

public section

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}
  (r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S) (M : FrobeniusModuleCat σ)

/-- The operator $`\psi` of a linearized Frobenius module as an endomorphism linear over the fixed
ring $`S^{\sigma = 1}`, which it is because $`\psi(\sigma(a) \cdot x) = a \cdot \psi(x)`. -/
noncomputable def fixedRingPsi : Module.End (σ.eqLocus (RingHom.id S)) M.carrier where
  toFun := M.psi r
  map_add' := (M.psi r).hom.map_add
  map_smul' a m := by
    have ha : σ a = a := a.prop
    simpa only [Subring.smul_def, ha, RingHom.id_apply] using M.psi_smul r a m

@[simp]
theorem fixedRingPsi_apply (m : M.carrier) : M.fixedRingPsi r m = M.psi r m := (rfl)

/-- If $`r(1) = 1`, then $`\psi` is a left inverse of the Frobenius, as $`S^{\sigma = 1}`-linear
endomorphisms. -/
theorem leftInverse_fixedRingPsi_fixedRingFrobenius (h : r (1 : S) = 1) :
    Function.LeftInverse (M.fixedRingPsi r) M.fixedRingFrobenius := fun m ↦ by
  rw [fixedRingPsi_apply, fixedRingFrobenius_apply, M.leftInverse_psi_frobenius r h m]

end TauCeti.FrobeniusModuleCat
