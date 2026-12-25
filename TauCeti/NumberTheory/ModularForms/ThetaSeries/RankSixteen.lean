/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.NumberTheory.IntegralLattice.EvenUnimodular.Genus
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Eisenstein
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta series does not determine the lattice

Every even unimodular lattice of rank $`16` has theta series $`E_4^2`
({name}`ZLattice.IsEven.thetaSeries_eq_E₄_sq`). Transferred to the real model of a positive definite
rational lattice, this applies to $`E_8 \oplus E_8` ({lean}`TauCeti.IntegralLattice.e8PowLattice 2`)
and $`D_{16}^+` ({lean}`TauCeti.IntegralLattice.checkerboardPlusLattice (8 * 2) _`), which are even
and unimodular of rank $`16`, so their real models have the same theta series. The index of
$`D_{16}^+` is written $`8 \cdot 2` rather than $`16` on purpose: this is the form in which
{name}`TauCeti.IntegralLattice.isEmpty_isometry_e8PowLattice_checkerboardPlusLattice` states the
non-isometry at $`k = 2`, so the two halves below are about the same term.

The two lattices are nevertheless not isometric: the roots of $`E_8 \oplus E_8` span it, while those
of $`D_{16}^+` lie in the checkerboard lattice $`D_{16}` of index two. A real linear isometry
carrying one real model onto the other would induce an isometry of the rational lattices
({name}`TauCeti.IntegralLattice.Isometry.ofRealModel`), so no such isometry exists. Together these
say that the theta series of a positive definite lattice does not determine its isometry class, even
among the even unimodular lattices of a given rank.

## Main results

* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_eq_E₄_sq`: the real model of an even
  unimodular positive definite rational lattice of rank $`16` has theta series $`E_4^2`.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_e8PowLattice_two`:
  $`\Theta_{E_8 \oplus E_8} = E_4^2`.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_checkerboardPlusLattice_sixteen`:
  $`\Theta_{D_{16}^+} = E_4^2`.
* {forward}`TauCeti.IntegralLattice.not_forall_exists_map_eq_of_thetaSeries_eq`: there are even
  unimodular full lattices with equal theta series that are not carried onto each other by any
  linear isometry of the ambient spaces.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter VII, §6.6.
* J. Milnor, _Eigenvalues of the Laplace operator on certain manifolds_, Proc. Nat. Acad. Sci.
  U.S.A. 51 (1964), 542.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 16, §1.
-/

public section

open ModularForm

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-! ### The theta series -/

/-- *The theta series of an even unimodular lattice of rank $`16` is $`E_4^2`*, for the real model
of a positive definite rational lattice. -/
theorem thetaSeries_realModel_eq_E₄_sq {M : IntegralLattice V} (hM : M.IsPosDef)
    (heM : M.IsEven) (huM : M.IsUnimodular) (hV : Module.finrank ℚ V = 16) :
    ZLattice.thetaSeries (M.realModel hM) = E₄ ^ 2 :=
  ((M.isEven_realModel_iff hM).mpr heM).thetaSeries_eq_E₄_sq
    ((M.isUnimodular_realModel_iff hM).mpr huM)
    (by rw [RealModelSpace.finrank_eq, finrank_carrier, hV])

/-- *The theta series of $`E_8 \oplus E_8` is $`E_4^2`.* -/
theorem thetaSeries_realModel_e8PowLattice_two :
    ZLattice.thetaSeries ((e8PowLattice 2).realModel (isPosDef_e8PowLattice 2)) = E₄ ^ 2 :=
  thetaSeries_realModel_eq_E₄_sq _ (isEven_e8PowLattice 2) (isUnimodular_e8PowLattice 2) (by simp)

/-- *The theta series of $`D_{16}^+` is $`E_4^2`.* -/
theorem thetaSeries_realModel_checkerboardPlusLattice_sixteen :
    ZLattice.thetaSeries ((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).realModel
      (isPosDef_checkerboardPlusLattice _ _)) = E₄ ^ 2 :=
  thetaSeries_realModel_eq_E₄_sq _ (isEven_checkerboardPlusLattice _ _)
    (isUnimodular_checkerboardPlusLattice _ _) (by simp)

/-! ### Non-isometry -/

/-- *The theta series does not determine the lattice.* There are even unimodular full lattices
$`L \subseteq E` and $`M \subseteq F` with $`\Theta_L = \Theta_M` such that no linear isometry
$`E \simeq F` carries $`L` onto $`M`: the real models of $`E_8 \oplus E_8` and $`D_{16}^+`, whose
theta series are both $`E_4^2`. -/
theorem not_forall_exists_map_eq_of_thetaSeries_eq :
    ¬ ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (L : Submodule ℤ E) (M : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L]
      [DiscreteTopology M] [IsZLattice ℝ M], ZLattice.IsEven L → ZLattice.IsUnimodular L →
      ZLattice.IsEven M → ZLattice.IsUnimodular M →
      ZLattice.thetaSeries L = ZLattice.thetaSeries M →
      ∃ f : E ≃ₗᵢ[ℝ] F, L.map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap = M := fun h ↦
  have ⟨f, hf⟩ := h _ _ _ _
    (((e8PowLattice 2).isEven_realModel_iff _).mpr (isEven_e8PowLattice 2))
    (((e8PowLattice 2).isUnimodular_realModel_iff _).mpr (isUnimodular_e8PowLattice 2))
    (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isEven_realModel_iff
      (isPosDef_checkerboardPlusLattice _ _)).mpr (isEven_checkerboardPlusLattice _ _))
    (((checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).isUnimodular_realModel_iff
      (isPosDef_checkerboardPlusLattice _ _)).mpr (isUnimodular_checkerboardPlusLattice _ _))
    (thetaSeries_realModel_e8PowLattice_two.trans
      thetaSeries_realModel_checkerboardPlusLattice_sixteen.symm)
  map_realModel_ne_realModel (isEmpty_isometry_e8PowLattice_checkerboardPlusLattice le_rfl) f hf

end TauCeti.IntegralLattice
