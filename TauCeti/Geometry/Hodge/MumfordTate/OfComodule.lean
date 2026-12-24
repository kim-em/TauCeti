/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
public import TauCeti.Geometry.Hodge.MumfordTate.HodgeComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# From a representation of $`S` to a Hodge structure and back

Let $`V` be a finite-dimensional real representation of the Deligne torus $`S`, pure of weight $`n`:
its Hodge components $`V^{p,q}` ({name}`TauCeti.DeligneTorus.hodgeComponent`) vanish unless
$`p + q = n`. They form a Hodge decomposition of $`\mathbb{C} \otimes_{\mathbb{R}} V`
({name}`TauCeti.DeligneTorus.isHodgeDecomposition_hodgeComponent`), hence a Hodge structure $`hs`.
In a real basis $`e` of $`V`, whose complexification is fixed by the conjugation, $`hs` has a
coordinate morphism $`h : S \to \operatorname{GL}_{d,\mathbb{R}}`
({name}`TauCeti.Hodge.HodgeStructureOn.realCoordinateBialgHom`). This file proves that $`h` is the
coordinate morphism of $`V` itself in the basis $`e`
({forward}`TauCeti.DeligneTorus.realCoordinateBialgHom_ofDecomposition`), so that the representation
of $`S` defined by $`hs` is $`V`
({forward}`TauCeti.DeligneTorus.comoduleOfCoordinateBialgHom_ofDecomposition`).

Together with the round trip starting from a Hodge structure,
{name}`TauCeti.Hodge.HodgeStructureOn.ofDecomposition_isHodgeDecomposition_corestrictStandardComodule`,
this gives both round trips of the dictionary between real Hodge structures of weight $`n` and real
representations of $`S` pure of weight $`n`.

The proof compares the two morphisms on the generic matrix after the injective map
$`S \to \mathbb{C} \otimes_{\mathbb{R}} S \cong \mathbb{C}[\mathbb{Z}^2]`. On the side of $`V`, a
vector of $`V^{p,n-p}` has coaction $`v \otimes X^{(-p,p-n)}` over $`\mathbb{C}[\mathbb{Z}^2]`, so
the coefficient matrix of $`\mathbb{C} \otimes_{\mathbb{R}} V` in $`e` is the sum over $`p` of the
matrices of the Hodge projections times $`X^{(-p,p-n)}`, which is the matrix
{name}`TauCeti.Hodge.HodgeStructureOn.splitCoordinateMatrix` defining $`h`
({forward}`TauCeti.DeligneTorus.coefficientMatrix_baseChange_map_splittingBialgEquiv`).

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, *Hodge structures as representations of
  $`S`*, pp. 26–27.
-/

public section

open TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V] [Module.Finite ℝ V] {n : ℤ}
  (hV : ∀ p q, p + q ≠ n → hodgeComponent V p q = ⊥) {d : ℕ} (e : Module.Basis (Fin d) ℝ V)

/-- *The matrix coefficients of a pure representation of {name}`S`, read in
$`\mathbb{C}[\mathbb{Z}^2]`.* For a real representation {lean}`V` of {name}`S` pure of weight
{lean}`n` with a basis {lean}`e`, the coefficient matrix of $`\mathbb{C} \otimes_{\mathbb{R}} V` in
the complexification of {lean}`e`, mapped along the splitting
$`\mathbb{C} \otimes_{\mathbb{R}} S \cong \mathbb{C}[\mathbb{Z}^2]`, is the matrix
$`\sum_p P_p \cdot X^{(-p,\, p - n)}` of the Hodge projections $`P_p` of the Hodge structure formed
by the Hodge components of {lean}`V`. -/
theorem coefficientMatrix_baseChange_map_splittingBialgEquiv :
    letI := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
    (Comodule.coefficientMatrix (C := ℂ ⊗[ℝ] S) (e.baseChange ℂ)).map splittingBialgEquiv =
      (Hodge.HodgeStructureOn.ofDecomposition
        (isHodgeDecomposition_hodgeComponent hV)).splitCoordinateMatrix (e.baseChange ℂ) := by
  set hs := Hodge.HodgeStructureOn.ofDecomposition (isHodgeDecomposition_hodgeComponent hV)
  let _ := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
  -- the splitting `ℂ ⊗[ℝ] S ≅ ℂ[ℤ²]`, as a coalgebra map
  let f : ℂ ⊗[ℝ] S →ₗc[ℂ] MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) :=
    splittingBialgEquiv.toBialgHom.toCoalgHom
  let _ := Comodule.Corestrict (R := ℂ) (C := ℂ ⊗[ℝ] S) (M := ℂ ⊗[ℝ] V) f
  -- `Comodule.coefficientMatrix_corestrict` is stated for a coalgebra map; as functions, `f` is
  -- the splitting itself
  have hf : ⇑f = ⇑splittingBialgEquiv := rfl
  rw [← hf, ← Comodule.coefficientMatrix_corestrict]
  refine Matrix.ext fun i j ↦ ?_
  rw [Hodge.HodgeStructureOn.splitCoordinateMatrix_apply, Comodule.coefficientMatrix_apply,
    Comodule.matrixCoefficient_def]
  conv_lhs => rw [← hs.sum_proj_hodgeSupport (e.baseChange ℂ j)]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : hs.proj p (e.baseChange ℂ j) ∈ hodgeComponent V p (n - p) := by
    simpa [hs] using hs.proj_mem p (e.baseChange ℂ j)
  rw [hodgeComponent_def, DiagonalizableGroup.mem_weightSpace, neg_sub] at hp
  rw [Comodule.corestrict_coact_apply, hp]
  simp

/-- *From a representation of {name}`S` to a Hodge structure and back, on coordinate rings.* For a
real representation {lean}`V` of {name}`S` pure of weight {lean}`n` with a basis {lean}`e`, the
coordinate morphism $`S \to \operatorname{GL}_{d,\mathbb{R}}` of the Hodge structure formed by the
Hodge components of {lean}`V`, in the complexification of {lean}`e`, is the coordinate morphism of
{lean}`V` in {lean}`e`. -/
theorem realCoordinateBialgHom_ofDecomposition :
    (Hodge.HodgeStructureOn.ofDecomposition
        (isHodgeDecomposition_hodgeComponent hV)).realCoordinateBialgHom
      e.complexificationConjugation_toEquiv_baseChange = Comodule.coordinateBialgHom e := by
  let _ := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
  have hinj : Function.Injective fun s : S ↦
      splittingBialgEquiv ((1 : ℂ) ⊗ₜ[ℝ] s) :=
    splittingBialgEquiv.injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap ℝ ℂ).injective)
  refine BialgHom.coe_toAlgHom_injective (coordinateHopfAlgebra_algHom_ext ℝ d fun i j ↦ hinj ?_)
  simp only [BialgHom.coe_toAlgHom]
  rw [Hodge.HodgeStructureOn.one_tmul_realCoordinateBialgHom,
    Hodge.HodgeStructureOn.complexCoordinateBialgHom_one_tmul_X,
    BialgEquiv.apply_symm_apply, Comodule.coordinateBialgHom_X,
    ← coefficientMatrix_baseChange_map_splittingBialgEquiv hV,
    Comodule.coefficientMatrix_baseChange]
  simp only [Matrix.map_apply, TensorProduct.mk_apply]

/-- *From a representation of {name}`S` to a Hodge structure and back.* The representation of
{name}`S` on {lean}`V` read off, through the basis {lean}`e`, from the Hodge structure formed by the
Hodge components of {lean}`V` is the original representation. -/
theorem comoduleOfCoordinateBialgHom_ofDecomposition :
    e.comoduleOfCoordinateBialgHom
        ((Hodge.HodgeStructureOn.ofDecomposition
          (isHodgeDecomposition_hodgeComponent hV)).realCoordinateBialgHom
            e.complexificationConjugation_toEquiv_baseChange) = ‹Comodule ℝ S V› := by
  rw [realCoordinateBialgHom_ofDecomposition hV,
    Module.Basis.comoduleOfCoordinateBialgHom_coordinateBialgHom]

end TauCeti.DeligneTorus
