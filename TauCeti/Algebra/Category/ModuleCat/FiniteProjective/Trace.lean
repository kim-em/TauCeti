/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Rigid
public import TauCeti.CategoryTheory.Linear.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# The categorical trace of a finite projective module

In a symmetric monoidal category, an endomorphism $`f` of an object $`M` with a right dual $`Y` has
a categorical trace: the scalar endomorphism of the unit obtained by closing $`f` into a loop,
$`\eta_{M,Y} \gg f \triangleright Y \gg \beta_{M,Y} \gg \varepsilon_{M,Y}`. This file identifies it,
for modules over a commutative ring $`R`, with the trace {name}`LinearMap.projectiveTrace` applied
to $`R`, $`M` and $`f` of an endomorphism of a finite projective module, the contraction of
{forward_lean}`(dualTensorHomEquiv R M M).symm f`, where the endomorphism $`r \mapsto r \cdot c` of
the unit $`R` is identified with the scalar $`c` by evaluation at $`1`.

The comparison holds for every right dual $`Y` of $`M` in {name}`ModuleCat` over $`R`, not only the
algebraic dual: writing the coevaluation as $`1 \mapsto \sum_i m_i \otimes y_i`, the zigzag identity
says that the functionals $`m \mapsto \varepsilon(y_i \otimes m)` and the vectors $`m_i` form a
finite dual basis of $`M` ({name}`ModuleCat.dualTensorHom_comm_lTensor_coevaluation`), and both
traces of $`f` are $`\sum_i \varepsilon(y_i \otimes f(m_i))`.

Applied to the rigid symmetric category of finite projective modules with its canonical spherical
structure, this computes the categorical trace {name}`TauCeti.trace` and the quantum dimension
{name}`TauCeti.quantumDim` in terms of {name}`LinearMap.projectiveTrace`. The quantum dimension of
$`M` is $`tr_M(id)`, whose image in each localisation $`R_{\mathfrak{p}}` is the rank of $`M` at
$`\mathfrak{p}` ({name}`LinearMap.algebraMap_projectiveTrace_id`); it need not be constant when
$`\operatorname{Spec} R` is disconnected (for example for the ideal $`\mathbb{Q} \times 0` of
$`\mathbb{Q} \times \mathbb{Q}`).

## Main statements

* {forward}`LinearMap.projectiveTrace_eq_categoricalTrace`: for an exact pairing $`(M, Y)` in
  {name}`ModuleCat` over $`R` with $`M` finite projective, the categorical trace of $`f`, evaluated
  at $`1`, is {name}`LinearMap.projectiveTrace` applied to $`R`, $`M` and $`f`.
* {forward}`TauCeti.FiniteProjectiveModules.trace_eq_smul`: in the category of finite projective
  modules with its canonical spherical structure, {tactic}`trace f` is multiplication by the
  projective trace of $`f`.
* {forward}`TauCeti.FiniteProjectiveModules.quantumDim_eq_smul`: the quantum dimension of a finite
  projective module is multiplication by the projective trace of its identity.

## References

* The Stacks Project, Exercise 111.22.6 (Tag 02DU), for the trace of an endomorphism of a finite
  locally free module.
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7, for
  categorical traces in rigid monoidal categories.
-/

public section

open CategoryTheory MonoidalCategory Module

universe u

namespace LinearMap

variable {R : Type u} [CommRing R]

/-- The categorical trace of an endomorphism {lean}`f` of a finite projective module {lean}`M` in
the symmetric monoidal category {lean}`ModuleCat R`, computed with any right dual {lean}`Y` of
{lean}`M` and evaluated at $`1`, is the projective trace of {lean}`f`. -/
theorem projectiveTrace_eq_categoricalTrace {M Y : ModuleCat.{u} R} [ExactPairing M Y]
    [Module.Finite R M] [Module.Projective R M] (f : M ⟶ M) :
    (η_ M Y ≫ f ▷ Y ≫ (β_ M Y).hom ≫ ε_ M Y).hom 1 = projectiveTrace R M f.hom := by
  -- With the functionals `m ↦ ε(y ⊗ m)`, the coevaluation is a finite dual basis.
  rw [← comp_id f.hom, ← ModuleCat.dualTensorHom_comm_lTensor_coevaluation M (Y := Y)]
  exact (projectiveTrace_comp_dualTensorHom_comm_lTensor f.hom _ (ε_ M Y).hom).symm

end LinearMap

namespace TauCeti.FiniteProjectiveModules

variable {R : Type u} [CommRing R]

/-- Evaluating the categorical trace of an endomorphism {lean}`f` of a finite projective module at
$`1 : R` gives its projective trace. Here the category of finite projective modules over {lean}`R`
carries its canonical spherical structure as a symmetric rigid category. -/
theorem trace_hom_hom_one {M : (finiteProjectiveModules R).FullSubcategory} (f : M ⟶ M) :
    (trace f).hom.hom 1 = LinearMap.projectiveTrace R M.obj f.hom.hom := by
  rw [trace_eq_braiding]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.whiskerRight_def,
    ObjectProperty.homMk_hom, evaluation_hom, coevaluation_hom, braiding_hom_hom]
  -- This is the comparison for the algebraic dual in `ModuleCat R`: the object `Mᘁ.obj` is
  -- `ModuleCat.of R (Module.Dual R M.obj)` by definition (`rightDual_eq`, `dual_obj`).
  exact LinearMap.projectiveTrace_eq_categoricalTrace f.hom

/-- In the category of finite projective modules over {lean}`R`, with its canonical spherical
structure as a symmetric rigid category, the categorical trace of {lean}`f` is multiplication by the
projective trace of {lean}`f` on the unit {lean}`R`. -/
@[simp]
theorem trace_eq_smul {M : (finiteProjectiveModules R).FullSubcategory} (f : M ⟶ M) :
    trace f = LinearMap.projectiveTrace R M.obj f.hom.hom •
      𝟙 (𝟙_ (finiteProjectiveModules R).FullSubcategory) := by
  ext : 2
  refine LinearMap.ext_ring ?_
  rw [trace_hom_hom_one]
  simp [ObjectProperty.smul_hom]

/-- The quantum dimension of a finite projective module is multiplication by the projective trace of
its identity, whose image at each prime $`\mathfrak{p}` is the rank of {lean}`M` at $`\mathfrak{p}`.
-/
@[simp]
theorem quantumDim_eq_smul (M : (finiteProjectiveModules R).FullSubcategory) :
    quantumDim M = LinearMap.projectiveTrace R M.obj LinearMap.id •
      𝟙 (𝟙_ (finiteProjectiveModules R).FullSubcategory) := by
  rw [← trace_id, trace_eq_smul, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id]

end TauCeti.FiniteProjectiveModules
