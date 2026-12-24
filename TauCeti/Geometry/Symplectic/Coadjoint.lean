/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Symplectic.ExistsCompatible
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# Coadjoint tangent spaces are symplectic

For a real Lie algebra $`L` and $`\nu \in L^*`, the Kirillov–Kostant–Souriau form
$`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])` on the algebraic tangent model $`L / L_{\nu}` of
the coadjoint orbit through $`\nu` ({name}`Module.Dual.kksForm`) is alternating and nondegenerate.
This file packages it as a linear {name}`TauCeti.SymplecticForm`
({forward_lean}`Module.Dual.kksSymplecticForm ν`). When $`L` is the Lie algebra of a Lie group
whose coadjoint orbit through $`\nu` is a smooth homogeneous space, this is the pointwise value at
$`\nu` of the symplectic form of the orbit. When $`L / L_{\nu}` is finite-dimensional, its
dimension is even ({forward}`Module.Dual.even_finrank_quotient_lieAnnihilator`). On a
complement $`\mathfrak{q}` of $`L_{\nu}` in $`L`, the Kirillov form $`\nu([\xi, \eta])` itself is
symplectic ({forward}`Module.Dual.kirillovSymplecticForm`).

The algebraic naturality of the KKS form becomes a statement about symplectomorphisms: along a
surjective Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f`, the equivalence
$`[\xi] \mapsto [f \xi]` is a symplectomorphism from $`\omega_{\nu}` to $`\omega_{\nu}'`
({forward}`Module.Dual.isSymplectomorphism_quotientLieAnnihilatorEquiv`), and for a product
functional $`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` on $`L_1 \times L_2` the
equivalence $`[(\xi_1, \xi_2)] \mapsto ([\xi_1], [\xi_2])` is a symplectomorphism onto the direct
sum of $`\omega_{\nu_1}` and $`\omega_{\nu_2}`
({forward}`Module.Dual.isSymplectomorphism_quotientLieAnnihilatorProdEquiv`).

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

open Module TauCeti

namespace Module.Dual

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] (ν : Dual ℝ L)

/-- The Kirillov–Kostant–Souriau form $`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])` on the
algebraic tangent model $`L / L_{\nu}` of the coadjoint orbit through {lean}`ν`, as a linear
symplectic form. -/
noncomputable def kksSymplecticForm : SymplecticForm (L ⧸ (lieAnnihilator ℝ L ν).toSubmodule) where
  toBilinForm := ν.kksForm
  isAlt := ν.isAlt_kksForm
  nondegenerate := ν.kksForm_nondegenerate

@[simp]
theorem kksSymplecticForm_toBilinForm : ν.kksSymplecticForm.toBilinForm = ν.kksForm :=
  (rfl)

/-- The algebraic tangent model $`L / L_{\nu}` of a coadjoint orbit of a real Lie algebra, when
finite-dimensional, has even dimension, since it carries the symplectic form $`\omega_{\nu}`. -/
theorem even_finrank_quotient_lieAnnihilator
    [FiniteDimensional ℝ (L ⧸ (lieAnnihilator ℝ L ν).toSubmodule)] :
    Even (finrank ℝ (L ⧸ (lieAnnihilator ℝ L ν).toSubmodule)) :=
  ν.kksSymplecticForm.even_finrank

/-- The Kirillov form $`\nu([\xi, \eta])` restricted to a complement {lean}`𝔮` of the stabilizer
$`L_{\nu}`, as a linear symplectic form on {lean}`𝔮`: the transport of $`\omega_{\nu}` along the
identification $`L / L_{\nu} \simeq \mathfrak{q}`. -/
noncomputable def kirillovSymplecticForm {𝔮 : Submodule ℝ L}
    (h𝔮 : IsCompl (lieAnnihilator ℝ L ν).toSubmodule 𝔮) : SymplecticForm 𝔮 :=
  ν.kksSymplecticForm.transport (Submodule.quotientEquivOfIsCompl _ 𝔮 h𝔮)

@[simp]
theorem kirillovSymplecticForm_apply {𝔮 : Submodule ℝ L}
    (h𝔮 : IsCompl (lieAnnihilator ℝ L ν).toSubmodule 𝔮) (ξ η : 𝔮) :
    ν.kirillovSymplecticForm h𝔮 ξ η = ν ⁅(ξ : L), η⁆ := by
  simp [kirillovSymplecticForm]

/-! ### Naturality and products -/

section Map

variable {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] {ν} (ν' : Dual ℝ L') {f : L →ₗ⁅ℝ⁆ L'}
  (hf : Function.Surjective f) (hν : ν'.comp (f : L →ₗ[ℝ] L') = ν)

/-- *Naturality of the Kirillov–Kostant–Souriau symplectic form.* Along a surjective Lie algebra map
$`f : L \to L'` with $`\nu = \nu' \circ f`, the equivalence $`[\xi] \mapsto [f \xi]` of algebraic
tangent models is a symplectomorphism from $`\omega_{\nu}` to $`\omega_{\nu}'`. -/
theorem isSymplectomorphism_quotientLieAnnihilatorEquiv :
    SymplecticForm.IsSymplectomorphism ν.kksSymplecticForm ν'.kksSymplecticForm
      (quotientLieAnnihilatorEquiv ν' hf hν) :=
  SymplecticForm.isSymplectomorphism_iff.mpr (kksForm_quotientLieAnnihilatorEquiv ν' hf hν)

end Map

section Prod

variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
  (ν₁ : Dual ℝ L₁) (ν₂ : Dual ℝ L₂)

/-- *The Kirillov–Kostant–Souriau symplectic form of a product.* The equivalence
$`[(\xi_1, \xi_2)] \mapsto ([\xi_1], [\xi_2])` is a symplectomorphism from the KKS form of
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` on $`L_1 \times L_2` to the direct sum of
$`\omega_{\nu_1}` and $`\omega_{\nu_2}`. -/
theorem isSymplectomorphism_quotientLieAnnihilatorProdEquiv :
    SymplecticForm.IsSymplectomorphism (kksSymplecticForm (ν₁.coprod ν₂))
      (ν₁.kksSymplecticForm.prod ν₂.kksSymplecticForm) (ν₁.quotientLieAnnihilatorProdEquiv ν₂) :=
  SymplecticForm.isSymplectomorphism_iff.mpr fun x y ↦ (kksForm_coprod ν₁ ν₂ x y).symm

end Prod

end Module.Dual
