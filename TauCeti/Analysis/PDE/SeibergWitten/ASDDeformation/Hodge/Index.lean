/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the abelian deformation operator

Let $`M` be a closed oriented Riemannian four-manifold, modelled on $`\mathbb{R}^n`. The abelian
deformation operator $`T(a) = (-2 d^* a, (da)^+)` of the Seiberg–Witten equations
({name}`TauCeti.SeibergWitten.abelianDeformationOperator`) and Taubes's normalized form
$`\delta_0(a) = (-d^* a, \sqrt{2} (da)^+)` ({name}`TauCeti.SeibergWitten.asdDeformationOperator`)
map smooth one-forms to pairs of a smooth function and a smooth self-dual two-form. This file
computes the dimensions of their kernels and cokernels on smooth forms, and hence their indices, in
terms of the Betti numbers $`b_0 = \dim H^0(M)`, $`b_1 = \dim H^1(M)` of de Rham cohomology and
$`b_2^+`, the dimension of the space of harmonic self-dual two-forms:

* the kernel of $`\delta_0` is the space of harmonic one-forms
  ({forward}`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`), of dimension
  $`b_1` by the Hodge theorem ({forward}`TauCeti.SeibergWitten.finrank_ker_asdDeformationOperator`);
* the cokernel of $`\delta_0` is isomorphic to the complement $`\ker \delta_0^*` of its range, the
  harmonic functions and the harmonic self-dual two-forms
  ({name}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`), so it has
  dimension $`b_0 + b_2^+`
  ({forward}`TauCeti.SeibergWitten.finrank_quotient_range_asdDeformationOperator`);
* the index of $`\delta_0` is therefore $`b_1 - b_0 - b_2^+`
  ({forward}`TauCeti.SeibergWitten.index_asdDeformationOperator`).

Since $`T = R \circ \delta_0` for the invertible rescaling
$`R (g, \eta) = (2 g, (\sqrt{2} / 2) \eta)` of the target
({name}`TauCeti.SeibergWitten.deformationTargetRescale_comp_asdDeformationOperator`), the same holds
for $`T` ({forward}`TauCeti.SeibergWitten.finrank_ker_abelianDeformationOperator`,
{forward}`TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationOperator`,
{forward}`TauCeti.SeibergWitten.index_abelianDeformationOperator`). On a connected manifold
$`b_0 = 1`, the cokernel of $`T` has dimension $`1 + b_2^+` and its index is $`b_1 - 1 - b_2^+`
({forward}`TauCeti.SeibergWitten.index_abelianDeformationOperator_of_connectedSpace`), the index
that enters the expected dimension of the Seiberg–Witten moduli space and the sign of charge
conjugation.

Every operator $`L : \Omega^1 \to \Omega^0 \times \Omega^+` has the same index read on smooth
sections of the bundles $`\Lambda^1(T)\cdot M` and $`\Lambda^0(T)\cdot M \oplus \Lambda^+`
({name}`TauCeti.SeibergWitten.index_deformationOperatorSection`), so $`\delta_0` on sections, whose
index is that of every operator of the homotopy to Taubes's complex-linear operator, has index
$`b_1 - b_0 - b_2^+` ({forward}`TauCeti.SeibergWitten.index_asdDeformationSection`).

## Main results

* {forward}`TauCeti.SeibergWitten.finrank_ker_asdDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.finrank_quotient_range_asdDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.index_asdDeformationOperator`: $`\dim \ker \delta_0 = b_1`,
  $`\dim \operatorname{coker} \delta_0 = b_0 + b_2^+` and
  $`\operatorname{ind}(\delta_0) = b_1 - b_0 - b_2^+`.
* {forward}`TauCeti.SeibergWitten.finrank_ker_abelianDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.index_abelianDeformationOperator`: the same for $`T`.
* {forward}`TauCeti.SeibergWitten.index_abelianDeformationOperator_of_connectedSpace`:
  $`\operatorname{ind}(T) = b_1 - 1 - b_2^+` on a connected manifold.
* {forward}`TauCeti.SeibergWitten.index_asdDeformationSection`: the index of $`\delta_0` on
  sections.

## References

* E. Witten, _Monopoles and four-manifolds_, Math. Res. Lett. 1 (1994), 769–796, §2: the index
  $`b_1 - 1 - b_2^+` of the abelian deformation operator.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press
  (1990), §4.2.1: the cohomology of the abelian deformation complex is $`H^1 \oplus H^0 \oplus H^+`.
-/

public section

noncomputable section

open Bundle LinearMap Module
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

/-! ### The index on a closed four-manifold -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

/-- *The kernel of $`\delta_0` is the space of harmonic one-forms.* On a closed oriented Riemannian
four-manifold, $`\delta_0 = (-d^*, \sqrt{2} d^+)` vanishes exactly on the closed and coclosed
one-forms. -/
theorem ker_asdDeformationOperator_eq_harmonicForms :
    ker (asdDeformationOperator o) = harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl) := by
  ext a
  rw [ker_asdDeformationOperator, Submodule.mem_inf, mem_ker, mem_ker,
    mem_harmonicForms_add_one_iff o (k := 0) (l := 3) rfl a]

/-- *The kernel of $`\delta_0` has dimension $`b_1`.* On a closed oriented Riemannian four-manifold,
the kernel of $`\delta_0 = (-d^*, \sqrt{2} d^+)` on smooth one-forms has the dimension of the first
de Rham cohomology. -/
theorem finrank_ker_asdDeformationOperator :
    finrank ℝ (ker (asdDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [ker_asdDeformationOperator_eq_harmonicForms]
  exact (harmonicFormsEquivDeRhamCohomology o _).finrank_eq

/-- *The cokernel of $`\delta_0` has dimension $`b_0 + b_2^+`.* On a closed oriented Riemannian
four-manifold, the cokernel of $`\delta_0 = (-d^*, \sqrt{2} d^+)` on smooth forms has the dimension
of the zeroth de Rham cohomology plus that of the space of harmonic self-dual two-forms. -/
theorem finrank_quotient_range_asdDeformationOperator :
    finrank ℝ ((SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ⧸
        range (asdDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  -- The cokernel is the complement of the range, the harmonic functions and self-dual forms.
  rw [(Submodule.quotientEquivOfIsCompl _ _
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o)).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (harmonicFormsEquivDeRhamCohomology o _).finrank_eq]

/-- *The index of $`\delta_0` is $`b_1 - b_0 - b_2^+`.* On a closed oriented Riemannian
four-manifold, the index $`\dim \ker - \dim \operatorname{coker}` of
$`\delta_0 = (-d^*, \sqrt{2} d^+)` on smooth forms is the first Betti number minus the zeroth Betti
number minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_asdDeformationOperator :
    (asdDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [index_eq_finrank_sub, finrank_ker_asdDeformationOperator,
    finrank_quotient_range_asdDeformationOperator]
  push_cast
  ring

/-- *The kernel of $`T` has dimension $`b_1`.* On a closed oriented Riemannian four-manifold, the
kernel of the abelian deformation operator $`T = (-2 d^*, d^+)` on smooth one-forms has the
dimension of the first de Rham cohomology. -/
theorem finrank_ker_abelianDeformationOperator :
    finrank ℝ (ker (abelianDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [ker_abelianDeformationOperator_eq_ker_asdDeformationOperator,
    finrank_ker_asdDeformationOperator]

/-- *The cokernel of $`T` has dimension $`b_0 + b_2^+`.* On a closed oriented Riemannian
four-manifold, the cokernel of the abelian deformation operator $`T = (-2 d^*, d^+)` on smooth forms
has the dimension of the zeroth de Rham cohomology plus that of the space of harmonic self-dual
two-forms. -/
theorem finrank_quotient_range_abelianDeformationOperator :
    finrank ℝ ((SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ⧸
        range (abelianDeformationOperator o)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  -- The rescaling of the target carries the range of `δ₀` onto the range of `T`.
  rw [range_abelianDeformationOperator_eq_map_range_asdDeformationOperator,
    ← (Submodule.Quotient.equiv _ _ (deformationTargetRescale o) rfl).finrank_eq,
    finrank_quotient_range_asdDeformationOperator]

/-- *The index of $`T` is $`b_1 - b_0 - b_2^+`.* On a closed oriented Riemannian four-manifold, the
index $`\dim \ker - \dim \operatorname{coker}` of the abelian deformation operator
$`T = (-2 d^*, d^+)` on smooth forms is that of $`\delta_0`. -/
theorem index_abelianDeformationOperator :
    (abelianDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [← deformationTargetRescale_comp_asdDeformationOperator, index_equiv_comp,
    index_asdDeformationOperator]

/-- *The index of $`T` on a connected manifold is $`b_1 - 1 - b_2^+`.* On a closed connected
oriented Riemannian four-manifold, the abelian deformation operator $`T = (-2 d^*, d^+)` has index
$`b_1 - 1 - b_2^+`, where $`b_2^+` is the dimension of the space of harmonic self-dual two-forms. -/
theorem index_abelianDeformationOperator_of_connectedSpace [ConnectedSpace M] :
    (abelianDeformationOperator o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) - 1 -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [index_abelianDeformationOperator, finrank_deRhamCohomology_zero, Nat.cast_one]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo in
/-- *The index of $`\delta_0` on sections is $`b_1 - b_0 - b_2^+`.* On a closed oriented Riemannian
four-manifold,
$`\delta_0 : \Gamma(\Lambda^1(T)\cdot M) \to \Gamma(\Lambda^0(T)\cdot M \oplus \Lambda^+)` has index
$`b_1 - b_0 - b_2^+`. -/
theorem index_asdDeformationSection :
    (asdDeformationSection o).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have h : asdDeformationSection o = deformationOperatorSection o (asdDeformationOperator o) :=
    LinearMap.ext fun s ↦ by simp
  rw [h, index_deformationOperatorSection, index_asdDeformationOperator]

end TauCeti.SeibergWitten
