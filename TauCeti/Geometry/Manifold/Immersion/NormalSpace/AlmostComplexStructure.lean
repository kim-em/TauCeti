/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Symplectic.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost-complex obstructions for real-codimension-one immersions

For any $`C^n` ($`n \ne 0`) real immersion $`f : H \to M` of real codimension one
($`\operatorname{finrank}_{\mathbb{R}}(EH) + 1 = \operatorname{finrank}_{\mathbb{R}}(EM)`),
real-dimension parity obstructs almost complex and compatible complex structures on both the tangent
image and the normal fibres:

* {forward}`Manifold.IsImmersion.not_forall_almostComplexStructure_mem_tangentRange`: no pointwise
  almost complex structure $`J_x` on {name}`TangentSpace` of $`J` at $`f(x)` preserves
  {name}`Manifold.IsImmersion.tangentRange` of $`hf` at $`x` (with $`hn`), since $`J_x` forces both
  the ambient tangent space and any $`J_x`-invariant subspace to have even real dimension.
* {forward}`Manifold.IsImmersion.isEmpty_almostComplexStructure_normalSpace`: each normal fibre
  {name}`Manifold.IsImmersion.NormalSpace` of $`hf` at $`x` (with $`hn`) has real dimension $`1` and
  therefore admits no almost complex structure.
* {forward}`Manifold.IsImmersion.not_exists_module_complex_isScalarTower_normalSpace`: consequently,
  no normal fibre {name}`Manifold.IsImmersion.NormalSpace` of $`hf` at $`x` (with $`hn`) admits a
  $`\mathbb{C}`-module structure compatible with its $`\mathbb{R}`-module structure.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.1.
* Dusa McDuff and Dietmar Salamon, _J-holomorphic Curves and Symplectic Topology_, AMS, 2012,
  Section 2.1.
-/

public noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace Manifold.IsImmersion

variable {EH EM HH HM H M : Type*}
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HH] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EH HH} {J : ModelWithCorners ℝ EM HM}
  [TopologicalSpace H] [ChartedSpace HH H] [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ∞ω} {f : H → M} (hf : IsImmersion I J n f) (hn : n ≠ 0)
  (hcodim : Module.finrank ℝ EH + 1 = Module.finrank ℝ EM) (x : H)

include hcodim

/-- *A real-codimension-one immersion never has {lean}`J`-invariant tangent spaces.* For any $`C^n`
($`n \ne 0`) real immersion $`f : H \to M` of real codimension one
({lean}`Module.finrank ℝ EH + 1 = Module.finrank ℝ EM`) and any almost complex structure {lean}`Jx`
on the ambient tangent space {lean}`TangentSpace J (f x)`, the tangent image
{lean}`hf.tangentRange x hn` is not preserved by {lean}`Jx`. -/
theorem not_forall_almostComplexStructure_mem_tangentRange
    (Jx : AlmostComplexStructure (TangentSpace J (f x))) :
    ¬ ∀ v ∈ hf.tangentRange x hn, Jx v ∈ hf.tangentRange x hn := by
  intro hinv
  have hEH : Even (Module.finrank ℝ EH) := by
    rw [← finrank_tangentSpace (I := I) (x := x),
      ← LinearMap.finrank_range_of_inj (hf.mfderiv_injective hn x)]
    exact Jx.even_finrank_of_forall_mem hinv
  have hEM : Even (Module.finrank ℝ EM) := by
    rw [← finrank_tangentSpace (I := J) (x := f x)]; exact Jx.even_finrank_real
  obtain ⟨a, ha⟩ := hEH; obtain ⟨b, hb⟩ := hEM; omega

/-- *The normal space of a real-codimension-one immersion admits no almost complex structure.* For
any $`C^n` ($`n \ne 0`) real immersion $`f : H \to M` of real codimension one
({lean}`Module.finrank ℝ EH + 1 = Module.finrank ℝ EM`), each normal fibre
{lean}`hf.NormalSpace x hn` is one-dimensional over $`\mathbb{R}` and therefore carries no almost
complex structure. -/
theorem isEmpty_almostComplexStructure_normalSpace :
    IsEmpty (AlmostComplexStructure (hf.NormalSpace x hn)) :=
  AlmostComplexStructure.isEmpty_of_odd_finrank
    (hf.finrank_normalSpace_eq_one hn hcodim x ▸ odd_one)

/-- *The normal space of a real-codimension-one immersion admits no compatible $`\mathbb{C}`-module
structure.* In particular, the quotient normal fibres of a real-smooth hypersurface cannot be given
any complex vector-space structure compatible with their real scalar multiplication. -/
theorem not_exists_module_complex_isScalarTower_normalSpace :
    ¬ ∃ m : Module ℂ (hf.NormalSpace x hn),
      @IsScalarTower ℝ ℂ (hf.NormalSpace x hn) _ m.toSMul _ := by
  rintro ⟨m, hst⟩
  let _ : Module ℂ (hf.NormalSpace x hn) := m
  have _ : IsScalarTower ℝ ℂ (hf.NormalSpace x hn) := hst
  exact (hf.isEmpty_almostComplexStructure_normalSpace hn hcodim x).false
    (AlmostComplexStructure.ofComplexModule (hf.NormalSpace x hn))

end Manifold.IsImmersion
