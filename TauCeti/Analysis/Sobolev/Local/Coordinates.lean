/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Complex.OperatorNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates of local Sobolev maps

A map into a finite-dimensional real normed space is locally Sobolev of order $`k` if and
only if all its coordinates in a finite basis are (the local $`L^p` criterion
{name}`Module.Basis.memLpLoc_iff` lives in {module}`TauCeti.MeasureTheory.Function.MemLpLoc`). These
criteria allow scalar local estimates to be applied to vector-valued maps without choosing
compatible representatives of their iterated weak derivatives.

The criteria include the zero-dimensional codomain, order zero, and the exponent infinity. They also
show that testing one basis is equivalent to testing every basis. Conversely, real functions in a
local Sobolev class, one for each vector of a finite basis, are the coordinates of a single map in
that class ({forward}`Module.Basis.exists_memWkpLoc_repr_eq`).

For maps on $`\mathbb{C}`, a weak derivative $`D` is likewise tested through its two partial
derivatives $`z \mapsto D z 1` and $`z \mapsto D z I`:
{forward}`TauCeti.memWkpLoc_succ_iff_apply_one_apply_I` characterises $`W^{k+1,q}_{\mathrm{loc}}(U)`
by local $`L^q` membership and these two partial derivatives lying in $`W^{k,q}_{\mathrm{loc}}(U)`,
for an arbitrary codomain.

On an open set, the precise representative of a locally $`L^p` map is reconstructed from the
precise representatives of its coordinates wherever these are continuous
({forward}`Module.Basis.eqOn_preciseRepresentative_sum_repr`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (vector-valued Sobolev spaces).
-/

public noncomputable section

open TauCeti MeasureTheory

namespace Module.Basis

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ENNReal} {U : Set ℂ} {k : ℕ} {f : ℂ → F}

variable {ι : Type*} [Finite ι]

/-- Local Sobolev membership of every order can be tested in any finite basis.
Scalar coordinate witnesses may be chosen independently; finite sums reconstruct the map
in the same Sobolev class. -/
theorem memWkpLoc_iff (b : Module.Basis ι ℝ F) :
    MemWkpLoc p U k f ↔ ∀ i, MemWkpLoc p U k (fun z => b.repr (f z) i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemWkpLoc p U k (fun z => ∑ i, b.repr (f z) i • b i) := by
      apply MemWkpLoc.sum
      intro i _
      exact (h i).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
    simpa only [b.sum_repr] using hs

/-- Real functions $`v(i)` in {name}`TauCeti.MemWkpLoc` with $`p`, $`U` and $`k`, one for each
vector of a finite basis {lean}`b` of {lean}`F`, are the coordinates in {lean}`b` of a single
function $`\mathbb{C} \to F` in {name}`TauCeti.MemWkpLoc` with $`p`, $`U` and $`k`. -/
theorem exists_memWkpLoc_repr_eq (b : Module.Basis ι ℝ F) {v : ι → ℂ → ℝ}
    (hv : ∀ i, MemWkpLoc p U k (v i)) :
    ∃ V : ℂ → F, MemWkpLoc p U k V ∧ ∀ i, (fun z => b.repr (V z) i) = v i := by
  have := Fintype.ofFinite ι
  have hrepr : ∀ i, (fun z => b.repr (b.equivFun.symm fun j => v j z) i) = v i := fun i =>
    funext fun z => by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
  exact ⟨_, b.memWkpLoc_iff.2 fun i => (hrepr i).symm ▸ hv i, hrepr⟩

end Module.Basis

namespace Module.Basis

open TopologicalSpace TauCeti.MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
  {p : ENNReal} {Ω : Opens ℂ} {f : ℂ → F}

/-- On an open set {lean}`Ω`, the precise representative of a locally $`L^p` map, $`1 \le p`, whose
coordinates in a finite basis {lean}`b` have precise representatives continuous on {lean}`Ω`, is the
combination of those precise representatives with the vectors of {lean}`b`. -/
theorem eqOn_preciseRepresentative_sum_repr (b : Module.Basis ι ℝ F) (hp : 1 ≤ p)
    (hf : MemLpLoc p Ω f)
    (hc : ∀ i, ContinuousOn (preciseRepresentative volume fun z => b.repr (f z) i) Ω) :
    Set.EqOn (preciseRepresentative volume f)
      (fun z => ∑ i, preciseRepresentative volume (fun w => b.repr (f w) i) z • b i) Ω := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (hf.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed) ?_
    (continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const)
  have hcoord : ∀ i, (fun z => b.repr (f z) i) =ᵐ[volume.restrict Ω]
      preciseRepresentative volume fun z => b.repr (f z) i := fun i =>
    (b.memLpLoc_iff.1 hf i).ae_eq_preciseRepresentative hp
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  conv_lhs => rw [← b.sum_repr (f z)]
  exact Finset.sum_congr rfl fun i _ => by rw [← hz i]

end Module.Basis

/-! ### Local Sobolev classes through the two partial derivatives -/

namespace TauCeti

open Complex TopologicalSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ENNReal} {U : Set ℂ} {k : ℕ}

/-- *Assembling a weak derivative from its partial derivatives.* A locally $`L^q` map with a weak
derivative {lean}`D` on the interior of {lean}`U` whose partial derivatives $`z \mapsto D z 1` and
$`z \mapsto D z I` lie in $`W^{k,q}_{\mathrm{loc}}(U)` lies in $`W^{k+1,q}_{\mathrm{loc}}(U)`. The
derivative {lean}`D` is rebuilt from its two partial derivatives with
{name}`ContinuousLinearMap.smulRightL`. -/
theorem MemLpLoc.memWkpLoc_succ_of_hasWeakFDerivOn {ξ : ℂ → V} {D : ℂ → ℂ →L[ℝ] V}
    (hξ : MemLpLoc q U ξ) (hD : HasWeakFDerivOn volume (Opens.interior U) ξ D)
    (h1 : MemWkpLoc q U k fun z => D z 1) (hI : MemWkpLoc q U k fun z => D z I) :
    MemWkpLoc q U (k + 1) ξ := by
  have := hD.completeSpace
  refine memWkpLoc_succ_iff.2 ⟨hξ, D, hD, ?_⟩
  rw [ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM D]
  exact (h1.clm_comp _).add (hI.clm_comp _)

/-- *Local Sobolev classes through partial derivatives.* A map lies in
$`W^{k+1,q}_{\mathrm{loc}}(U)` exactly when it is locally $`L^q` on {lean}`U` and has a weak
derivative on the interior of {lean}`U` whose partial derivatives $`z \mapsto D z 1` and
$`z \mapsto D z I` lie in $`W^{k,q}_{\mathrm{loc}}(U)`. -/
theorem memWkpLoc_succ_iff_apply_one_apply_I {ξ : ℂ → V} :
    MemWkpLoc q U (k + 1) ξ ↔ MemLpLoc q U ξ ∧ ∃ D : ℂ → ℂ →L[ℝ] V,
      HasWeakFDerivOn volume (Opens.interior U) ξ D ∧
        (MemWkpLoc q U k fun z => D z 1) ∧ MemWkpLoc q U k fun z => D z I := by
  refine ⟨fun h => ?_, fun ⟨hξ, D, hD, h1, hI⟩ =>
    hξ.memWkpLoc_succ_of_hasWeakFDerivOn hD h1 hI⟩
  obtain ⟨hξ, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 h
  have := hD.completeSpace
  exact ⟨hξ, D, hD, hDk.clm_comp (ContinuousLinearMap.apply ℝ V 1),
    hDk.clm_comp (ContinuousLinearMap.apply ℝ V I)⟩

end TauCeti
