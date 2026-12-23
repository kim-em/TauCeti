/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Germ.InductiveLimit
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded.CauchyKernel
import TauCeti.Analysis.Analytic.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# The germ of the Cauchy kernel along a set

For a set $`K \subseteq \mathbb{C}` and a point $`w` outside $`K`, the Cauchy kernel
$`z \mapsto (w - z)^{-1}` is holomorphic near $`K`, so it has a germ
{forward_lean}`TauCeti.HolomorphicGermSpace.cauchyKernel K w` in the space $`A[K]` of holomorphic
germs along $`K`. On every open neighbourhood $`U` of $`K` whose closure misses $`w`, it is the germ
of the bounded Cauchy kernel {forward_lean}`TauCeti.BoundedHolomorphicFunctions.cauchyKernel U w`
({forward}`TauCeti.HolomorphicGermSpace.ofBounded_cauchyKernel`).

The value $`T((w - \cdot)^{-1})` of an analytic functional $`T` on these germs, as a function of
$`w`, is $`2\pi i` times the Fantappiè transform of $`T`; see
{module -checked}`TauCeti.Analysis.Hyperfunction.GermDuality`.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace

namespace TauCeti.HolomorphicGermSpace

open holomorphicGerms (ofFun)

variable {K : Set ℂ} {w : ℂ}

open scoped Classical in
/-- The germ along $`K \subseteq \mathbb{C}` of the *Cauchy kernel* $`z \mapsto (w - z)^{-1}`, for a
point {lean}`w` outside {lean}`K`. For $`w \in K` it is $`0` by convention. -/
def cauchyKernel (K : Set ℂ) (w : ℂ) : HolomorphicGermSpace K :=
  if hw : w ∈ K then 0 else
    equivHolomorphicGerms.symm (ofFun (fun z ↦ (w - z)⁻¹) (analyticOnNhd_sub_inv_iff.2 hw))

@[simp]
theorem toGerm_cauchyKernel (hw : w ∉ K) :
    toGerm (cauchyKernel K w) = ((fun z ↦ (w - z)⁻¹ : ℂ → ℂ) : Germ (𝓝ˢ K) ℂ) := by
  simp [cauchyKernel, hw]

theorem cauchyKernel_of_mem (hw : w ∈ K) : cauchyKernel K w = 0 := by
  simp [cauchyKernel, hw]

/-- The germ along {lean}`K` of the bounded Cauchy kernel on a neighbourhood {lean}`U` of {lean}`K`
is the germ of the Cauchy kernel. -/
@[simp]
theorem ofBounded_cauchyKernel {U : Opens ℂ} (h : K ⊆ U) (hw : w ∉ closure (U : Set ℂ)) :
    ofBounded h (BoundedHolomorphicFunctions.cauchyKernel U w) = cauchyKernel K w := by
  ext1
  rw [toGerm_ofBounded, toGerm_cauchyKernel fun hwK ↦ hw (subset_closure (h hwK)), Germ.coe_eq]
  exact eventuallyEq_of_mem (U.isOpen.mem_nhdsSet.2 h) fun z hz ↦
    BoundedHolomorphicFunctions.extend_cauchyKernel hw hz

end TauCeti.HolomorphicGermSpace
