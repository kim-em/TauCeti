/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Transitive
public import TauCeti.Dynamics.TopologicalMixing
public import TauCeti.Topology.Instances.AddCircle.Flow
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Metrizable.Urysohn

set_option doc.verso true

/-!
# Checks: topologically transitive flows

* The translation flow on {name}`AddCircle` $`p` is topologically transitive for every $`p`; for
  $`p \ne 0` this is the circle, and the flow is the flow on a periodic orbit of period $`|p|`. For
  the unit-speed flow on {name}`UnitAddCircle` the time-$`1` map is the identity, which is not
  transitive: transitivity of the flow does not pass to its time-$`t` maps.
* The translation flow $`x \mapsto x + t` on {name}`EReal`, a compact metrizable space without
  isolated points, is topologically transitive, since the orbit of $`0` is the dense set of reals.
  No forward orbit is dense, as the forward orbit of $`x` lies in $`[x, \top]`. So a transitive flow
  on a compact metric space without isolated points need not have a dense forward orbit; it has a
  dense orbit ({name}`Flow.isTopologicallyTransitive_iff_exists_dense_orbit`).
-/

public section

open Set Filter Topology

namespace TauCeti.Examples.FlowTransitive

/-! ## Translation flows on the circle -/

/-- *Check.* The translation flow on {lean}`AddCircle p` is topologically transitive, for every
{lean}`p`: every orbit is the whole space. For $`p \ne 0` this is the flow on a periodic orbit of
period $`|p|`, and for $`p = 0` it is the translation flow on $`\mathbb{R}`. -/
theorem isTopologicallyTransitive_translationFlow (p : ℝ) :
    (AddCircle.translationFlow p).IsTopologicallyTransitive := by
  refine Flow.isTopologicallyTransitive_of_dense_orbit (x := 0) ?_
  convert dense_univ
  refine eq_univ_of_forall fun y ↦ ?_
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    exact (Flow.mem_orbit_iff _).2 ⟨z, by simp⟩

/-- *Check.* The time-$`1` map of the unit-speed flow on the circle is the identity, and its
iterates are not topologically transitive: the time-$`t` map of a transitive flow need not be
transitive. -/
theorem not_isTopologicallyTransitive_translationFlow_one :
    AddCircle.translationFlow (1 : ℝ) 1 = id ∧
      ¬ MulAction.IsTopologicallyTransitive
        (IterateMulAct (AddCircle.translationFlow (1 : ℝ) 1)) UnitAddCircle :=
  have hid : AddCircle.translationFlow (1 : ℝ) 1 = id :=
    (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)
  ⟨hid, hid ▸ TauCeti.not_isTopologicallyTransitive_id⟩

/-! ### The translation flow on {name}`EReal` -/

/-- The translation flow $`x \mapsto x + t` of $`\mathbb{R}` on the extended reals, fixing
{lean}`(⊥ : EReal)` and {lean}`(⊤ : EReal)`. -/
noncomputable def erealTranslationFlow : Flow ℝ EReal where
  toFun t x := x + t
  cont' := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have h : ContinuousAt (fun q : EReal × EReal ↦ q.1 + q.2) (p.2, (p.1 : EReal)) :=
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have hg : Continuous fun q : ℝ × EReal ↦ (q.2, (q.1 : EReal)) :=
      continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst)
    exact ContinuousAt.comp (f := fun q : ℝ × EReal ↦ (q.2, (q.1 : EReal))) h hg.continuousAt
  map_add' t s x := by
    simp only [EReal.coe_add]
    rw [add_comm (t : EReal), add_assoc]
  map_zero' x := by simp

@[simp]
theorem erealTranslationFlow_apply (t : ℝ) (x : EReal) : erealTranslationFlow t x = x + t :=
  (rfl)

/-- *Check.* The translation flow on {name}`EReal` is topologically transitive: the orbit of $`0` is
the dense set of reals. -/
theorem isTopologicallyTransitive_erealTranslationFlow :
    erealTranslationFlow.IsTopologicallyTransitive := by
  refine Flow.isTopologicallyTransitive_of_dense_orbit (x := 0) ?_
  have hd : Dense (range ((↑) : ℝ → EReal)) :=
    EReal.denseRange_ratCast.mono (range_comp_subset_range _ _)
  convert hd using 1
  ext y
  simp [Flow.orbit_eq_range]

/-- The forward orbit of {lean}`x` under the translation flow on {name}`EReal` lies in $`[x, \top]`.
-/
theorem forwardOrbit_erealTranslationFlow_subset (x : EReal) :
    erealTranslationFlow.forwardOrbit x ⊆ Ici x := by
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact le_add_of_nonneg_right (EReal.coe_nonneg.2 ht)

/-- *Check.* No forward orbit of the translation flow on {name}`EReal` is dense, although
{name}`EReal` is a compact metrizable space without isolated points and the flow is topologically
transitive. -/
theorem not_dense_forwardOrbit_erealTranslationFlow (x : EReal) :
    ¬ Dense (erealTranslationFlow.forwardOrbit x) := by
  intro h
  have hx : Ici x = univ :=
    (h.mono (forwardOrbit_erealTranslationFlow_subset x)).closure_eq.symm.trans
      isClosed_Ici.closure_eq |>.symm
  obtain rfl : x = ⊥ := le_bot_iff.1 (hx ▸ mem_univ ⊥ : ⊥ ∈ Ici x)
  have hsub : erealTranslationFlow.forwardOrbit ⊥ ⊆ {⊥} := by
    rintro _ ⟨⟨t, -⟩, rfl⟩
    exact EReal.bot_add (t : EReal)
  have := (h.mono hsub).closure_eq
  rw [closure_singleton] at this
  exact bot_ne_top ((this ▸ mem_univ ⊤ : ⊤ ∈ ({⊥} : Set EReal))).symm

example : CompactSpace EReal := inferInstance

example : TopologicalSpace.MetrizableSpace EReal := inferInstance

example (x : EReal) : (𝓝[≠] x).NeBot := inferInstance

end TauCeti.Examples.FlowTransitive
