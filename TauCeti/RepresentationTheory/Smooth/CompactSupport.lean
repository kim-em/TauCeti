/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import Mathlib.Data.Set.Pointwise.Support
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.Group.CompactOpens
import TauCeti.Topology.Algebra.Group.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# The translation representation on locally constant functions with compact support

Let a topological group $`G` act on a topological space $`X`, by homeomorphisms. Then $`G` acts on
the $`R`-module $`C_c^{\infty}(X, M)` of locally constant functions with compact support
({name}`LocallyConstant.compactlySupported`) by translation, $`(g \cdot f)(x) = f(g^{-1} \cdot x)`:
this is the restriction of the translation representation {name}`TauCeti.locallyConstantRep` on all
locally constant functions to the stable submodule $`C_c^{\infty}(X, M)`. When the action on $`X` is
jointly continuous this representation is smooth: for a test function $`f`, uniform local constancy
over the compact support of $`f` gives a neighbourhood $`U` of $`1` with $`f(g \cdot y) = f(y)` and
$`f(g^{-1} \cdot y) = f(y)` for every $`g \in U` and every $`y` in the support, and then $`U` fixes
$`f`.

For $`X = G` acting on itself on the right, this gives the right regular representation
$`(g \cdot f)(x) = f(x g)` on $`C_c^{\infty}(G, M)`, which commutes with left translation.

## Main definitions

* {forward}`TauCeti.compactlySupportedRep` applied to $`R`, $`G`, $`X`, $`M`: the translation
  representation of $`G` on $`C_c^{\infty}(X, M)`.
* {forward}`TauCeti.compactlySupportedRightRep` applied to $`R`, $`G`, $`M`: the right regular
  representation of $`G` on $`C_c^{\infty}(G, M)`.

## Main results

* {forward}`TauCeti.compactlySupportedRep_apply_coe`: $`(g \cdot f)(x) = f(g^{-1} \cdot x)`.
* {forward}`TauCeti.isSmooth_compactlySupportedRep`: for a continuous action, the translation
  representation is smooth.
* {forward}`TauCeti.support_compactlySupportedRep_apply`: translation by $`g` moves the support by
  $`g`.
* {forward}`TauCeti.compactlySupportedRep_apply_compactOpenIndicator`: translating the indicator
  $`1_K \cdot m` by $`g` gives $`1_{gK} \cdot m`.
* {forward}`TauCeti.compactlySupportedRep_conjAct`: on a group, conjugation of test functions is
  left translation after right translation.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
-/

public section

noncomputable section

open Function Pointwise

namespace TauCeti

variable (R G X M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- *The translation representation* of {lean}`G` on $`C_c^{\infty}(X, M)`:
$`(g \cdot f)(x) = f(g^{-1} \cdot x)`, the restriction of {name}`TauCeti.locallyConstantRep` to the
compactly supported functions. -/
def compactlySupportedRep : Representation R G (LocallyConstant.compactlySupported R X M) :=
  (locallyConstantRep R G X M).subrepresentation _ fun g f hf ↦ by
    rw [Submodule.mem_comap, LocallyConstant.mem_compactlySupported, coe_locallyConstantRep]
    exact (LocallyConstant.mem_compactlySupported.1 hf).comp_homeomorph _

variable {R G X M}

@[simp]
theorem compactlySupportedRep_apply_coe (g : G) (f : LocallyConstant.compactlySupported R X M)
    (x : X) : (compactlySupportedRep R G X M g f : LocallyConstant X M) x = f.val (g⁻¹ • x) :=
  locallyConstantRep_apply g f.val x

/-- Translation by {lean}`g` sends the value at {lean}`x` to the value at $`g \cdot x`. -/
theorem compactlySupportedRep_apply_smul (g : G) (f : LocallyConstant.compactlySupported R X M)
    (x : X) : (compactlySupportedRep R G X M g f : LocallyConstant X M) (g • x) = f.val x := by
  simp

/-- *Translation by {lean}`g` moves the support by {lean}`g`.* -/
theorem support_compactlySupportedRep_apply (g : G)
    (f : LocallyConstant.compactlySupported R X M) :
    support (compactlySupportedRep R G X M g f : LocallyConstant X M) = g • support f.val := by
  rw [show ⇑(compactlySupportedRep R G X M g f : LocallyConstant X M) = fun x ↦ f.val (g⁻¹ • x)
    from funext (compactlySupportedRep_apply_coe g f)]
  exact support_comp_inv_smul g f.val

/-- Translating the indicator $`1_K \cdot m` of a compact open set by {lean}`g` gives the indicator
$`1_{gK} \cdot m` of its translate. -/
@[simp]
theorem compactlySupportedRep_apply_compactOpenIndicator [T2Space X] (g : G)
    (K : TopologicalSpace.CompactOpens X) (m : M) :
    compactlySupportedRep R G X M g ⟨LocallyConstant.compactOpenIndicator K m,
        LocallyConstant.compactOpenIndicator_mem_compactlySupported K m⟩ =
      ⟨LocallyConstant.compactOpenIndicator (g • K) m,
        LocallyConstant.compactOpenIndicator_mem_compactlySupported _ m⟩ := by
  classical
  ext x
  by_cases hx : g⁻¹ • x ∈ K
  · rw [compactlySupportedRep_apply_coe, LocallyConstant.compactOpenIndicator_of_mem hx,
      LocallyConstant.compactOpenIndicator_of_mem
        (TopologicalSpace.CompactOpens.mem_smul_iff_inv_smul_mem.2 hx)]
  · rw [compactlySupportedRep_apply_coe, LocallyConstant.compactOpenIndicator_of_notMem hx,
      LocallyConstant.compactOpenIndicator_of_notMem
        (mt TopologicalSpace.CompactOpens.mem_smul_iff_inv_smul_mem.1 hx)]

/-- An element acting trivially on {lean}`X` acts trivially on $`C_c^{\infty}(X, M)`. -/
theorem compactlySupportedRep_apply_eq_one {g : G} (hg : ∀ x : X, g • x = x) :
    compactlySupportedRep R G X M g = 1 := by
  have hg' (x : X) : g⁻¹ • x = x := by
    rw [inv_smul_eq_iff, hg]
  exact LinearMap.ext fun f ↦ Subtype.ext <| LocallyConstant.ext fun x ↦ by simp [hg']

/-- For a continuous action of a topological group, every test function is fixed by a
neighbourhood of $`1`: *the translation representation is smooth*. -/
instance isSmooth_compactlySupportedRep [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] : (compactlySupportedRep R G X M).IsSmooth where
  isOpen_stabilizer f := Subgroup.isOpen_of_mem_nhds _ <|
    -- A test function is invariant under translation by every `g` near `1`, uniformly.
    (eventually_forall_apply_act_eq_of_hasCompactSupport f.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 f.property) (act := fun x g ↦ g • x)
      (continuous_snd.smul continuous_fst) (one_smul G) fun _ _ ↦ inv_smul_smul _ _).mono
      fun g hg ↦ Representation.mem_stabilizer.2 <| Subtype.ext <| LocallyConstant.ext fun x ↦ by
        simpa using (hg (g⁻¹ • x)).symm

section RightRegular

variable (R G M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The *right regular representation* of {lean}`G` on $`C_c^{\infty}(G, M)`, by right translation:
$`(g \cdot f)(x) = f(x g)` ({forward}`TauCeti.compactlySupportedRightRep_apply_coe`). It is the
translation representation of the opposite group $`G^{mop}` acting on {lean}`G` on the right,
composed with $`g \mapsto op g^{-1}`. -/
def compactlySupportedRightRep : Representation R G (LocallyConstant.compactlySupported R G M) :=
  (compactlySupportedRep R Gᵐᵒᵖ G M).comp (MulEquiv.inv' G).toMonoidHom

variable {R G M}

@[simp]
theorem compactlySupportedRightRep_apply_coe (g : G) (f : LocallyConstant.compactlySupported R G M)
    (x : G) : (compactlySupportedRightRep R G M g f : LocallyConstant G M) x = f.val (x * g) := by
  simp [compactlySupportedRightRep]

/-- Right translation commutes with left translation. -/
theorem compactlySupportedRightRep_compactlySupportedRep (g h : G)
    (f : LocallyConstant.compactlySupported R G M) :
    compactlySupportedRightRep R G M g (compactlySupportedRep R G G M h f) =
      compactlySupportedRep R G G M h (compactlySupportedRightRep R G M g f) :=
  Subtype.ext <| LocallyConstant.ext fun x ↦ by simp [mul_assoc]

/-- Conjugation of a test function on a group, $`f \mapsto f(g^{-1} \cdot g)`, is left translation
by {lean}`g` after right translation by {lean}`g`. -/
theorem compactlySupportedRep_conjAct (g : G) (f : LocallyConstant.compactlySupported R G M) :
    compactlySupportedRep R (ConjAct G) G M (ConjAct.toConjAct g) f =
      compactlySupportedRep R G G M g (compactlySupportedRightRep R G M g f) :=
  Subtype.ext <| LocallyConstant.ext fun x ↦ by simp [ConjAct.smul_def, mul_assoc]

/-- The right regular representation is smooth. -/
instance isSmooth_compactlySupportedRightRep [IsTopologicalGroup G] :
    (compactlySupportedRightRep R G M).IsSmooth :=
  Representation.IsSmooth.comp (ρ := compactlySupportedRep R Gᵐᵒᵖ G M)
    (MulOpposite.continuous_op.comp continuous_inv)

end RightRegular

end TauCeti
