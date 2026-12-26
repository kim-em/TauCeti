/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.Monodromy.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basepoint change for the subgroup recovered by a cover

Let $`p : E \to X` be a covering map, let $`\gamma : \operatorname{Path}(x_0, x_1)`, and let $`e_0`
lie over $`x_0`. The lifted endpoint $`\operatorname{monodromy}([\gamma], e_0)`
({name}`IsCoveringMap.monodromy`) lies over $`x_1`, and the subgroup recovered from that pointed
lift is the transport of the subgroup recovered from $`e_0` along $`\gamma`:

```
  im (p_* : π₁(E, hp.monodromy ⟦γ⟧ e₀) → π₁(X, x₁))
    = γ_* (im (p_* : π₁(E, e₀) → π₁(X, x₀))).
```

Here $`p_*` denotes the induced map on fundamental groups and $`\gamma_*` denotes the
basepoint-change isomorphism induced by $`\gamma`; the displayed equality is an equality of
image subgroups.

The proof combines Mathlib's path-conjugation isomorphism for fundamental groups with its
path-lifting and monodromy API, packaged for recovered subgroups in
{module}`TauCeti.Topology.Homotopy.Monodromy.Basic`. The convention is the usual one from Hatcher,
_Algebraic Topology_, Section 1.3.

For a quotient covering map $`p : E \to X` by a group $`G`, Mathlib reads a loop class at $`x_0` as
an element of $`G^{mop}` through a lift $`e_0` of $`x_0`
({name}`IsQuotientCoveringMap.fundamentalGroupToMulOpposite`, and
{name}`IsQuotientCoveringMap.fundamentalGroupEquiv` for simply connected $`E`). Changing the
basepoint along $`\gamma` and the lift to $`\operatorname{monodromy}([\gamma], e_0)`
({name}`IsCoveringMap.monodromy`) does not change this element
({forward}`IsQuotientCoveringMap.fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath`, with
additive versions). When $`G` is commutative the lift does not matter, so this gives the basepoint
independence of the winding number of the circle and of the lattice of a torus.
-/

public section

namespace IsCoveringMap

open TauCeti

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {x₀ x₁ : X}

/-- *Monodromy after basepoint change.* Monodromy along the transport back along {lean}`γ` of a loop
class {lean}`g` at {lean}`x₁` is monodromy along {lean}`g`, conjugated by monodromy along {lean}`γ`:
lift {lean}`γ`, then go around {lean}`g`, then return along {lean}`γ`. -/
theorem monodromy_fundamentalGroupMulEquivOfPath_symm_apply
    (hp : IsCoveringMap p) (γ : Path x₀ x₁) (g : FundamentalGroup X x₁) (e₀ : p ⁻¹' {x₀}) :
    hp.monodromy ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g).toPath e₀ =
      (coveringFiberEquiv hp (.mk γ)).symm (hp.monodromy g.toPath (hp.monodromy (.mk γ) e₀)) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply, hp.monodromy_trans_apply,
    hp.monodromy_trans_apply, coveringFiberEquiv_symm_apply]

/-- The monodromy permutation of the transport back along {lean}`γ` of a loop class {lean}`g` is the
monodromy permutation of {lean}`g`, transported from the fibre over {lean}`x₁` to the fibre over
{lean}`x₀` by monodromy along {lean}`γ`. -/
theorem monodromyPerm_fundamentalGroupMulEquivOfPath_symm
    (hp : IsCoveringMap p) (γ : Path x₀ x₁) (g : FundamentalGroup X x₁) :
    hp.monodromyPerm x₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g) =
      (coveringFiberEquiv hp (.mk γ)).symm.permCongr (hp.monodromyPerm x₁ g) := by
  ext e₀
  rw [Equiv.permCongr_apply, Equiv.symm_symm, coveringFiberEquiv_apply,
    IsCoveringMap.coe_monodromyPerm, IsCoveringMap.coe_monodromyPerm,
    hp.monodromy_fundamentalGroupMulEquivOfPath_symm_apply]

/-- *Conjugation law for monodromy along a path.* A class {lean}`g` at {lean}`x₁` fixes the endpoint
{lean}`hp.monodromy ⟦γ⟧ e₀` of the lift of {lean}`γ` exactly when its transport back along {lean}`γ`
fixes the starting point {lean}`e₀`. This is the path-level statement behind
{forward}`IsCoveringMap.range_mapOfEq_monodromy_path`: transporting the recovered subgroup along
{lean}`γ` amounts to conjugating the classes that the monodromy action fixes. -/
theorem monodromy_eq_self_iff_fundamentalGroupMulEquivOfPath_symm_apply
    (hp : IsCoveringMap p) (γ : Path x₀ x₁) (e₀ : p ⁻¹' {x₀})
    (g : FundamentalGroup X x₁) :
    hp.monodromy g.toPath (hp.monodromy ⟦γ⟧ e₀) = hp.monodromy ⟦γ⟧ e₀ ↔
      hp.monodromy
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g).toPath e₀ = e₀ := by
  rw [hp.monodromy_fundamentalGroupMulEquivOfPath_symm_apply, Equiv.symm_apply_eq,
    coveringFiberEquiv_apply]
  -- `⟦γ⟧` and `.mk γ` are the same class of `γ`, written with two spellings of the quotient map.
  exact Iff.rfl

/-- The subgroup recovered at the endpoint of a lifted path is the basepoint transport of the
subgroup recovered at its starting point. -/
theorem range_mapOfEq_monodromy_path (hp : IsCoveringMap p) (γ : Path x₀ x₁)
    (e₀ : p ⁻¹' {x₀}) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩
      (hp.monodromy ⟦γ⟧ e₀).property).range =
      FundamentalGroup.basepointChangeSubgroup γ
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.property).range := by
  let γq : Path.Homotopic.Quotient x₀ x₁ := Path.Homotopic.Quotient.mk γ
  let e₁ : p ⁻¹' {x₁} := hp.monodromy γq e₀
  ext g
  -- The range criterion is stated with the subtype's endpoint proof, while `e₁` is the
  -- locally named monodromy endpoint; this change aligns those definitionally equal terms.
  change g ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₁.property).range ↔
    g ∈ FundamentalGroup.basepointChangeSubgroup γ
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.property).range
  rw [← IsCoveringMap.monodromy_eq_self_iff_mem_range hp e₁ g,
    FundamentalGroup.mem_basepointChangeSubgroup_iff,
    ← IsCoveringMap.monodromy_eq_self_iff_mem_range hp e₀]
  exact hp.monodromy_eq_self_iff_fundamentalGroupMulEquivOfPath_symm_apply γ e₀ g

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {x₀ x₁ : X} {G : Type*} [Group G] [MulAction G E]

/-- *Basepoint change for the deck-group reading of loops.* Reading a loop class {lean}`g` at
{lean}`x₀` through the lift {lean}`e₀`, or its basepoint change along {lean}`γ` through the
transported lift {lean}`hp.isCoveringMap.monodromy ⟦γ⟧ e₀`, gives the same group element. -/
theorem fundamentalGroupToMulOpposite_fundamentalGroupMulEquivOfPath
    (hp : IsQuotientCoveringMap p G) (γ : Path x₀ x₁) (e₀ : p ⁻¹' {x₀})
    (g : FundamentalGroup X x₀) :
    hp.fundamentalGroupToMulOpposite (hp.isCoveringMap.monodromy (.mk γ) e₀)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      hp.fundamentalGroupToMulOpposite e₀ g := by
  rw [fundamentalGroupToMulOpposite_apply_eq_iff]
  have h := hp.isCoveringMap.monodromy_fundamentalGroupMulEquivOfPath_symm_apply γ
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) e₀
  rw [MulEquiv.symm_apply_apply, Equiv.eq_symm_apply, TauCeti.coveringFiberEquiv_apply] at h
  -- The loop `g` moves `e₀` by the fibre action of its group element, which commutes with
  -- monodromy along `γ`.
  have he : hp.isCoveringMap.monodromy g.asHom e₀ =
      hp.toPermFiber x₀ (hp.fundamentalGroupToMulOpposite e₀ g).unop e₀ :=
    Subtype.ext (hp.unop_fundamentalGroupToMulOpposite_smul).symm
  rw [← h, he, hp.monodromy_toPermFiber, toPermFiber_apply_apply_coe]

/-- *Basepoint change for the fundamental group of the base.* For a simply connected cover, the
identification $`\pi_1(X, x) \simeq_{*} G^{mop}` through a lift is compatible with changing the
basepoint along a path {lean}`γ` and transporting the lift along {lean}`γ`. -/
theorem fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (γ : Path x₀ x₁) (e₀ : p ⁻¹' {x₀})
    (g : FundamentalGroup X x₀) :
    hp.fundamentalGroupEquiv (hp.isCoveringMap.monodromy (.mk γ) e₀)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      hp.fundamentalGroupEquiv e₀ g :=
  hp.fundamentalGroupToMulOpposite_fundamentalGroupMulEquivOfPath γ e₀ g

end IsQuotientCoveringMap

namespace IsAddQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {x₀ x₁ : X} {G : Type*} [AddGroup G] [AddAction G E]

/-- *Basepoint change for the deck-group reading of loops*, additive version of
{name}`IsQuotientCoveringMap.fundamentalGroupToMulOpposite_fundamentalGroupMulEquivOfPath`. -/
theorem fundamentalGroupToMulOpposite_fundamentalGroupMulEquivOfPath
    (hp : IsAddQuotientCoveringMap p G) (γ : Path x₀ x₁) (e₀ : p ⁻¹' {x₀})
    (g : FundamentalGroup X x₀) :
    hp.fundamentalGroupToMulOpposite (hp.isCoveringMap.monodromy (.mk γ) e₀)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      hp.fundamentalGroupToMulOpposite e₀ g :=
  hp.toMultiplicative.fundamentalGroupToMulOpposite_fundamentalGroupMulEquivOfPath γ e₀ g

/-- *Basepoint change for the fundamental group of the base*, additive version of
{name}`IsQuotientCoveringMap.fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath`. -/
theorem fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath [SimplyConnectedSpace E]
    (hp : IsAddQuotientCoveringMap p G) (γ : Path x₀ x₁) (e₀ : p ⁻¹' {x₀})
    (g : FundamentalGroup X x₀) :
    hp.fundamentalGroupEquiv (hp.isCoveringMap.monodromy (.mk γ) e₀)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      hp.fundamentalGroupEquiv e₀ g :=
  hp.toMultiplicative.fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath γ e₀ g

end IsAddQuotientCoveringMap
