/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.OneOne
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Topology.Algebra.Order.Archimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# The topology of $`\operatorname{Spin}(1, 1)`

The real Spin group $`\operatorname{Spin}(1, 1)` of signature $`(1, 1)` is algebraically
$`\mu_2(\mathbb{R}) \times \mathbb{R}`, its elements being
$`\zeta(\operatorname{cosh}(t) + \operatorname{sinh}(t, z))` with $`\zeta = \pm1`, $`t : \mathbb{R}`
and $`z = e_1 e_2` ({name}`CliffordAlgebra.realCliffordSpinOneOneEquiv`). This file shows that, for
the subspace topology from the Clifford algebra, this is an isomorphism of topological groups.
Consequently $`\operatorname{Spin}(1, 1)` has exactly two connected components: the identity
component is the group of hyperbolic rotations
$`\operatorname{cosh}(t) + \operatorname{sinh}(t, z)`, a copy of $`(\mathbb{R}, +)`, and the other
component is its negative. In particular $`\operatorname{Spin}(1, 1)` is not connected.

The inverse map is explicit. In the matrix model {name}`TauCeti.realCliffordOneOneEquivMatrix`, the
element $`\zeta(\operatorname{cosh}(t) + \operatorname{sinh}(t, z))` is
$`\begin{pmatrix} \zeta \operatorname{cosh}(t) & \zeta \operatorname{sinh}(t) \\ \zeta \operatorname{sinh}(t) & \zeta \operatorname{cosh}(t) \end{pmatrix}`,
so $`\zeta` is the sign of the top left entry and $`t` is the inverse hyperbolic sine of $`\zeta`
times the top right entry. Both entries are continuous, because every linear map out of the Clifford
algebra is continuous for its module topology ({name}`IsModuleTopology.continuous_of_linearMap`).

## Main definitions

* {forward}`CliffordAlgebra.realCliffordSpinOneOneContinuousMulEquiv`: the isomorphism of
  topological groups
  $`\mu_2(\mathbb{R}) \times \mathbb{R} \simeq_{\mathrm{t}*} \operatorname{Spin}(1, 1)`.

## Main results

* {forward}`CliffordAlgebra.isEmbedding_realCliffordSpinOneOneHyperbolicRotation`: the hyperbolic
  rotations embed $`(\mathbb{R}, +)` into $`\operatorname{Spin}(1, 1)`.
* {forward}`CliffordAlgebra.connectedComponent_one_realCliffordSpinGroup_one_one` and
  {forward}`CliffordAlgebra.connectedComponentOfOne_realCliffordSpinGroup_one_one`: the identity
  component of $`\operatorname{Spin}(1, 1)` is the group of hyperbolic rotations.
* {forward}`CliffordAlgebra.index_connectedComponentOfOne_realCliffordSpinGroup_one_one`: the
  identity component has index two, so $`\operatorname{Spin}(1, 1)` has two connected components.
* {forward}`CliffordAlgebra.realCliffordSpinOneOneEquiv_symm_snd_eq_one_of_isCompact`: the elements
  of a compact subgroup of $`\operatorname{Spin}(1, 1)` are $`\pm1`, with rapidity $`t = 0`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2.
-/

public section

open TauCeti Real

namespace CliffordAlgebra

/-- The forward map $`(\zeta, t) \mapsto \zeta(\operatorname{cosh}(t) + \operatorname{sinh}(t)\, z)`
is continuous. -/
private theorem continuous_realCliffordSpinOneOneEquiv :
    Continuous realCliffordSpinOneOneEquiv := by
  rw [continuous_induced_rng]
  have : ((↑) ∘ realCliffordSpinOneOneEquiv : _ → CliffordAlgebra (realCliffordForm 1 1)) =
      fun p ↦ algebraMap ℝ _ (((p.1 : ℝˣ) : ℝ) * cosh p.2.toAdd) +
        (((p.1 : ℝˣ) : ℝ) * sinh p.2.toAdd) • realCliffordOneOneVolume :=
    funext coe_realCliffordSpinOneOneEquiv_apply
  rw [this]
  have := continuous_algebraMap ℝ (CliffordAlgebra (realCliffordForm 1 1))
  fun_prop

/-- The top left entry of a Spin element in the matrix model: $`\zeta \operatorname{cosh}(t)`. -/
private noncomputable def coeffOne (x : realCliffordSpinGroup 1 1) : ℝ :=
  realCliffordOneOneEquivMatrix (x : CliffordAlgebra (realCliffordForm 1 1)) 0 0

/-- The top right entry of a Spin element in the matrix model: $`\zeta \operatorname{sinh}(t)`. -/
private noncomputable def coeffVol (x : realCliffordSpinGroup 1 1) : ℝ :=
  realCliffordOneOneEquivMatrix (x : CliffordAlgebra (realCliffordForm 1 1)) 0 1

private theorem coeffOne_realCliffordSpinOneOneEquiv (p : rootsOfUnity 2 ℝ × Multiplicative ℝ) :
    coeffOne (realCliffordSpinOneOneEquiv p) = ((p.1 : ℝˣ) : ℝ) * cosh p.2.toAdd := by
  rw [coeffOne, coe_realCliffordSpinOneOneEquiv_apply,
    realCliffordOneOneEquivMatrix_algebraMap_add_smul_realCliffordOneOneVolume]
  simp

private theorem coeffVol_realCliffordSpinOneOneEquiv (p : rootsOfUnity 2 ℝ × Multiplicative ℝ) :
    coeffVol (realCliffordSpinOneOneEquiv p) = ((p.1 : ℝˣ) : ℝ) * sinh p.2.toAdd := by
  rw [coeffVol, coe_realCliffordSpinOneOneEquiv_apply,
    realCliffordOneOneEquivMatrix_algebraMap_add_smul_realCliffordOneOneVolume]
  simp

private theorem continuous_coeffOne : Continuous coeffOne :=
  ((IsModuleTopology.continuous_of_linearMap realCliffordOneOneEquivMatrix.toLinearMap).comp
    continuous_subtypeVal).matrix_elem 0 0

private theorem continuous_coeffVol : Continuous coeffVol :=
  ((IsModuleTopology.continuous_of_linearMap realCliffordOneOneEquivMatrix.toLinearMap).comp
    continuous_subtypeVal).matrix_elem 0 1

/-- The sign $`\zeta`, read off from the sign of $`\zeta \operatorname{cosh}(t)`. -/
private noncomputable def spinSign (x : realCliffordSpinGroup 1 1) : rootsOfUnity 2 ℝ :=
  if 0 < coeffOne x then 1 else negOneRootsOfUnity

/-- The explicit inverse of {name}`realCliffordSpinOneOneEquiv`. -/
private noncomputable def spinInv (x : realCliffordSpinGroup 1 1) :
    rootsOfUnity 2 ℝ × Multiplicative ℝ :=
  (spinSign x, Multiplicative.ofAdd (arsinh (((spinSign x : ℝˣ) : ℝ) * coeffVol x)))

private theorem spinInv_realCliffordSpinOneOneEquiv (p : rootsOfUnity 2 ℝ × Multiplicative ℝ) :
    spinInv (realCliffordSpinOneOneEquiv p) = p := by
  obtain ⟨ζ, t⟩ := p
  have hsign : spinSign (realCliffordSpinOneOneEquiv (ζ, t)) = ζ := by
    rw [spinSign, coeffOne_realCliffordSpinOneOneEquiv]
    rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
    · simp [cosh_pos]
    · simp [coe_negOneRootsOfUnity, (cosh_pos _).le]
  have hζ : ((ζ : ℝˣ) : ℝ) * ((ζ : ℝˣ) : ℝ) = 1 := by
    rw [← sq]
    exact_mod_cast (mem_rootsOfUnity' 2 (ζ : ℝˣ)).mp ζ.property
  rw [spinInv, hsign, coeffVol_realCliffordSpinOneOneEquiv, ← mul_assoc, hζ, one_mul,
    arsinh_sinh, ofAdd_toAdd]

private theorem continuous_spinSign : Continuous spinSign := by
  have hneg : (negOneRootsOfUnity : rootsOfUnity 2 ℝ) ≠ 1 :=
    negOneRootsOfUnity_eq_one_iff.not.2 two_ne_zero
  -- `ζ cosh t` never vanishes, so both signs cut out open sets.
  have hne (x : realCliffordSpinGroup 1 1) : coeffOne x ≠ 0 := by
    obtain ⟨⟨ζ, t⟩, rfl⟩ := realCliffordSpinOneOneEquiv.surjective x
    rw [coeffOne_realCliffordSpinOneOneEquiv]
    exact mul_ne_zero (Units.ne_zero _) (cosh_pos _).ne'
  rw [continuous_discrete_rng]
  intro ζ
  rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_coeffOne using 1
    ext x
    by_cases hx : 0 < coeffOne x <;> simp [spinSign, hx, hneg]
  · convert isOpen_lt continuous_coeffOne (continuous_const (y := (0 : ℝ))) using 1
    ext x
    by_cases hx : 0 < coeffOne x
    · simp [spinSign, hx, hneg.symm, hx.le]
    · simp [spinSign, hx, lt_of_le_of_ne (not_lt.mp hx) (hne x)]

/-- *$`\operatorname{Spin}(1, 1) \cong \mu_2(\mathbb{R}) \times \mathbb{R}` as topological groups.*
The isomorphism $`(\zeta, t) \mapsto \zeta(\operatorname{cosh}(t) + \operatorname{sinh}(t)\, z)` of
{name}`CliffordAlgebra.realCliffordSpinOneOneEquiv` is a homeomorphism for the subspace topology of
$`\operatorname{Spin}(1, 1)` in $`\operatorname{Cliff}(1, 1)`. -/
noncomputable def realCliffordSpinOneOneContinuousMulEquiv :
    rootsOfUnity 2 ℝ × Multiplicative ℝ ≃ₜ* realCliffordSpinGroup 1 1 where
  toMulEquiv := realCliffordSpinOneOneEquiv
  continuous_toFun := continuous_realCliffordSpinOneOneEquiv
  continuous_invFun := by
    have h : (realCliffordSpinOneOneEquiv.symm : realCliffordSpinGroup 1 1 → _) = spinInv :=
      funext fun x ↦ by
        obtain ⟨p, rfl⟩ := realCliffordSpinOneOneEquiv.surjective x
        rw [MulEquiv.symm_apply_apply, spinInv_realCliffordSpinOneOneEquiv]
    -- The inverse field is the inverse of `realCliffordSpinOneOneEquiv`, which is `spinInv`.
    change Continuous realCliffordSpinOneOneEquiv.symm
    rw [h]
    have hσ : Continuous fun x ↦ ((spinSign x : ℝˣ) : ℝ) :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_spinSign)
    exact continuous_spinSign.prodMk
      (continuous_ofAdd.comp (continuous_arsinh.comp (hσ.mul continuous_coeffVol)))

@[simp]
theorem coe_realCliffordSpinOneOneContinuousMulEquiv :
    ⇑realCliffordSpinOneOneContinuousMulEquiv = realCliffordSpinOneOneEquiv :=
  (rfl)

@[simp]
theorem coe_realCliffordSpinOneOneContinuousMulEquiv_symm :
    ⇑realCliffordSpinOneOneContinuousMulEquiv.symm = realCliffordSpinOneOneEquiv.symm :=
  (rfl)

/-- The sign of a Spin element is locally constant. -/
theorem continuous_realCliffordSpinOneOneSign : Continuous realCliffordSpinOneOneSign := by
  rw [funext realCliffordSpinOneOneSign_apply, ← coe_realCliffordSpinOneOneContinuousMulEquiv_symm]
  exact continuous_fst.comp realCliffordSpinOneOneContinuousMulEquiv.symm.continuous

private theorem realCliffordSpinOneOneHyperbolicRotation_eq_comp :
    (realCliffordSpinOneOneHyperbolicRotation : Multiplicative ℝ → _) =
      realCliffordSpinOneOneContinuousMulEquiv ∘ Prod.mk 1 :=
  funext fun t ↦ (realCliffordSpinOneOneEquiv_one_mk t).symm

/-- The hyperbolic rotations embed $`(\mathbb{R}, +)` into $`\operatorname{Spin}(1, 1)` as
topological groups. -/
theorem isEmbedding_realCliffordSpinOneOneHyperbolicRotation :
    Topology.IsEmbedding realCliffordSpinOneOneHyperbolicRotation := by
  rw [realCliffordSpinOneOneHyperbolicRotation_eq_comp]
  exact realCliffordSpinOneOneContinuousMulEquiv.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight 1)

/-- *The identity component of $`\operatorname{Spin}(1, 1)`* is the group of hyperbolic rotations
$`\operatorname{cosh}(t) + \operatorname{sinh}(t, z)`. -/
theorem connectedComponent_one_realCliffordSpinGroup_one_one :
    connectedComponent (1 : realCliffordSpinGroup 1 1) =
      Set.range realCliffordSpinOneOneHyperbolicRotation := by
  apply subset_antisymm
  · -- The hyperbolic rotations are the kernel of the locally constant sign, hence clopen.
    have h : Set.range realCliffordSpinOneOneHyperbolicRotation =
        realCliffordSpinOneOneSign ⁻¹' {1} := by
      rw [← MonoidHom.coe_range, ← ker_realCliffordSpinOneOneSign, MonoidHom.coe_ker]
    rw [h]
    exact ((isClopen_discrete {1}).preimage
      continuous_realCliffordSpinOneOneSign).connectedComponent_subset (by simp)
  · -- They are the continuous image of the real line through `1`.
    rw [← Multiplicative.ofAdd.surjective.range_comp]
    exact (isPreconnected_range
      (isEmbedding_realCliffordSpinOneOneHyperbolicRotation.continuous.comp
        continuous_ofAdd)).subset_connectedComponent ⟨0, by simp⟩

/-- The identity component of $`\operatorname{Spin}(1, 1)`, as a subgroup, is the group of
hyperbolic rotations. -/
theorem connectedComponentOfOne_realCliffordSpinGroup_one_one :
    Subgroup.connectedComponentOfOne (realCliffordSpinGroup 1 1) =
      realCliffordSpinOneOneHyperbolicRotation.range :=
  SetLike.coe_injective connectedComponent_one_realCliffordSpinGroup_one_one

/-- *$`\operatorname{Spin}(1, 1)` has two connected components*: its identity component has index
two. -/
theorem index_connectedComponentOfOne_realCliffordSpinGroup_one_one :
    (Subgroup.connectedComponentOfOne (realCliffordSpinGroup 1 1)).index = 2 := by
  rw [connectedComponentOfOne_realCliffordSpinGroup_one_one, ← ker_realCliffordSpinOneOneSign,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr realCliffordSpinOneOneSign_surjective,
    Subgroup.card_top]
  exact card_rootsOfUnity_two_eq_two_iff.2 two_ne_zero


/-- *Compact subgroups of $`\operatorname{Spin}(1, 1)` have rapidity zero.* If
$`\zeta(\operatorname{cosh}(t) + \operatorname{sinh}(t, z))` lies in a compact subgroup {lean}`C` of
$`\operatorname{Spin}(1, 1)`, then $`t = 0`: the rapidities of the elements of {lean}`C` form a
compact additive subgroup of $`\mathbb{R}`, which is trivial
({name}`AddSubgroup.eq_bot_of_isCompact`). -/
theorem realCliffordSpinOneOneEquiv_symm_snd_eq_one_of_isCompact
    {C : Subgroup (realCliffordSpinGroup 1 1)}
    (hC : IsCompact (C : Set (realCliffordSpinGroup 1 1)))
    {x : realCliffordSpinGroup 1 1} (hx : x ∈ C) :
    (realCliffordSpinOneOneEquiv.symm x).2 = 1 := by
  let f : realCliffordSpinGroup 1 1 →* Multiplicative ℝ :=
    (MonoidHom.snd _ _).comp realCliffordSpinOneOneEquiv.symm.toMonoidHom
  have hf : Continuous f :=
    continuous_snd.comp realCliffordSpinOneOneContinuousMulEquiv.symm.continuous
  have hH : IsCompact (Subgroup.toAddSubgroup' (C.map f) : Set ℝ) := by
    have h : (Subgroup.toAddSubgroup' (C.map f) : Set ℝ) = Multiplicative.toAdd '' (f '' C) := by
      ext a
      simp [eq_comm]
    rw [h]
    exact (hC.image hf).image continuous_toAdd
  have hmem := (Subgroup.mem_toAddSubgroup' _ (f x).toAdd).mpr (Subgroup.mem_map_of_mem f hx)
  rwa [AddSubgroup.eq_bot_of_isCompact hH, AddSubgroup.mem_bot, toAdd_eq_zero] at hmem

end CliffordAlgebra
