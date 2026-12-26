/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.CompactOpen
public import TauCeti.Topology.ContinuousMap.Precomp
public import TauCeti.Topology.MappingSpace.Evaluation
public import TauCeti.Topology.MappingSpace.Group
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Topology.PathComponent
import TauCeti.Topology.ContinuousMap.CodRestrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Paths of free loops, closed unit-interval paths, and contractible free loops

The free loop space of a space $`Q` is the space $`C(S^1, Q)` of maps from the circle, with the
compact-open topology. Precomposition with the standard quotient
$`\operatorname{unitToCircle} : I \to S^1`, $`t \mapsto \exp(2\pi i t)`, identifies $`C(S^1, Q)`
homeomorphically with the subspace $`\operatorname{ClosedUnitPath}(Q)` of closed unit-interval paths
$`\{p \in C(I, Q) \mid p(0) = p(1)\}`
({forward (full := TauCeti.circleMapHomeomorphClosedUnitPath)}`circleMapHomeomorphClosedUnitPath`),
compatibly with evaluation at $`1 \in S^1`, constant loops, and the based loop fibre
$`\operatorname{BasedMap}(\operatorname{Circle}, Q, 1, x) \simeq_t \operatorname{Path}(x, x)`
({forward (full := TauCeti.basedMapCircleOneHomeomorphPath)}`basedMapCircleOneHomeomorphPath`).

The free loop space of a topological group $`G` is the product of the group and its based loop space
at $`1`, $`G \times \Omega G \simeq_t C(S^1, G)`
({forward}`TauCeti.circleMapGroupHomeomorphLoopSpace`), through this identification of loops based
at $`1 \in S^1` with paths.

Its subspace $`\mathcal{L}_0Q` of *contractible* loops ({forward}`TauCeti.contractibleLoops`)
consists of the loops joined by a path in the free loop space to a constant loop, equivalently to
the constant loop at their own basepoint
({forward (full := TauCeti.mem_contractibleLoops_iff_joined_const)}`mem_contractibleLoops_iff_joined_const`),
so $`\mathcal{L}_0Q` is the union of the path components of the constant loops
({forward (full := TauCeti.pathComponent_const_subset_contractibleLoops)}`pathComponent_const_subset_contractibleLoops`),
and so is open when the free loop space is locally path-connected
({forward}`TauCeti.isOpen_contractibleLoops`). It contains the path component of each of its points
({forward}`TauCeti.pathComponent_subset_contractibleLoops`), so it inherits local path-connectedness
from the free loop space ({forward}`TauCeti.locallyPathConnectedSpace_contractibleLoops`). For a
path-connected $`Q` it is a single path component
({forward}`TauCeti.contractibleLoops_eq_pathComponent`), so $`\mathcal{L}_0Q` is path connected
({forward}`TauCeti.isPathConnected_contractibleLoops`). The constant loops embed in
$`\mathcal{L}_0Q` ({forward}`TauCeti.isEmbedding_constContractibleLoop`), with retraction
{forward}`TauCeti.basepointContractibleLoop` given by evaluation at $`1`. A path in the free loop
space that starts at a constant loop stays in $`\mathcal{L}_0Q`
({forward}`TauCeti.constLoopPath_mem_contractibleLoops`), so the paths from a constant loop to a
constant loop, {forward}`TauCeti.ConstLoopPath`, are the same as such paths in $`\mathcal{L}_0Q`
({forward}`TauCeti.constLoopPathHomeomorph`).

For a topological group $`G` the product decomposition of free loops restricts to the contractible
ones: a free loop is contractible exactly when its loop coordinate at $`1` is
({forward}`TauCeti.mem_contractibleLoops_iff_mem_pathComponent`), so
$`\mathcal{L}_0G \cong G \times \Omega_0G`, where $`\Omega_0G` is the path component of the constant
loop in $`\Omega G 1` ({forward}`TauCeti.contractibleLoopsGroupHomeomorph`). When $`\Omega_0G` is
contractible, as for a torus, evaluation $`\mathcal{L}_0G \to G` is therefore a homotopy equivalence
with homotopy inverse the constant loops ({forward}`TauCeti.contractibleLoopsGroupHomotopyEquiv`).
Left multiplication by a free loop $`f` carries the contractible free loops onto the path component
of $`f` when $`G` is path connected. So then every path component of the free loop space is homotopy
equivalent to $`G`, again through evaluation at $`1`
({forward}`TauCeti.pathComponentGroupHomotopyEquiv`). For the circle, every path component of
$`C(S^1, S^1)` is homotopy equivalent to $`S^1`.

## Main declarations

* {forward}`TauCeti.ClosedUnitPath`, {forward}`TauCeti.circleMapHomeomorphClosedUnitPath`:
  $`C(\operatorname{Circle}, Q) \simeq_t \{p \in C(I, Q) \mid p(0) = p(1)\}`.
* {forward}`TauCeti.unitAddCircleMapHomeomorphClosedUnitPath`: the same for maps from
  {name}`UnitAddCircle`.
* {forward}`GenLoop.exists_unitAddCircle_apply_eq`: a generalized loop of dimension one is traced by
  a map from {name}`UnitAddCircle`.
* {forward}`TauCeti.basedMapCircleOneHomeomorphPath`:
  $`\operatorname{BasedMap}(\operatorname{Circle}, Q, 1, x) \simeq_t \operatorname{Path}(x, x)`.
* {forward}`TauCeti.circleMapGroupHomeomorphLoopSpace`: $`G \times \Omega G \simeq_t C(S^1, G)` for
  a topological group $`G`, sending $`(g, \gamma)` to the loop $`t \mapsto g \gamma(t)`, with the
  characteristic lemmas
  {forward}`TauCeti.circleMapGroupHomeomorphLoopSpace_apply_unitToCircle`,
  {forward}`TauCeti.circleMapGroupHomeomorphLoopSpace_symm_fst` and
  {forward}`TauCeti.circleMapGroupHomeomorphLoopSpace_symm_snd_apply`.
* {forward}`Path.continuous_toCircle`: reading loops as circle maps is continuous.
* {forward}`Path.joined_toCircle_iff_homotopicWith`: two loops are joined in
  $`C(\operatorname{Circle}, Q)` exactly when they are homotopic through closed paths $`I \to Q`.
* {forward}`TauCeti.contractibleLoops`, {forward}`TauCeti.basepointContractibleLoop`: the
  contractible free loops $`\mathcal{L}_0Q` and basepoint evaluation $`\mathcal{L}_0Q \to Q` at
  $`1 \in \operatorname{Circle}`.
* {forward}`TauCeti.constContractibleLoop`: the constant loops as a continuous map
  $`Q \to \mathcal{L}_0Q`, an embedding by {forward}`TauCeti.isEmbedding_constContractibleLoop`.
* {forward}`ContinuousMap.postcompContractibleLoops`: postcomposition as a continuous map on
  contractible free loops, transporting continuous families and homotopies of such families.
* {forward}`TauCeti.precompContractibleLoops`: precomposition by a continuous circle map on
  $`\mathcal{L}_0Q`, with identity and contravariant composition laws.
* {forward}`TauCeti.isPathConnected_contractibleLoops`: $`\mathcal{L}_0Q` is path connected when
  $`Q` is.
* {forward}`TauCeti.locallyPathConnectedSpace_contractibleLoops`: $`\mathcal{L}_0Q` is locally
  path-connected when $`C(S^1, Q)` is.
* {forward}`TauCeti.ConstLoopPath`, {forward}`TauCeti.ContractibleConstLoopPath`,
  {forward}`TauCeti.constLoopPathHomeomorph`, {forward}`TauCeti.BasedConstLoopPath`,
  {forward}`TauCeti.BasedContractibleConstLoopPath`.
* {forward}`TauCeti.contractibleLoopsGroupHomeomorph`: $`G \times \Omega_0G \simeq_t \mathcal{L}_0G`
  for a topological group $`G`.
* {forward}`TauCeti.contractibleLoopsGroupHomotopyEquiv`: evaluation $`\mathcal{L}_0G \simeq_h G`
  when $`\Omega_0G` is contractible, with homotopy inverse the constant loops.
* {forward}`TauCeti.pathComponentGroupHomotopyEquiv`: evaluation on any path component of
  $`C(S^1, G)` is a homotopy equivalence onto $`G` when $`G` is path connected and $`\Omega_0G` is
  contractible.
-/

public section

noncomputable section

open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable (Q : Type*) [TopologicalSpace Q]

/-- The paths $`I \to C(S^1, Q)` in the free loop space from a constant loop to a constant loop,
with the compact-open topology. -/
abbrev ConstLoopPath : Type _ :=
  {p : C(I, C(Circle, Q)) // (∃ q, p 0 = ContinuousMap.const Circle q) ∧
    ∃ q, p 1 = ContinuousMap.const Circle q}

variable {Q}

variable (Q) in
/-- The *contractible free loops* $`\mathcal{L}_0Q \subseteq C(S^1, Q)`: the loops joined by a path
in the free loop space to a constant loop. -/
def contractibleLoops : Set C(Circle, Q) :=
  {γ | ∃ q, Joined γ (ContinuousMap.const Circle q)}

/-- A free loop is contractible exactly when it is joined, by a path in the free loop space, to a
constant loop. -/
@[simp]
theorem mem_contractibleLoops_iff {γ : C(Circle, Q)} :
    γ ∈ contractibleLoops Q ↔ ∃ q, Joined γ (ContinuousMap.const Circle q) :=
  Iff.rfl

/-- A constant loop is contractible. -/
theorem const_mem_contractibleLoops (q : Q) : ContinuousMap.const Circle q ∈ contractibleLoops Q :=
  ⟨q, Joined.refl _⟩

/-- The constant loops, as a continuous map $`Q \to \mathcal{L}_0Q`. -/
def constContractibleLoop : C(Q, contractibleLoops Q) :=
  ⟨fun q => ⟨ContinuousMap.const Circle q, const_mem_contractibleLoops q⟩,
    ContinuousMap.continuous_const'.subtype_mk _⟩

/-- The underlying free loop of {lean}`constContractibleLoop q` is the constant loop at {lean}`q`.
-/
@[simp]
theorem coe_constContractibleLoop (q : Q) :
    (constContractibleLoop q : C(Circle, Q)) = ContinuousMap.const Circle q := by
  rw [constContractibleLoop]
  -- the underlying free loop of the subtype element built there is the constant loop
  rfl

section Postcomp

variable {R S : Type*} [TopologicalSpace R] [TopologicalSpace S]

/-- A continuous map sends contractible free loops to contractible free loops. -/
theorem _root_.ContinuousMap.comp_mem_contractibleLoops (g : C(Q, R)) {γ : C(Circle, Q)}
    (hγ : γ ∈ contractibleLoops Q) : g.comp γ ∈ contractibleLoops R := by
  obtain ⟨q, hq⟩ := mem_contractibleLoops_iff.mp hγ
  refine mem_contractibleLoops_iff.mpr ⟨g q, ?_⟩
  simpa only [ContinuousMap.comp_const] using hq.map (ContinuousMap.continuous_postcomp g)

/-- Postcomposition as a continuous map of contractible free-loop spaces. -/
def _root_.ContinuousMap.postcompContractibleLoops (g : C(Q, R)) :
    C(contractibleLoops Q, contractibleLoops R) :=
  ((⟨g.comp, ContinuousMap.continuous_postcomp g⟩ : C(C(Circle, Q), C(Circle, R))).comp
    (ContinuousMap.subtypeVal (contractibleLoops Q))).codRestrict _
      (fun γ ↦ g.comp_mem_contractibleLoops γ.property)

/-- The underlying loop of the image is the composite with the given continuous map. -/
@[simp]
theorem _root_.ContinuousMap.coe_postcompContractibleLoops (g : C(Q, R)) (γ : contractibleLoops Q) :
    (g.postcompContractibleLoops γ : C(Circle, R)) = g.comp γ.val := by
  rw [ContinuousMap.postcompContractibleLoops, ContinuousMap.coe_codRestrict_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.subtypeVal_apply]

/-- Postcomposition by the identity preserves every contractible loop. -/
@[simp]
theorem _root_.ContinuousMap.postcompContractibleLoops_id :
    (ContinuousMap.id Q).postcompContractibleLoops = ContinuousMap.id (contractibleLoops Q) := by
  ext γ : 1
  apply Subtype.ext
  simp

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem _root_.ContinuousMap.postcompContractibleLoops_comp (h : C(R, S)) (g : C(Q, R)) :
    (h.comp g).postcompContractibleLoops =
      h.postcompContractibleLoops.comp g.postcompContractibleLoops := by
  ext γ : 1
  apply Subtype.ext
  simp [ContinuousMap.comp_assoc]

/-- Mapping a constant loop gives the constant loop at the image point. -/
@[simp]
theorem _root_.ContinuousMap.postcompContractibleLoops_constContractibleLoop (g : C(Q, R)) (q : Q) :
    g.postcompContractibleLoops (constContractibleLoop q) = constContractibleLoop (g q) := by
  apply Subtype.ext
  simp only [ContinuousMap.coe_postcompContractibleLoops, coe_constContractibleLoop,
    ContinuousMap.comp_const]

/-- Postcomposition sends the constant-loop family to the constant loops of the image points. -/
@[simp]
theorem _root_.ContinuousMap.postcompContractibleLoops_comp_constContractibleLoop (g : C(Q, R)) :
    g.postcompContractibleLoops.comp constContractibleLoop = constContractibleLoop.comp g :=
  ContinuousMap.ext (g.postcompContractibleLoops_constContractibleLoop ·)

end Postcomp

/-- The constant loops form a topological embedding $`Q \to \mathcal{L}_0Q`, the codomain
restriction of the embedding of constant maps. -/
theorem isEmbedding_constContractibleLoop :
    Topology.IsEmbedding (constContractibleLoop (Q := Q)) :=
  ContinuousMap.isEmbedding_const.codRestrict _ const_mem_contractibleLoops

private theorem precomp_mem_contractibleLoops (reparam : C(Circle, Circle))
    {γ : C(Circle, Q)} (hγ : γ ∈ contractibleLoops Q) :
    γ.comp reparam ∈ contractibleLoops Q := by
  obtain ⟨q, hq⟩ := mem_contractibleLoops_iff.mp hγ
  refine mem_contractibleLoops_iff.mpr ⟨q, ?_⟩
  simpa using hq.map (ContinuousMap.continuous_precomp reparam)

/-- Precomposition by a fixed continuous circle map on the contractible free-loop space. -/
def precompContractibleLoops (reparam : C(Circle, Circle)) :
    C(contractibleLoops Q, contractibleLoops Q) where
  toFun γ := ⟨γ.val.comp reparam, precomp_mem_contractibleLoops reparam γ.property⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp reparam).comp continuous_subtypeVal).subtype_mk _

/-- The reparametrized loop evaluates the original loop at the new parameter. -/
@[simp]
theorem precompContractibleLoops_apply (reparam : C(Circle, Circle))
    (γ : contractibleLoops Q) (z : Circle) :
    (precompContractibleLoops reparam γ).val z = γ.val (reparam z) :=
  (rfl)

/-- Precomposing contractible loops by the identity circle map gives the identity. -/
@[simp]
theorem precompContractibleLoops_id :
    precompContractibleLoops (Q := Q) (ContinuousMap.id Circle) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Precomposition on contractible loops reverses composition of circle maps. -/
theorem precompContractibleLoops_comp (f g : C(Circle, Circle)) :
    precompContractibleLoops (Q := Q) (f.comp g) =
      (precompContractibleLoops g).comp (precompContractibleLoops f) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Every loop along a path of free loops that starts at a constant loop is contractible: a path
in {lean}`ConstLoopPath Q` is a path in $`\mathcal{L}_0Q`. -/
theorem constLoopPath_mem_contractibleLoops (p : ConstLoopPath Q) (t : I) :
    p.val t ∈ contractibleLoops Q := by
  obtain ⟨⟨q, hq⟩, -⟩ := p.property
  have h : Joined (0 : I) t := ⟨⟨⟨fun s => s * t, by fun_prop⟩, by simp, by simp⟩⟩
  have h' := h.map p.val.continuous
  rw [hq] at h'
  exact ⟨q, h'.symm⟩

variable (Q) in
/-- The paths in the free loop space from the constant loop at {lean}`x` to a constant loop. -/
abbrev BasedConstLoopPath (x : Q) : Type _ :=
  {p : ConstLoopPath Q // p.val 0 = ContinuousMap.const Circle x}

variable (Q) in
/-- The paths in the contractible free loops $`\mathcal{L}_0Q` from a constant loop to a constant
loop. -/
abbrev ContractibleConstLoopPath : Type _ :=
  {p : C(I, contractibleLoops Q) //
    (∃ q, p 0 = constContractibleLoop q) ∧ ∃ q, p 1 = constContractibleLoop q}

/-- A path of free loops from a constant loop to a constant loop is a path in the contractible free
loops $`\mathcal{L}_0Q`. -/
def constLoopPathHomeomorph : ConstLoopPath Q ≃ₜ ContractibleConstLoopPath Q where
  toFun p := ⟨⟨fun t => ⟨p.val t, constLoopPath_mem_contractibleLoops p t⟩,
      p.val.continuous.subtype_mk _⟩,
    ⟨p.property.1.choose, Subtype.ext p.property.1.choose_spec⟩, ⟨p.property.2.choose,
        Subtype.ext p.property.2.choose_spec⟩⟩
  invFun r := ⟨(ContinuousMap.mk Subtype.val continuous_subtypeVal).comp r.val,
    ⟨r.property.1.choose, congrArg Subtype.val r.property.1.choose_spec⟩,
    ⟨r.property.2.choose, congrArg Subtype.val r.property.2.choose_spec⟩⟩
  -- both composites rebuild the same data, by the definitional eta rules for subtypes
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    refine ((ContinuousMap.isInducing_postcomp (ContinuousMap.mk Subtype.val
      continuous_subtypeVal) Topology.IsInducing.subtypeVal).continuous_iff).2 ?_
    exact continuous_subtypeVal
  continuous_invFun :=
    continuous_induced_rng.2 ((ContinuousMap.continuous_postcomp _).comp continuous_subtypeVal)

/-- The path of contractible loops, read in the free loop space, is the original path. -/
@[simp]
theorem coe_constLoopPathHomeomorph (p : ConstLoopPath Q) (t : I) :
    ((constLoopPathHomeomorph p).val t : C(Circle, Q)) = p.val t := by
  rw [constLoopPathHomeomorph]
  -- the underlying free loop at `t` is `p.1 t`, by construction of `toFun`
  rfl

variable (Q) in
/-- The paths in the contractible free loops from the constant loop at {lean}`x` to a constant loop.
-/
abbrev BasedContractibleConstLoopPath (x : Q) : Type _ :=
  {p : ContractibleConstLoopPath Q // p.val 0 = constContractibleLoop x}

/-- The inverse of {name}`constLoopPathHomeomorph` reads a path in the contractible loops in the
free loop space. -/
@[simp]
theorem coe_constLoopPathHomeomorph_symm (r : ContractibleConstLoopPath Q) (t : I) :
    (constLoopPathHomeomorph.symm r).val t = (r.val t : C(Circle, Q)) := by
  have h := coe_constLoopPathHomeomorph (constLoopPathHomeomorph.symm r) t
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-! ### Closed unit-interval paths and circle maps -/

variable (Q) in
/-- Closed paths on the unit interval $`I`, with the subspace compact-open topology. -/
abbrev ClosedUnitPath : Type _ :=
  {p : C(I, Q) // p 0 = p 1}

private theorem factorsThrough_unitToCircle_iff (g : C(I, Q)) :
    Function.FactorsThrough g unitToCircle ↔ g 0 = g 1 where
  mp h := h (unitToCircle_zero.trans unitToCircle_one.symm)
  mpr hg _ _ hst := by
    rcases eq_or_of_unitToCircle_eq hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hg
    · exact hg.symm

/-- *Circle maps are closed unit-interval paths.* Precomposition with {name}`unitToCircle` is a
homeomorphism {lean}`C(Circle, Q) ≃ₜ ClosedUnitPath Q`. -/
def circleMapHomeomorphClosedUnitPath : C(Circle, Q) ≃ₜ ClosedUnitPath Q :=
  (ContinuousMap.homeomorphFactorsThrough unitToCircle unitToCircle.continuous.isProperMap
      unitToCircle_surjective).trans
    { toFun g := ⟨g.val, (factorsThrough_unitToCircle_iff g.val).1 g.property⟩
      invFun p := ⟨p.val, (factorsThrough_unitToCircle_iff p.val).2 p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }

@[simp]
theorem coe_circleMapHomeomorphClosedUnitPath (γ : C(Circle, Q)) :
    (circleMapHomeomorphClosedUnitPath γ : C(I, Q)) = γ.comp unitToCircle := by
  rw [circleMapHomeomorphClosedUnitPath, Homeomorph.trans_apply]
  exact ContinuousMap.homeomorphFactorsThrough_apply unitToCircle
    unitToCircle.continuous.isProperMap unitToCircle_surjective γ

theorem circleMapHomeomorphClosedUnitPath_apply (γ : C(Circle, Q)) (t : I) :
    (circleMapHomeomorphClosedUnitPath γ).val t = γ (unitToCircle t) := by
  rw [coe_circleMapHomeomorphClosedUnitPath, ContinuousMap.comp_apply]

@[simp]
theorem circleMapHomeomorphClosedUnitPath_symm_unitToCircle (p : ClosedUnitPath Q) (t : I) :
    circleMapHomeomorphClosedUnitPath.symm p (unitToCircle t) = p.val t := by
  have h := circleMapHomeomorphClosedUnitPath_apply (circleMapHomeomorphClosedUnitPath.symm p) t
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem circleMapHomeomorphClosedUnitPath_symm_one (p : ClosedUnitPath Q) :
    circleMapHomeomorphClosedUnitPath.symm p 1 = p.val 0 := by
  rw [← unitToCircle_zero, circleMapHomeomorphClosedUnitPath_symm_unitToCircle]

@[simp]
theorem circleMapHomeomorphClosedUnitPath_const (q : Q) :
    circleMapHomeomorphClosedUnitPath (ContinuousMap.const Circle q) =
      ⟨ContinuousMap.const I q, rfl⟩ :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ circleMapHomeomorphClosedUnitPath_apply _ _)

@[simp]
theorem circleMapHomeomorphClosedUnitPath_symm_const (q : Q) :
    circleMapHomeomorphClosedUnitPath.symm ⟨ContinuousMap.const I q, rfl⟩ =
      ContinuousMap.const Circle q :=
  circleMapHomeomorphClosedUnitPath.injective (by simp)

/-- *Maps from {name}`UnitAddCircle` are closed unit-interval paths*:
{name}`circleMapHomeomorphClosedUnitPath` after identifying {name}`UnitAddCircle` with
{name}`Circle` by {name}`AddCircle.homeomorphCircle`. -/
def unitAddCircleMapHomeomorphClosedUnitPath : C(UnitAddCircle, Q) ≃ₜ ClosedUnitPath Q :=
  ((AddCircle.homeomorphCircle one_ne_zero).arrowCongr (Homeomorph.refl Q)).trans
    circleMapHomeomorphClosedUnitPath

@[simp]
theorem unitAddCircleMapHomeomorphClosedUnitPath_apply (γ : C(UnitAddCircle, Q)) (t : I) :
    (unitAddCircleMapHomeomorphClosedUnitPath γ).val t = γ ((t : ℝ) : UnitAddCircle) := by
  rw [unitAddCircleMapHomeomorphClosedUnitPath, Homeomorph.trans_apply,
    circleMapHomeomorphClosedUnitPath_apply]
  exact congrArg γ (homeomorphCircle_symm_unitToCircle t)

/-- The map from {name}`UnitAddCircle` of a closed path {lean}`p` sends the class of {lean}`t` to
{lean}`p.val t`. -/
@[simp]
theorem unitAddCircleMapHomeomorphClosedUnitPath_symm_apply (p : ClosedUnitPath Q) (t : I) :
    unitAddCircleMapHomeomorphClosedUnitPath.symm p ((t : ℝ) : UnitAddCircle) = p.val t := by
  rw [← unitAddCircleMapHomeomorphClosedUnitPath_apply, Homeomorph.apply_symm_apply]

/-- A generalized loop of dimension one is traced by a map from the circle
$`\mathbb{R} / \mathbb{Z}`. -/
theorem _root_.GenLoop.exists_unitAddCircle_apply_eq {x : Q} (p : Ω^ (Fin 1) Q x) :
    ∃ ℓ : C(UnitAddCircle, Q), ∀ t : I, ℓ (t : ℝ) = p (fun _ ↦ t) :=
  ⟨unitAddCircleMapHomeomorphClosedUnitPath.symm
      ⟨⟨fun t ↦ p (fun _ ↦ t), by fun_prop⟩,
        (GenLoop.boundary p _ ⟨0, Or.inl rfl⟩).trans
          (GenLoop.boundary p _ ⟨0, Or.inr rfl⟩).symm⟩,
    fun t ↦ unitAddCircleMapHomeomorphClosedUnitPath_symm_apply _ t⟩

/-- Restricting {name}`circleMapHomeomorphClosedUnitPath` to the fibre of evaluation at
$`1 \in \operatorname{Circle}` over {lean}`x` gives the homeomorphism
{lean}`BasedMap Circle Q 1 x ≃ₜ Path x x`. -/
def basedMapCircleOneHomeomorphPath (x : Q) : BasedMap Circle Q 1 x ≃ₜ Path x x :=
  (Homeomorph.subtype (q := fun p : ClosedUnitPath Q ↦ p.val 0 = x)
    circleMapHomeomorphClosedUnitPath fun γ ↦ by
      rw [← unitToCircle_zero, ← circleMapHomeomorphClosedUnitPath_apply]).trans
    { toFun p := ⟨p.val.val, p.property, p.val.property.symm.trans p.property⟩
      invFun ω := ⟨⟨ω.toContinuousMap, ω.source.trans ω.target.symm⟩, ω.source⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal.subtypeVal
      continuous_invFun :=
        ((continuous_induced_dom :
          Continuous (Path.toContinuousMap : Path x x → C(I, Q))).subtype_mk _).subtype_mk _ }

@[simp]
theorem basedMapCircleOneHomeomorphPath_apply (x : Q) (γ : BasedMap Circle Q 1 x) (t : I) :
    basedMapCircleOneHomeomorphPath x γ t = γ.val (unitToCircle t) := by
  simp [basedMapCircleOneHomeomorphPath]

@[simp]
theorem basedMapCircleOneHomeomorphPath_symm_unitToCircle (x : Q) (ω : Path x x) (t : I) :
    ((basedMapCircleOneHomeomorphPath x).symm ω).val (unitToCircle t) = ω t := by
  have h := basedMapCircleOneHomeomorphPath_apply x ((basedMapCircleOneHomeomorphPath x).symm ω) t
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem basedMapCircleOneHomeomorphPath_symm_refl (x : Q) :
    (basedMapCircleOneHomeomorphPath x).symm (Path.refl x) = ⟨ContinuousMap.const Circle x, rfl⟩ :=
  (basedMapCircleOneHomeomorphPath x).injective (by ext t; simp)

/-- The underlying circle map of {lean}`(basedMapCircleOneHomeomorphPath x).symm ω` agrees with
{lean}`Path.toCircle ω`. -/
theorem coe_basedMapCircleOneHomeomorphPath_symm (x : Q) (ω : Path x x) :
    ((basedMapCircleOneHomeomorphPath x).symm ω).val = ω.toCircle := by
  ext z
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  rw [basedMapCircleOneHomeomorphPath_symm_unitToCircle, ω.toCircle_unitToCircle]

/-! ### The free loop space of a topological group -/

section TopologicalGroup

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- *The free loop space of a topological group is a product*,
$`G \times \Omega G \simeq_t C(S^1, G)`: the pair $`(g, \gamma)` of a group element and a loop at
$`1` goes to the free loop $`t \mapsto g \gamma(t)`, read on the circle through
{name}`TauCeti.basedMapCircleOneHomeomorphPath`. The inverse records the value at $`1 \in S^1` and
translates the loop back to $`1`. -/
def circleMapGroupHomeomorphLoopSpace : G × Path (1 : G) 1 ≃ₜ C(Circle, G) :=
  (Homeomorph.prodCongr (Homeomorph.refl G) (basedMapCircleOneHomeomorphPath (1 : G)).symm).trans
    (mappingSpaceGroupHomeomorph 1)

variable {G}

/-- The free loop of $`(g, \gamma)` at the image {lean}`unitToCircle t` of a time {lean}`t` is
$`g \gamma(t)`. -/
@[simp]
theorem circleMapGroupHomeomorphLoopSpace_apply_unitToCircle (g : G) (γ : Path (1 : G) 1)
    (t : unitInterval) :
    circleMapGroupHomeomorphLoopSpace G (g, γ) (unitToCircle t) = g * γ t := by
  simp [circleMapGroupHomeomorphLoopSpace]

/-- The group coordinate of a free loop in {lean}`G` is its value at $`1 \in S^1`. -/
@[simp]
theorem circleMapGroupHomeomorphLoopSpace_symm_fst (f : C(Circle, G)) :
    ((circleMapGroupHomeomorphLoopSpace G).symm f).1 = f 1 :=
  mappingSpaceGroupHomeomorph_symm_fst 1 f

/-- The loop coordinate of a free loop {lean}`f` in {lean}`G` is the loop
$`t \mapsto f(1)^{-1} f(t)` at $`1`. -/
@[simp]
theorem circleMapGroupHomeomorphLoopSpace_symm_snd_apply (f : C(Circle, G)) (t : unitInterval) :
    ((circleMapGroupHomeomorphLoopSpace G).symm f).2 t = (f 1)⁻¹ * f (unitToCircle t) := by
  simp [circleMapGroupHomeomorphLoopSpace]

end TopologicalGroup

/-! ### Basepoint evaluation on contractible free loops -/

/-- Basepoint evaluation $`\mathcal{L}_0Q \to Q` at $`1 \in \operatorname{Circle}`. -/
def basepointContractibleLoop : C(contractibleLoops Q, Q) :=
  (mappingSpaceEval (1 : Circle)).comp (ContinuousMap.subtypeVal (contractibleLoops Q))

@[simp]
theorem basepointContractibleLoop_apply (γ : contractibleLoops Q) :
    basepointContractibleLoop γ = γ.val 1 := by
  simp [basepointContractibleLoop]

/-- Basepoint evaluation commutes with postcomposition of contractible loops. -/
@[simp]
theorem _root_.ContinuousMap.basepointContractibleLoop_comp_postcompContractibleLoops
    {R : Type*} [TopologicalSpace R] (g : C(Q, R)) :
    basepointContractibleLoop.comp g.postcompContractibleLoops =
      g.comp basepointContractibleLoop := by
  ext γ
  simp [basepointContractibleLoop_apply]

theorem basepointContractibleLoop_constContractibleLoop (q : Q) :
    basepointContractibleLoop (constContractibleLoop q) = q := by
  simp [basepointContractibleLoop_apply]

@[simp]
theorem basepointContractibleLoop_comp_constContractibleLoop :
    (basepointContractibleLoop (Q := Q)).comp constContractibleLoop = ContinuousMap.id Q :=
  ContinuousMap.ext basepointContractibleLoop_constContractibleLoop

/-- The contractible free loops contain the path component of every constant loop. -/
theorem pathComponent_const_subset_contractibleLoops (q : Q) :
    pathComponent (ContinuousMap.const Circle q) ⊆ contractibleLoops Q :=
  fun _ h ↦ mem_contractibleLoops_iff.2 ⟨q, h.symm⟩

/-- The contractible free loops contain the path component of each of their points. -/
theorem pathComponent_subset_contractibleLoops {γ : C(Circle, Q)} (hγ : γ ∈ contractibleLoops Q) :
    pathComponent γ ⊆ contractibleLoops Q := by
  obtain ⟨q, hq⟩ := mem_contractibleLoops_iff.1 hγ
  exact (pathComponent_congr hq.symm).subset.trans (pathComponent_const_subset_contractibleLoops q)

/-- For a path-connected {lean}`Q`, the contractible free loops are the path component of any
constant loop. -/
theorem contractibleLoops_eq_pathComponent [PathConnectedSpace Q] (q : Q) :
    contractibleLoops Q = pathComponent (ContinuousMap.const Circle q) := by
  refine Set.Subset.antisymm (fun γ ⟨q', hq'⟩ ↦ ?_) (pathComponent_const_subset_contractibleLoops q)
  exact ((PathConnectedSpace.joined q q').map
    (ContinuousMap.continuous_const' (X := Circle) (Y := Q))).trans hq'.symm

variable (Q) in
/-- For a path-connected {lean}`Q`, the contractible free loops $`\mathcal{L}_0Q` are path
connected. -/
theorem isPathConnected_contractibleLoops [PathConnectedSpace Q] :
    IsPathConnected (contractibleLoops Q) := by
  obtain ⟨q⟩ := PathConnectedSpace.nonempty (X := Q)
  rw [contractibleLoops_eq_pathComponent q]
  exact isPathConnected_pathComponent

/-- For a path-connected {lean}`Q`, the contractible free loops $`\mathcal{L}_0Q` form a
path-connected space. -/
instance pathConnectedSpace_contractibleLoops [PathConnectedSpace Q] :
    PathConnectedSpace (contractibleLoops Q) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_contractibleLoops Q)

/-- A circle loop is contractible if and only if it is joined in {lean}`C(Circle, Q)` to the
constant loop at its own basepoint {lean}`γ 1`. -/
theorem mem_contractibleLoops_iff_joined_const {γ : C(Circle, Q)} :
    γ ∈ contractibleLoops Q ↔ Joined γ (ContinuousMap.const Circle (γ 1)) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ⟨γ 1, h⟩⟩
  have hc := (hq.map (mappingSpaceEval (1 : Circle)).continuous).map
    (ContinuousMap.continuous_const' (X := Circle) (Y := Q))
  simp only [mappingSpaceEval_apply, ContinuousMap.const_apply] at hc
  exact hq.trans hc.symm

variable (Q) in
/-- In a locally path-connected free loop space, the contractible free loops form an open set:
they are the union of the path components of the constant loops, and path components are open. -/
theorem isOpen_contractibleLoops [LocallyPathConnectedSpace C(Circle, Q)] :
    IsOpen (contractibleLoops Q) := by
  have : contractibleLoops Q = ⋃ q, pathComponent (ContinuousMap.const Circle q) := by
    ext γ
    simp only [mem_contractibleLoops_iff, Set.mem_iUnion]
    exact exists_congr fun _ => ⟨Joined.symm, Joined.symm⟩
  rw [this]
  exact isOpen_iUnion fun q => IsOpen.pathComponent _

/-- The contractible free loops $`\mathcal{L}_0Q` are locally path-connected when the free loop
space is: they form an open subset of it. -/
instance locallyPathConnectedSpace_contractibleLoops [LocallyPathConnectedSpace C(Circle, Q)] :
    LocallyPathConnectedSpace (contractibleLoops Q) :=
  (isOpen_contractibleLoops Q).locallyPathConnectedSpace

/-! ### The contractible free loops of a topological group -/

section TopologicalGroup

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A free loop {lean}`f` in a topological group is contractible exactly when its loop coordinate
$`t \mapsto f(1)^{-1} f(t)` ({name}`TauCeti.circleMapGroupHomeomorphLoopSpace`) is a contractible
loop at $`1`. -/
theorem mem_contractibleLoops_iff_mem_pathComponent (f : C(Circle, G)) :
    f ∈ contractibleLoops G ↔
      ((circleMapGroupHomeomorphLoopSpace G).symm f).2 ∈ pathComponent (Path.refl (1 : G)) := by
  set e := circleMapGroupHomeomorphLoopSpace G
  have hc : e.symm (ContinuousMap.const Circle (f 1)) = (f 1, Path.refl 1) := by
    ext t <;> simp [e]
  rw [mem_contractibleLoops_iff_joined_const, mem_pathComponent_iff, ← e.symm.joined_iff, hc]
  refine ⟨fun h ↦ (h.map continuous_snd).symm, fun h ↦ ?_⟩
  rw [← Prod.mk.eta (p := e.symm f), circleMapGroupHomeomorphLoopSpace_symm_fst]
  exact (Joined.refl _).prod h.symm

variable (G) in
/-- *The contractible free loops of a topological group are a product*,
$`G \times \Omega_0G \simeq_t \mathcal{L}_0G`: the restriction of
{name}`TauCeti.circleMapGroupHomeomorphLoopSpace` sends a group element $`g` and a contractible loop
$`\gamma` at $`1` to the contractible free loop $`t \mapsto g \gamma(t)`. -/
def contractibleLoopsGroupHomeomorph :
    G × pathComponent (Path.refl (1 : G)) ≃ₜ contractibleLoops G where
  toFun p := ⟨circleMapGroupHomeomorphLoopSpace G (p.1, p.2),
    (mem_contractibleLoops_iff_mem_pathComponent _).2 <|
      ((circleMapGroupHomeomorphLoopSpace G).symm_apply_apply (p.1, p.2)).symm ▸ p.2.property⟩
  invFun f := (((circleMapGroupHomeomorphLoopSpace G).symm f).1,
    ⟨((circleMapGroupHomeomorphLoopSpace G).symm f).2,
      (mem_contractibleLoops_iff_mem_pathComponent f.val).1 f.property⟩)
  left_inv p := by
    have h := (circleMapGroupHomeomorphLoopSpace G).symm_apply_apply (p.1, (p.2 : Path (1 : G) 1))
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)
  right_inv f := Subtype.ext <| (circleMapGroupHomeomorphLoopSpace G).apply_symm_apply f.val
  continuous_toFun := ((circleMapGroupHomeomorphLoopSpace G).continuous.comp
    (continuous_fst.prodMk continuous_snd.subtypeVal)).subtype_mk _
  continuous_invFun :=
    have h := (circleMapGroupHomeomorphLoopSpace G).symm.continuous.comp continuous_subtypeVal
    h.fst.prodMk (h.snd.subtype_mk _)

/-- The contractible free loop of $`(g, \gamma)` at the image {lean}`unitToCircle t` of a time
{lean}`t` is $`g \gamma(t)`. -/
@[simp]
theorem contractibleLoopsGroupHomeomorph_apply_unitToCircle
    (p : G × pathComponent (Path.refl (1 : G))) (t : I) :
    (contractibleLoopsGroupHomeomorph G p : C(Circle, G)) (unitToCircle t) =
      p.1 * (p.2 : Path (1 : G) 1) t :=
  circleMapGroupHomeomorphLoopSpace_apply_unitToCircle _ _ t

/-- The group coordinate of a contractible free loop in {lean}`G` is its value at $`1 \in S^1`. -/
@[simp]
theorem contractibleLoopsGroupHomeomorph_symm_fst (f : contractibleLoops G) :
    ((contractibleLoopsGroupHomeomorph G).symm f).1 = (f : C(Circle, G)) 1 :=
  circleMapGroupHomeomorphLoopSpace_symm_fst f.val

/-- The loop coordinate of a contractible free loop {lean}`f` in {lean}`G` is the loop
$`t \mapsto f(1)^{-1} f(t)` at $`1`. -/
@[simp]
theorem contractibleLoopsGroupHomeomorph_symm_snd_apply (f : contractibleLoops G) (t : I) :
    (((contractibleLoopsGroupHomeomorph G).symm f).2 : Path (1 : G) 1) t =
      ((f : C(Circle, G)) 1)⁻¹ * (f : C(Circle, G)) (unitToCircle t) :=
  circleMapGroupHomeomorphLoopSpace_symm_snd_apply f.val t

/-- The constant loops are the contractible free loops with constant loop coordinate. -/
@[simp]
theorem contractibleLoopsGroupHomeomorph_mk_refl (g : G) :
    contractibleLoopsGroupHomeomorph G (g, ⟨Path.refl 1, mem_pathComponent_self _⟩) =
      constContractibleLoop g := by
  ext z
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  simp

variable (G) in
/-- *Evaluation of the contractible free loops of a topological group is a homotopy equivalence when
its contractible loops at $`1` form a contractible space.* If $`\Omega_0G` is contractible, then
evaluation at $`1 \in S^1` is a homotopy equivalence $`\mathcal{L}_0G \simeq_h G`, with homotopy
inverse the constant loops $`i_G : G \to \mathcal{L}_0G`. It is the splitting
$`\mathcal{L}_0G \simeq_t G \times \Omega_0G` ({name}`TauCeti.contractibleLoopsGroupHomeomorph`)
followed by the projection collapsing the contractible factor onto the slice of the constant loop
({name}`ContinuousMap.HomotopyEquiv.prodContractibleAt`). -/
def contractibleLoopsGroupHomotopyEquiv [ContractibleSpace (pathComponent (Path.refl (1 : G)))] :
    ContinuousMap.HomotopyEquiv (contractibleLoops G) G :=
  (contractibleLoopsGroupHomeomorph G).symm.toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractibleAt G
      ⟨Path.refl 1, mem_pathComponent_self _⟩).symm

/-- {name}`TauCeti.contractibleLoopsGroupHomotopyEquiv` is evaluation at $`1 \in S^1`. -/
@[simp]
theorem contractibleLoopsGroupHomotopyEquiv_apply
    [ContractibleSpace (pathComponent (Path.refl (1 : G)))] (f : contractibleLoops G) :
    contractibleLoopsGroupHomotopyEquiv G f = (f : C(Circle, G)) 1 := by
  simp only [contractibleLoopsGroupHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, ContinuousMap.HomotopyEquiv.prodContractibleAt_symm_apply,
    contractibleLoopsGroupHomeomorph_symm_fst]

/-- The homotopy inverse of {name}`TauCeti.contractibleLoopsGroupHomotopyEquiv` is the inclusion of
the constant loops. -/
@[simp]
theorem contractibleLoopsGroupHomotopyEquiv_symm_apply
    [ContractibleSpace (pathComponent (Path.refl (1 : G)))] (g : G) :
    (contractibleLoopsGroupHomotopyEquiv G).symm g = constContractibleLoop g := by
  simp [contractibleLoopsGroupHomotopyEquiv]

section PathComponent

variable [PathConnectedSpace G]

/-- Left multiplication by $`f^{-1}` carries the path component of a free loop {lean}`f` in a
path-connected topological group onto the contractible free loops. -/
private def pathComponentGroupHomeomorph (f : C(Circle, G)) :
    pathComponent f ≃ₜ contractibleLoops G :=
  ((Homeomorph.mulLeft f⁻¹).pathComponent (inv_mul_cancel f)).trans <| Homeomorph.setCongr <| by
    rw [contractibleLoops_eq_pathComponent (1 : G), ContinuousMap.const_one]

private theorem coe_pathComponentGroupHomeomorph_apply (f : C(Circle, G)) (δ : pathComponent f) :
    (pathComponentGroupHomeomorph f δ : C(Circle, G)) = f⁻¹ * δ :=
  Homeomorph.coe_pathComponent_apply _ _ δ

private theorem coe_pathComponentGroupHomeomorph_symm_apply (f : C(Circle, G))
    (γ : contractibleLoops G) :
    ((pathComponentGroupHomeomorph f).symm γ : C(Circle, G)) = f * γ :=
  (Homeomorph.coe_pathComponent_symm_apply _ _ _).trans <| by
    simp [Homeomorph.setCongr, Homeomorph.mulLeft_symm]

variable [ContractibleSpace (pathComponent (Path.refl (1 : G)))]

/-- Evaluation at $`1 \in S^1` on the path component of a free loop {lean}`f`, translated by
{lean}`(f 1)⁻¹`, as a homotopy equivalence onto {lean}`G`. -/
private def pathComponentGroupHomotopyEquivAux (f : C(Circle, G)) :
    ContinuousMap.HomotopyEquiv (pathComponent f) G :=
  (pathComponentGroupHomeomorph f).toHomotopyEquiv.trans (contractibleLoopsGroupHomotopyEquiv G)

private theorem pathComponentGroupHomotopyEquivAux_apply (f : C(Circle, G))
    (δ : pathComponent f) :
    pathComponentGroupHomotopyEquivAux f δ = (f 1)⁻¹ * (δ : C(Circle, G)) 1 := by
  simp [pathComponentGroupHomotopyEquivAux, coe_pathComponentGroupHomeomorph_apply]

/-- Evaluation at $`1 \in S^1` is homotopic to its translate by {lean}`(f 1)⁻¹`, along a path from
$`1` to {lean}`(f 1)⁻¹` in the path-connected group {lean}`G`. -/
private theorem homotopic_evalOne (f : C(Circle, G)) :
    ContinuousMap.Homotopic (⟨fun δ ↦ (δ : C(Circle, G)) 1, by fun_prop⟩ : C(pathComponent f, G))
      (pathComponentGroupHomotopyEquivAux f).toFun :=
  ⟨{ toFun q := PathConnectedSpace.somePath (1 : G) (f 1)⁻¹ q.1 * (q.2 : C(Circle, G)) 1
     continuous_toFun := by fun_prop
     map_zero_left δ := by simp
     map_one_left δ := by simp [← pathComponentGroupHomotopyEquivAux_apply] }⟩

/-- *Every path component of the free loop space of a path-connected topological group {lean}`G` is
homotopy equivalent to {lean}`G` when $`\Omega_0G` is contractible.* On the path component of a free
loop {lean}`f`, evaluation at $`1 \in S^1` is a homotopy equivalence onto {lean}`G`, with homotopy
inverse $`g \mapsto f \cdot g`, the loop $`t \mapsto f(t) g`. Left multiplication by $`f^{-1}`
identifies the component of {lean}`f` with the contractible free loops, where evaluation is a
homotopy equivalence ({name}`TauCeti.contractibleLoopsGroupHomotopyEquiv`). For the circle, every
path component of $`\mathcal{L}S^1` is homotopy equivalent to $`S^1`. -/
def pathComponentGroupHomotopyEquiv (f : C(Circle, G)) :
    ContinuousMap.HomotopyEquiv (pathComponent f) G :=
  (pathComponentGroupHomotopyEquivAux f).ofHomotopic
    ⟨fun δ ↦ (δ : C(Circle, G)) 1, by fun_prop⟩ (homotopic_evalOne f)

/-- {name}`TauCeti.pathComponentGroupHomotopyEquiv` is evaluation at $`1 \in S^1`. -/
@[simp]
theorem pathComponentGroupHomotopyEquiv_apply (f : C(Circle, G)) (δ : pathComponent f) :
    pathComponentGroupHomotopyEquiv f δ = (δ : C(Circle, G)) 1 := by
  rw [pathComponentGroupHomotopyEquiv, ContinuousMap.HomotopyEquiv.ofHomotopic_toFun,
    ContinuousMap.coe_mk]

/-- The homotopy inverse of {name}`TauCeti.pathComponentGroupHomotopyEquiv` sends {lean}`g` to the
free loop $`t \mapsto f(t) g`. -/
@[simp]
theorem coe_pathComponentGroupHomotopyEquiv_symm_apply (f : C(Circle, G)) (g : G) :
    ((pathComponentGroupHomotopyEquiv f).symm g : C(Circle, G)) =
      f * ContinuousMap.const Circle g := by
  simp [pathComponentGroupHomotopyEquiv, pathComponentGroupHomotopyEquivAux,
    ← Homeomorph.symm_toHomotopyEquiv, coe_pathComponentGroupHomeomorph_symm_apply]

end PathComponent

end TopologicalGroup

end TauCeti

/-! ### Free loops as loops, and free homotopies of loops -/

section FreeLoop

variable {X : Type*} [TopologicalSpace X]

namespace Path

variable {x y : X}

/-- Reading loops at {lean}`x` as maps from the circle is continuous. -/
theorem continuous_toCircle (x : X) : Continuous fun γ : Path x x ↦ γ.toCircle := by
  simp_rw [← TauCeti.coe_basedMapCircleOneHomeomorphPath_symm]
  exact continuous_subtypeVal.comp (TauCeti.basedMapCircleOneHomeomorphPath x).symm.continuous

/-- *Free homotopy of loops is homotopy through closed paths.* Two loops, at possibly different
points, are joined by a path in $`C(S^1, X)` exactly when they are homotopic as maps $`I \to X`
through maps taking the same value at $`0` and at $`1`. -/
theorem joined_toCircle_iff_homotopicWith (γ : Path x x) (γ' : Path y y) :
    Joined γ.toCircle γ'.toCircle ↔
      γ.toContinuousMap.HomotopicWith γ'.toContinuousMap fun p ↦ p 0 = p 1 := by
  have h {z : X} (ω : Path z z) : TauCeti.circleMapHomeomorphClosedUnitPath ω.toCircle =
      ⟨ω.toContinuousMap, by simp⟩ := by
    ext t
    simp
  rw [← (TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).joined_iff, h, h,
    ContinuousMap.homotopicWith_iff_joined]

end Path

end FreeLoop
