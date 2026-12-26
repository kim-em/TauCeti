/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.MappingSpace.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on mapping spaces and the evaluation fibration of a homogeneous space

Let a topological group $`G` act continuously on a space $`X`, and let $`B` be a space with a
basepoint $`b_0`. Then $`G` acts on the mapping space $`\operatorname{Map}(B, X)` pointwise,
$`(g \cdot f)(b) = g \cdot f(b)`; this is Mathlib's action {name}`ContinuousMap.instSMul`, jointly
continuous for the compact-open topology. Evaluation at the basepoint
$`ev : \operatorname{Map}(B, X) \to X` is equivariant ({name}`smul_apply`). Its fibre over a point
$`x` is the based mapping space $`\operatorname{Map}_*(B, X)` of maps sending $`b_0` to $`x`, and
the stabilizer of $`x` acts continuously on that fibre
({forward}`TauCeti.BasedMap.instMulActionStabilizer`,
{forward}`TauCeti.BasedMap.instContinuousSMulStabilizer`).

The action restricted to $`G \times \operatorname{Map}_*(B, X)`
({forward}`TauCeti.BasedMap.actionMap`) lies over the orbit map $`g \mapsto g \cdot x`: evaluating
at $`b_0` after acting is the orbit map after projecting to $`G`
({forward}`TauCeti.mappingSpaceEval_actionMap`), a commuting square. On the fibre over $`x` of the
orbit map, the stabilizer, it is the action of the stabilizer on the based mapping space:
{forward (full := TauCeti.BasedMap.actionMap)}`actionMap` is $`(g, \gamma) \mapsto g \cdot \gamma`
({forward}`TauCeti.BasedMap.actionMap_apply`), which for $`g` in the stabilizer is the stabilizer
action ({forward}`TauCeti.BasedMap.coe_stabilizer_smul`). As a map of sets, it induces a bijection
from the balanced product $`G \times_H \operatorname{Map}_*(B, X)`, the quotient of
$`G \times \operatorname{Map}_*(B, X)` by the stabilizer $`H`, onto the maps sending $`b_0` into the
orbit of $`x`: it is $`H`-balanced ({forward}`TauCeti.BasedMap.actionMap_mul_stabilizer`), two pairs
have the same image exactly when they differ by an element of $`H`
({forward}`TauCeti.BasedMap.actionMap_eq_actionMap_iff`), and its image consists of the maps sending
$`b_0` into the orbit of $`x` ({forward}`TauCeti.BasedMap.mem_range_actionMap_iff`). For a
homogeneous space $`X = G / H` and $`B = S^2` these are the actions
$`\Phi : G \times \operatorname{Map}(S^2, G / H) \to \operatorname{Map}(S^2, G / H)` and
$`\Phi_H : H \times \Omega^2(G / H) \to \Omega^2(G / H)` of Barraud–Damian–Humilière–Oancea,
Proposition 6.36: the stabilizer of the coset $`eH` is $`H` ({name}`MulAction.stabilizer_quotient`).

A continuous local section $`s` of the orbit map over an open set $`U`, $`s y \cdot x = y` for
$`y \in U`, translates every map with $`f(b_0) \in U` to a based map:
$`f \mapsto (f(b_0), s(f(b_0))^{-1} \cdot f)` is a local trivialization of evaluation over $`U` with
fibre $`\operatorname{Map}_*(B, X)`, with inverse $`(y, \gamma) \mapsto s(y) \cdot \gamma`
({forward}`TauCeti.mappingSpaceEvalTrivialization`). This is the chart
{name}`TauCeti.equivariantLocalSectionTrivialization` of an equivariant map, which adapts the chart
of {name}`Subgroup.localSectionTrivializationOfCosetFibers` to an action. It generalizes the global
product decomposition $`G \times \operatorname{Map}_*(B, G) \simeq_{t} \operatorname{Map}(B, G)` of
maps into a group
({name (scope := "TauCeti.Topology.MappingSpace.Group")}`TauCeti.mappingSpaceGroupHomeomorph`),
where the section is the identity. In these charts and the charts
{name}`TauCeti.orbitMapTrivialization` of the orbit map given by the same section, the action map is
the action of the stabilizer on the fibre
({forward}`TauCeti.mappingSpaceEvalTrivialization_actionMap`). So if the orbit map has continuous
local sections around every point, then evaluation is locally trivial with fibre
$`\operatorname{Map}_*(B, X)`. It is then a Serre fibration
({forward}`TauCeti.mappingSpaceEval_mem_serreFibrations`), and a Hurewicz fibration over a normal
paracompact space ({forward}`TauCeti.isHurewiczFibration_mappingSpaceEval`). For $`X = G / H` a
local section of the quotient map is a local section of the orbit map of $`eH`
({forward}`TauCeti.mappingSpaceEval_mem_serreFibrations_quotient`).

No compactness or separation assumption is made on $`B`.

## Main declarations

* {forward}`TauCeti.BasedMap.instMulActionStabilizer`: the stabilizer of $`x` acts on
  $`\operatorname{Map}_*(B, X)`.
* {forward}`TauCeti.BasedMap.actionMap`: the action map
  $`G \times \operatorname{Map}_*(B, X) \to \operatorname{Map}(B, X)`.
* {forward}`TauCeti.mappingSpaceEvalTrivialization`: the local trivialization of evaluation given by
  a local section of the orbit map.

## Main results

* {forward}`TauCeti.mappingSpaceEval_actionMap`: the action map lies over the orbit map.
* {forward}`TauCeti.BasedMap.actionMap_eq_actionMap_iff`,
  {forward}`TauCeti.BasedMap.mem_range_actionMap_iff`: the fibres of the action map are the orbits
  of the stabilizer, and its image is the set of maps sending $`b_0` into the orbit of $`x`.
* {forward}`TauCeti.mappingSpaceEvalTrivialization_actionMap`: in local charts the action map is the
  action of the stabilizer on the fibre.
* {forward}`TauCeti.exists_trivialization_mappingSpaceEval`: evaluation is locally trivial when the
  orbit map has local sections.
* {forward}`TauCeti.mappingSpaceEval_mem_serreFibrations`,
  {forward}`TauCeti.isHurewiczFibration_mappingSpaceEval`: evaluation is then a Serre fibration, and
  a Hurewicz fibration over a normal paracompact space.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4, Propositions 6.29 and 6.36.
* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951, §7.
-/

public section

noncomputable section

open Set Topology MulAction

namespace TauCeti

universe u v w

section General

variable {G : Type*} {B : Type u} {X : Type v} [Group G] [TopologicalSpace B]
  [TopologicalSpace X] [MulAction G X]

/-! ### The stabilizer action on based maps -/

section Action

variable [ContinuousConstSMul G X]

namespace BasedMap

variable {b₀ : B} {x : X}

/-- The stabilizer of {lean}`x` acts pointwise on the maps sending the basepoint to {lean}`x`. -/
instance instSMulStabilizer : SMul (stabilizer G x) (BasedMap B X b₀ x) where
  smul h f := ⟨(h : G) • f.val, by
    rw [smul_apply, f.property]
    exact mem_stabilizer_iff.1 h.property⟩

/-- The action of the stabilizer on based maps is the pointwise action. -/
@[simp]
theorem coe_stabilizer_smul (h : stabilizer G x) (f : BasedMap B X b₀ x) :
    ((h • f : BasedMap B X b₀ x) : C(B, X)) = (h : G) • (f : C(B, X)) :=
  (rfl)

/-- The stabilizer of {lean}`x` acts on the based mapping space $`\operatorname{Map}_*(B, X)`. For a
homogeneous space $`G / H` and {lean}`x` the coset $`eH`, the stabilizer is $`H`
({name}`MulAction.stabilizer_quotient`). -/
instance instMulActionStabilizer : MulAction (stabilizer G x) (BasedMap B X b₀ x) where
  one_smul f := Subtype.ext (one_smul G f.val)
  mul_smul h k f := Subtype.ext (mul_smul (h : G) (k : G) f.val)

end BasedMap

end Action

section ContinuousAction

variable [TopologicalSpace G] [ContinuousSMul G X]

namespace BasedMap

variable {b₀ : B} {x : X}

/-- The action of the stabilizer on the based mapping space is jointly continuous. -/
instance instContinuousSMulStabilizer :
    ContinuousSMul (stabilizer G x) (BasedMap B X b₀ x) where
  continuous_smul :=
    ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-! ### The action map over the orbit map -/

variable (b₀ x) in
/-- The action map $`G \times \operatorname{Map}_*(B, X) \to \operatorname{Map}(B, X)`,
$`(g, \gamma) \mapsto g \cdot \gamma`. It lies over the orbit map $`g \mapsto g \cdot x`
({forward}`TauCeti.mappingSpaceEval_actionMap`). For $`g` in the stabilizer of {lean}`x`,
$`g \cdot \gamma` is the stabilizer action on based maps
({name}`TauCeti.BasedMap.coe_stabilizer_smul`). -/
def actionMap : C(G × BasedMap B X b₀ x, C(B, X)) :=
  ⟨fun p ↦ p.1 • p.2.val, continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)⟩

/-- The action map translates a based map by the group element. -/
@[simp]
theorem actionMap_apply (p : G × BasedMap B X b₀ x) : actionMap b₀ x p = p.1 • p.2.val :=
  (rfl)

end BasedMap

/-- The action map lies over the orbit map: evaluating $`g \cdot \gamma` at the basepoint gives
$`g \cdot x`. -/
theorem mappingSpaceEval_actionMap {b₀ : B} {x : X}
    (p : G × BasedMap B X b₀ x) :
    mappingSpaceEval b₀ (BasedMap.actionMap b₀ x p) = p.1 • x := by
  rw [BasedMap.actionMap_apply, mappingSpaceEval_apply, smul_apply, p.2.property]

namespace BasedMap

variable {b₀ : B} {x : X}

/-- The action map at the identity is the inclusion of the based maps. -/
theorem actionMap_one (γ : BasedMap B X b₀ x) : actionMap b₀ x ((1 : G), γ) = γ.val := by
  simp

/-- The action map is equivariant for left multiplication on {lean}`G`. -/
theorem actionMap_mul (g g' : G) (γ : BasedMap B X b₀ x) :
    actionMap b₀ x (g * g', γ) = g • actionMap b₀ x (g', γ) := by
  simp [mul_smul]

/-- *The action map is balanced* over the stabilizer $`H` of {lean}`x`:
$`(g h) \cdot \gamma = g \cdot (h \cdot \gamma)`, so it factors through the balanced product
$`G \times_H \operatorname{Map}_*(B, X)`. -/
theorem actionMap_mul_stabilizer (g : G) (h : stabilizer G x) (γ : BasedMap B X b₀ x) :
    actionMap b₀ x (g * h, γ) = actionMap b₀ x (g, h • γ) := by
  simp [mul_smul]

/-- The action map sends $`(g, \gamma)` to a map sending {lean}`b₀` to {lean}`x` exactly when
{lean}`g` lies in the stabilizer of {lean}`x`. -/
theorem actionMap_apply_eq_iff (g : G) (γ : BasedMap B X b₀ x) :
    actionMap b₀ x (g, γ) b₀ = x ↔ g ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, ← mappingSpaceEval_actionMap (g, γ), mappingSpaceEval_apply]

/-- *The fibres of the action map are the orbits of the stabilizer*:
$`g \cdot \gamma = g' \cdot \gamma'` exactly when $`g' = g h` and $`\gamma = h \cdot \gamma'` for
some $`h` in the stabilizer of {lean}`x`. -/
theorem actionMap_eq_actionMap_iff {g g' : G} {γ γ' : BasedMap B X b₀ x} :
    actionMap b₀ x (g, γ) = actionMap b₀ x (g', γ') ↔
      ∃ h : stabilizer G x, g' = g * h ∧ γ = h • γ' := by
  constructor
  · intro hgγ
    have hx : g • x = g' • x := by
      simpa [γ.property, γ'.property] using congrArg (mappingSpaceEval b₀) hgγ
    refine ⟨⟨g⁻¹ * g', mem_stabilizer_iff.2 ?_⟩, by simp, Subtype.ext ?_⟩
    · rw [mul_smul, ← hx, inv_smul_smul]
    · rw [coe_stabilizer_smul, mul_smul, ← actionMap_apply (b₀ := b₀) (x := x) (g', γ'), ← hgγ,
        actionMap_apply, inv_smul_smul]
  · rintro ⟨h, rfl, rfl⟩
    exact (actionMap_mul_stabilizer g h γ').symm

/-- *The image of the action map* consists of the maps sending {lean}`b₀` into the orbit of
{lean}`x`. -/
theorem mem_range_actionMap_iff (f : C(B, X)) :
    f ∈ range (actionMap b₀ x (G := G)) ↔ f b₀ ∈ orbit G x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, by rw [← mappingSpaceEval_apply b₀, mappingSpaceEval_actionMap]⟩
  · rintro ⟨g, hg⟩
    refine ⟨(g, ⟨g⁻¹ • f, ?_⟩), ?_⟩
    · rw [smul_apply, ← hg, inv_smul_smul]
    · simp

end BasedMap

/-! ### Local triviality of evaluation -/

section Trivialization

variable [ContinuousInv G] (b₀ : B) (x : X)

/-- A section {lean}`s` of the orbit map $`g \mapsto g \cdot x`, continuous on an open set
{lean}`U`, defines a local trivialization of evaluation at {lean}`b₀` over {lean}`U` with fibre the
based mapping space: it sends a map $`f` with $`f(b_0) \in U` to
$`(f(b_0), s(f(b_0))^{-1} \cdot f)`, and its inverse sends $`(y, \gamma)` to $`s(y) \cdot \gamma`.
This is {name}`TauCeti.equivariantLocalSectionTrivialization` for evaluation, which is equivariant
by {name}`smul_apply`. -/
def mappingSpaceEvalTrivialization (U : Set X) (hU : IsOpen U) (s : X → G)
    (hs : ContinuousOn s U) (hsec : ∀ y ∈ U, s y • x = y) :
    Bundle.Trivialization (BasedMap B X b₀ x) (mappingSpaceEval (X := X) b₀) :=
  -- The general chart has projection `fun f ↦ f b₀`, so that its fibre is `BasedMap B X b₀ x`;
  -- only the projection fields are restated for `mappingSpaceEval b₀`.
  let e := equivariantLocalSectionTrivialization (fun f : C(B, X) ↦ f b₀)
    (continuous_eval_const b₀) (fun g f ↦ smul_apply f g b₀) x
    ⟨ContinuousMap.const B x, rfl⟩ U hU s hs hsec
  { e with
    source_eq := by rw [e.source_eq]; ext; simp
    proj_toFun := fun f hf ↦ (e.proj_toFun f hf).trans (mappingSpaceEval_apply b₀ f).symm }

variable {b₀ x} {U : Set X} {s : X → G} {hU : IsOpen U} {hs : ContinuousOn s U}
  {hsec : ∀ y ∈ U, s y • x = y}

/-- The base of {name}`mappingSpaceEvalTrivialization` is the domain of the local section. -/
@[simp]
theorem mappingSpaceEvalTrivialization_baseSet :
    (mappingSpaceEvalTrivialization b₀ x U hU s hs hsec).baseSet = U :=
  equivariantLocalSectionTrivialization_baseSet

/-- On the chart source, the fibre coordinate of {name}`mappingSpaceEvalTrivialization` is the
translate $`s(f(b_0))^{-1} \cdot f`. -/
@[simp]
theorem mappingSpaceEvalTrivialization_fiberCoordinate {f : C(B, X)} (hf : f b₀ ∈ U) :
    ((mappingSpaceEvalTrivialization b₀ x U hU s hs hsec f).2 : C(B, X)) = (s (f b₀))⁻¹ • f :=
  equivariantLocalSectionTrivialization_fiberCoordinate hf

/-- The inverse of {name}`mappingSpaceEvalTrivialization` translates a based map by the local
section. -/
@[simp]
theorem mappingSpaceEvalTrivialization_symm_apply (p : X × BasedMap B X b₀ x) :
    (mappingSpaceEvalTrivialization b₀ x U hU s hs hsec).toOpenPartialHomeomorph.symm p =
      s p.1 • p.2.val :=
  equivariantLocalSectionTrivialization_symm_apply p

/-- *In local charts the action map is the action of the stabilizer on the fibre.* If
$`g \cdot x \in U`, the charts of evaluation and of the orbit map determined by the same section
{lean}`s` send $`g \cdot \gamma` and {lean}`g` to $`(g \cdot x, h \cdot \gamma)` and
$`(g \cdot x, h)` with the same $`h` in the stabilizer. -/
theorem mappingSpaceEvalTrivialization_actionMap [ContinuousMul G]
    {hx : Continuous fun g : G ↦ g • x} {g : G} (hg : g • x ∈ U) (γ : BasedMap B X b₀ x) :
    mappingSpaceEvalTrivialization b₀ x U hU s hs hsec (BasedMap.actionMap b₀ x (g, γ)) =
      ((orbitMapTrivialization x hx U hU s hs hsec g).1,
        (orbitMapTrivialization x hx U hU s hs hsec g).2 • γ) := by
  have hsrc : g ∈ (orbitMapTrivialization x hx U hU s hs hsec).source := by
    rw [Bundle.Trivialization.mem_source, orbitMapTrivialization_baseSet]
    exact hg
  have hgγ : BasedMap.actionMap b₀ x (g, γ) b₀ ∈ U := by
    rwa [BasedMap.actionMap_apply, smul_apply, γ.property]
  have hsrc' : BasedMap.actionMap b₀ x (g, γ) ∈
      (mappingSpaceEvalTrivialization b₀ x U hU s hs hsec).source := by
    rwa [Bundle.Trivialization.mem_source, mappingSpaceEvalTrivialization_baseSet,
      mappingSpaceEval_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [(mappingSpaceEvalTrivialization b₀ x U hU s hs hsec).coe_fst hsrc',
      (orbitMapTrivialization x hx U hU s hs hsec).coe_fst hsrc, mappingSpaceEval_actionMap]
  · rw [mappingSpaceEvalTrivialization_fiberCoordinate hgγ, BasedMap.coe_stabilizer_smul,
      orbitMapTrivialization_fiberCoordinate hg]
    simp [γ.property, mul_smul]

variable (b₀ x)

/-- If the orbit map $`g \mapsto g \cdot x` has a continuous local section around every point,
evaluation at {lean}`b₀` is locally trivial with fibre the based mapping space
$`\operatorname{Map}_*(B, X)`. -/
theorem exists_trivialization_mappingSpaceEval
    (h : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x = z) (y : X) :
    ∃ e : Bundle.Trivialization (BasedMap B X b₀ x) (mappingSpaceEval (X := X) b₀),
      y ∈ e.baseSet := by
  obtain ⟨U, hU, hy, s, hs, hsec⟩ := h y
  exact ⟨mappingSpaceEvalTrivialization b₀ x U hU s hs hsec, by
    rwa [mappingSpaceEvalTrivialization_baseSet]⟩

/-- If the orbit map $`g \mapsto g \cdot x` has a continuous local section around every point,
evaluation at {lean}`b₀` is a Hurewicz fibration over a normal paracompact space. -/
theorem isHurewiczFibration_mappingSpaceEval [NormalSpace X] [ParacompactSpace X]
    (h : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x = z) :
    IsHurewiczFibration.{w} (mappingSpaceEval (X := X) b₀) :=
  isHurewiczFibration_of_exists_trivialization
    (exists_trivialization_mappingSpaceEval b₀ x h)

end Trivialization

end ContinuousAction

end General

section Serre

variable {G : Type*} {B X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  [TopologicalSpace X] [MulAction G X] [ContinuousInv G] [ContinuousSMul G X] (b₀ : B)
  (x : X)

/-- If the orbit map $`g \mapsto g \cdot x` has a continuous local section around every point,
evaluation at {lean}`b₀` is a Serre fibration, with fibre the based mapping space over {lean}`x`. -/
theorem mappingSpaceEval_mem_serreFibrations
    (h : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x = z) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom (mappingSpaceEval b₀) :
        _root_.TopCat.of C(B, X) ⟶ _root_.TopCat.of X) :=
  TopCat.mem_serreFibrations_of_exists_trivialization
    (exists_trivialization_mappingSpaceEval b₀ x h)

/-- *The evaluation fibration of a homogeneous space.* If the quotient map $`K \to K / H` has a
continuous local section around every point, evaluation at {lean}`b₀` on
$`\operatorname{Map}(B, K / H)` is a Serre fibration, with fibre over the coset $`eH` the based
mapping space $`\operatorname{Map}_*(B, K / H)`. The stabilizer of $`eH`, which is {lean}`H` by
{name}`MulAction.stabilizer_quotient`, acts on this fibre by
{name}`TauCeti.BasedMap.instMulActionStabilizer`. -/
theorem mappingSpaceEval_mem_serreFibrations_quotient {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (H : Subgroup K)
    (h : ∀ q : K ⧸ H, ∃ U : Set (K ⧸ H), IsOpen U ∧ q ∈ U ∧ ∃ s : K ⧸ H → K,
      ContinuousOn s U ∧ ∀ q' ∈ U, (s q' : K ⧸ H) = q') :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom (mappingSpaceEval b₀) :
        _root_.TopCat.of C(B, K ⧸ H) ⟶ _root_.TopCat.of (K ⧸ H)) := by
  refine mappingSpaceEval_mem_serreFibrations (G := K) b₀ ((1 : K) : K ⧸ H) fun q ↦ ?_
  obtain ⟨U, hU, hq, s, hs, hsec⟩ := h q
  refine ⟨U, hU, hq, s, hs, fun q' hq' ↦ ?_⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  exact hsec q' hq'

end Serre

end TauCeti
