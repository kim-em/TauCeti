/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Mathlib.Algebra.Group.Subgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The wild cutoff of a crossed cocycle

Let a group $`\Gamma` map to a group $`Q` by a group homomorphism $`\eta \colon \Gamma \to Q`, let
$`Q` act on a group $`H` by a group homomorphism $`\beta \colon Q \to \operatorname{MulAut}(H)` (see
{name}`MulAut`), and let $`c` be a crossed cocycle for $`\beta \circ \eta`, with lift
$`\gamma \mapsto (c(\gamma), \eta(\gamma))`, a group homomorphism from $`\Gamma` to
$`H \rtimes_\beta Q`. For a subgroup $`P` of $`\Gamma`, the *wild cutoff* of $`c` in $`P` is the
intersection of $`P` with the kernel of this lift: the elements of $`P` at which both $`c` and
$`\eta` are trivial.

For a Langlands parameter $`c` of a Weil group $`\Gamma = W_E`, with $`P` its wild inertia subgroup,
the wild cutoff is the subgroup of wild inertia on which the parameter is trivial. It lies in
$`P \sqcap \ker \eta`, kills $`c`, and contains every subgroup of $`P \sqcap \ker \eta` killing
$`c`, so it is the largest such subgroup ({forward}`TauCeti.CrossedCocycle.le_wildCutoff_iff`). It
is normal when $`P` is, and it lies in the kernel of the action $`\beta \circ \eta`
({forward}`TauCeti.CrossedCocycle.wildCutoff_le_ker`), so both the action and the cocycle are
trivial on it. Unlike the identity fibre $`\{\gamma \mid c(\gamma) = 1\}` of the cocycle alone, it
is unchanged by gauge ({forward}`TauCeti.CrossedCocycle.wildCutoff_smul`), so it depends only on the
gauge class. It is compatible with pulling back along a homomorphism
({forward}`TauCeti.CrossedCocycle.comap_wildCutoff`).

Both conditions in its definition matter. For $`\Gamma = Q`, $`\eta` the identity and the unit
cocycle, the cutoff is $`P \sqcap \ker \eta = \bot`, even for the trivial action: replacing
$`\ker \eta` by the kernel of the action would be wrong. For trivial $`Q` and a cocycle injective on
$`P`, the cutoff is again $`\bot`, so it is not $`P \sqcap \ker \eta` either.

When $`H` is $`T_1`, $`c` is continuous on $`P` with finite image there, $`\eta` is continuous on
$`P` and $`Q` is discrete, the wild cutoff is open in $`P`
({forward}`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf`). Conversely, for compact $`P` in a
topological group, a cutoff open in $`P` is the open kernel of the lift restricted to $`P`, which
therefore has finite range, so $`c` has finite image on $`P`
({forward}`TauCeti.CrossedCocycle.finite_image_of_isOpen_wildCutoff_subgroupOf`, from
{name}`MonoidHom.finite_range_of_isOpen_ker`). Thus, for $`T_1` $`H` and discrete $`Q`, when the
parameter and $`\eta` are continuous on compact wild inertia, the wild cutoff is open in wild
inertia exactly when the parameter has finite image there
({forward}`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff`). The analogous criterion for
continuous homomorphisms from compact groups to $`T_1` spaces is
{name}`MonoidHom.isOpen_ker_iff_finite_range`.

## Main definitions

* {forward}`TauCeti.CrossedCocycle.wildCutoff`: the wild cutoff
  $`P \sqcap \ker (\gamma \mapsto (c \gamma, \eta \gamma))`.

## Main results

* {forward}`TauCeti.CrossedCocycle.mem_wildCutoff`: $`\gamma` lies in the wild cutoff exactly when
  $`\gamma \in P`, $`c \gamma = 1` and $`\eta \gamma = 1`.
* {forward}`TauCeti.CrossedCocycle.le_wildCutoff_iff`: the wild cutoff is the largest subgroup of
  $`P \sqcap \ker \eta` on which $`c` is trivial.
* {forward}`TauCeti.CrossedCocycle.wildCutoff_smul`: the wild cutoff is gauge invariant.
* {forward}`TauCeti.CrossedCocycle.comap_wildCutoff`: the wild cutoff of a pulled-back cocycle in a
  pulled-back subgroup is the pullback of the wild cutoff.
* {forward}`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf`: for $`T_1` $`H`, discrete $`Q` and
  continuous $`\eta`, the wild cutoff of a continuous cocycle with finite image on $`P` is open in
  $`P`.
* {forward}`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff`: for compact $`P`, $`T_1` $`H`,
  discrete $`Q` and continuous $`\eta`, the wild cutoff of a continuous cocycle is open in $`P`
  exactly when the cocycle has finite image on $`P`.

## References

* L. Fargues, P. Scholze, _Geometrization of the local Langlands correspondence_, Remark VIII.1.2
  and the proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, _Moduli of Langlands parameters_, §1.2 and §2.1.
-/

public section

namespace TauCeti

namespace CrossedCocycle

open SemidirectProduct

variable {Γ H Q : Type*} [Group Γ] [Group H] [Group Q] {β : Q →* MulAut H} {η : Γ →* Q}

/-- The *wild cutoff* of a crossed cocycle {lean}`c` for $`\beta \circ \eta` in a subgroup
{lean}`P`: the intersection of {lean}`P` with the kernel of the lift
$`\gamma \mapsto (c \gamma, \eta \gamma)` of {lean}`η`, that is, the elements of {lean}`P` at which
both {lean}`c` and {lean}`η` are trivial ({forward}`TauCeti.CrossedCocycle.mem_wildCutoff`). -/
def wildCutoff (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) : Subgroup Γ :=
  P ⊓ c.toSemidirectHom.ker

variable {c : CrossedCocycle (β.comp η)} {P P' : Subgroup Γ} {γ : Γ}

theorem wildCutoff_def (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) :
    c.wildCutoff P = P ⊓ c.toSemidirectHom.ker :=
  (rfl)

@[simp]
theorem mem_wildCutoff : γ ∈ c.wildCutoff P ↔ γ ∈ P ∧ c γ = 1 ∧ η γ = 1 := by
  simp [wildCutoff_def, SemidirectProduct.ext_iff]

/-- The wild cutoff lies in $`P \sqcap \ker \eta`. -/
theorem wildCutoff_le : c.wildCutoff P ≤ P ⊓ η.ker :=
  fun _ hγ ↦ ⟨(mem_wildCutoff.mp hγ).1, (mem_wildCutoff.mp hγ).2.2⟩

theorem wildCutoff_le_left : c.wildCutoff P ≤ P :=
  inf_le_left

/-- The wild cutoff lies in the kernel of the action $`\beta \circ \eta`. -/
theorem wildCutoff_le_ker : c.wildCutoff P ≤ (β.comp η).ker :=
  fun _ hγ ↦ by simp [(mem_wildCutoff.mp hγ).2.2]

/-- A crossed cocycle is trivial on its wild cutoff. -/
theorem apply_eq_one_of_mem_wildCutoff (hγ : γ ∈ c.wildCutoff P) : c γ = 1 :=
  (mem_wildCutoff.mp hγ).2.1

/-- The wild cutoff is the largest subgroup of $`P \sqcap \ker \eta` on which {lean}`c` is trivial.
-/
theorem le_wildCutoff_iff {U : Subgroup Γ} :
    U ≤ c.wildCutoff P ↔ U ≤ P ⊓ η.ker ∧ ∀ γ ∈ U, c γ = 1 := by
  refine ⟨fun h ↦ ⟨h.trans wildCutoff_le, fun _ hγ ↦ apply_eq_one_of_mem_wildCutoff (h hγ)⟩,
    fun ⟨hU, hc⟩ γ hγ ↦ mem_wildCutoff.mpr ⟨(hU hγ).1, hc γ hγ, (hU hγ).2⟩⟩

/-- The wild cutoff in a normal subgroup is normal. -/
instance [P.Normal] : (c.wildCutoff P).Normal :=
  inferInstanceAs (P ⊓ c.toSemidirectHom.ker).Normal

theorem wildCutoff_mono (h : P ≤ P') : c.wildCutoff P ≤ c.wildCutoff P' :=
  inf_le_inf_right _ h

/-- The wild cutoff of the unit cocycle is $`P \sqcap \ker \eta`. -/
@[simp]
theorem wildCutoff_one : (1 : CrossedCocycle (β.comp η)).wildCutoff P = P ⊓ η.ker := by
  ext
  simp

/-- The wild cutoff is unchanged by gauge. -/
@[simp]
theorem wildCutoff_smul (h : H) (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) :
    (h • c).wildCutoff P = c.wildCutoff P := by
  ext γ
  simp only [mem_wildCutoff, smul_apply, MonoidHom.comp_apply]
  -- Where `η γ = 1` the action is trivial, so gauge conjugates `c γ` by `h`.
  constructor <;> rintro ⟨hγ, hc, hη⟩ <;> simp_all

/-- Pulling back along {lean}`f : Δ →* Γ`: if {lean}`c'` is the crossed cocycle $`c \circ f` for the
pulled-back action, then its wild cutoff in {lean}`P.comap f` is the pullback of the wild cutoff of
{lean}`c` in {lean}`P`. -/
theorem comap_wildCutoff {Δ : Type*} [Group Δ] (f : Δ →* Γ)
    {c' : CrossedCocycle (β.comp (η.comp f))} (hc' : ∀ δ, c' δ = c (f δ)) :
    (c.wildCutoff P).comap f = c'.wildCutoff (P.comap f) := by
  ext
  simp [hc']

section Topology

variable [TopologicalSpace Γ]

/-- If {lean}`c` is continuous on {lean}`P` with finite image there, with values in the $`T_1` group
{lean}`H`, and {lean}`η` is continuous on {lean}`P` with values in the discrete group {lean}`Q`,
then the wild cutoff of {lean}`c` is open in {lean}`P`. -/
theorem isOpen_wildCutoff_subgroupOf [TopologicalSpace H] [T1Space H] [TopologicalSpace Q]
    [DiscreteTopology Q] (hc : ContinuousOn c P) (hfin : (c '' P).Finite)
    (hη : ContinuousOn η P) : IsOpen ((c.wildCutoff P).subgroupOf P : Set P) := by
  -- The restriction of `c` to `P` is continuous with finite range, hence locally constant.
  have hc₁ : IsOpen {p : P | c p = 1} :=
    (IsLocallyConstant.of_continuous_of_finite_range hc.domRestrict
      (by rwa [Set.range_domRestrict])).isOpen_fiber 1
  have hη₁ : IsOpen {p : P | η p = 1} := hη.domRestrict.isOpen_preimage {1} (isOpen_discrete _)
  have hcut : ((c.wildCutoff P).subgroupOf P : Set P) = {p : P | c p = 1} ∩ {p : P | η p = 1} := by
    ext p
    simp [Subgroup.mem_subgroupOf]
  rw [hcut]
  exact hc₁.inter hη₁

/-- If {lean}`P` is compact and the wild cutoff of {lean}`c` is open in {lean}`P`, then {lean}`c`
has finite image on {lean}`P`: the wild cutoff in {lean}`P` is the kernel of the lift
$`\gamma \mapsto (c \gamma, \eta \gamma)` restricted to {lean}`P`, so that restriction has finite
range. -/
theorem finite_image_of_isOpen_wildCutoff_subgroupOf [IsTopologicalGroup Γ]
    (hP : IsCompact (P : Set Γ)) (h : IsOpen ((c.wildCutoff P).subgroupOf P : Set P)) :
    (c '' P).Finite := by
  have := isCompact_iff_compactSpace.mp hP
  have hker : (c.toSemidirectHom.comp P.subtype).ker = (c.wildCutoff P).subgroupOf P := by
    ext p
    simp [Subgroup.mem_subgroupOf, SemidirectProduct.ext_iff]
  have hfin := (c.toSemidirectHom.comp P.subtype).finite_range_of_isOpen_ker (hker ▸ h)
  refine (hfin.image SemidirectProduct.left).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, by simp⟩

/-- For compact {lean}`P` in a topological group, a cocycle continuous on {lean}`P` with values in
the $`T_1` group {lean}`H`, and {lean}`η` continuous on {lean}`P` with values in the discrete group
{lean}`Q`, the wild cutoff of {lean}`c` is open in {lean}`P` exactly when {lean}`c` has finite image
on {lean}`P`. -/
theorem isOpen_wildCutoff_subgroupOf_iff [IsTopologicalGroup Γ] [TopologicalSpace H] [T1Space H]
    [TopologicalSpace Q] [DiscreteTopology Q] (hP : IsCompact (P : Set Γ)) (hc : ContinuousOn c P)
    (hη : ContinuousOn η P) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) ↔ (c '' P).Finite :=
  ⟨finite_image_of_isOpen_wildCutoff_subgroupOf hP,
    fun hfin ↦ isOpen_wildCutoff_subgroupOf hc hfin hη⟩

end Topology

end CrossedCocycle

end TauCeti
