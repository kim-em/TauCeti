/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Topology.VectorBundle.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed complementary families of subspaces have locally constant rank

Let $`V` be a real or complex vector bundle with finite-dimensional model fibre $`F` over a space
$`B`, and let $`P(x)` be a subspace of the fibre over each point $`x` of a set
$`\Lambda \subseteq B`. Write
$`\{P\} = \{v \in \operatorname{TotalSpace}(F, V) \mid \operatorname{proj}(v) \in \Lambda,\ v \in P(\operatorname{proj}(v))\}`
for the union of the $`P(x)` in the total space ({forward}`TauCeti.subspaceFamilySet`).

* If $`\{P\}` is closed and $`P x \cap Q = 0` for a subspace $`Q` of the fibre $`V(x)`, then near
  $`x`, $`\dim P y + \dim Q \le \dim F` for every $`y \in \Lambda`
  ({forward}`TauCeti.eventually_finrank_add_finrank_le_of_isClosed`): $`\dim P` is upper
  semicontinuous relative to a complement at $`x`.
* If $`\{P\}` and $`\{Q\}` are both closed and $`P(y)`, $`Q(y)` are complementary at every
  $`y \in \Lambda`, then $`y \mapsto \dim P y` is locally constant on $`\Lambda`
  ({forward}`TauCeti.eventually_finrank_eq_of_isClosed_of_isCompl`), and so is $`y \mapsto \dim Q y`
  by symmetry.

The proof works in a local trivialization $`\varphi_y : V y \simeq L F` at $`x`. The image $`W` of
$`Q` meets its unit sphere $`K` in a compact set; no point $`(x, w)` with $`w \in K` comes from
$`\{P\}`, and since $`\{P\}` is closed, the tube lemma
({name}`IsCompact.eventually_forall_of_forall_eventually`) gives a neighbourhood of $`x` over which
$`\varphi_y(P y)` misses $`K`, hence meets $`W` only in $`0`.

This gives the local constancy of the dimensions of the stable and unstable subspaces of a
hyperbolic set.

## References

* A. Katok, B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_ (1995),
  §6.4.
-/

public section

open Bundle Filter Set Module
open scoped Topology

namespace TauCeti

section

variable {𝕜 B : Type*} (F : Type*) {V : B → Type*} [Semiring 𝕜] [∀ b, AddCommMonoid (V b)]
  [∀ b, Module 𝕜 (V b)] {Λ : Set B}

/-- The union in the total space of a family of subspaces of the fibres over the points of
{lean}`Λ`. -/
def subspaceFamilySet (P : ∀ x : Λ, Submodule 𝕜 (V x)) : Set (TotalSpace F V) :=
  {v | ∃ hx : v.proj ∈ Λ, v.snd ∈ P ⟨v.proj, hx⟩}

variable {F} in
@[simp]
theorem mem_subspaceFamilySet {P : ∀ x : Λ, Submodule 𝕜 (V x)} {v : TotalSpace F V} :
    v ∈ subspaceFamilySet F P ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ P ⟨v.proj, hx⟩ :=
  Iff.rfl

end

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {V : B → Type*} [∀ b, AddCommGroup (V b)]
  [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {Λ : Set B}

/-- *Upper semicontinuity of the rank against a complement.* If the union of the subspaces $`P(y)`
is closed in the total space and $`P x \cap Q = 0` for a subspace {lean}`Q` of the fibre at
{lean}`x`, then $`\dim P y + \dim Q \le \dim F` for every $`y \in \Lambda` near {lean}`x`. -/
theorem eventually_finrank_add_finrank_le_of_isClosed {P : ∀ x : Λ, Submodule 𝕜 (V x)}
    (hP : IsClosed (subspaceFamilySet F P)) (x : Λ) {Q : Submodule 𝕜 (V x)}
    (hPQ : Disjoint (P x) Q) :
    ∀ᶠ y in 𝓝 (x : B), ∀ hy : y ∈ Λ, finrank 𝕜 (P ⟨y, hy⟩) + finrank 𝕜 Q ≤ finrank 𝕜 F := by
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  set e := trivializationAt F V (x : B)
  have hxe : (x : B) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set φx := e.continuousLinearEquivAt 𝕜 (x : B) hxe
  set W : Submodule 𝕜 F := Q.map (φx : V x →ₗ[𝕜] F)
  set K : Set F := (W : Set F) ∩ Metric.sphere 0 1
  have hK : IsCompact K :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
  set g : B × F → TotalSpace F V := fun z ↦ TotalSpace.mk' F z.1 (e.symm z.1 z.2)
  -- no point `(x, w)` with `w ∈ K` comes from the `P`-family, which is closed
  have hgood : ∀ w ∈ K, ∀ᶠ z : B × F in 𝓝 ((x : B), w),
      z.1 ∈ e.baseSet ∧ g z ∉ subspaceFamilySet F P := by
    rintro w ⟨hwW, hw1⟩
    have hopen : IsOpen (e.baseSet ×ˢ (univ : Set F)) := e.open_baseSet.prod isOpen_univ
    have hmem : ((x : B), w) ∈ e.baseSet ×ˢ (univ : Set F) := ⟨hxe, trivial⟩
    have hcont : ContinuousAt g ((x : B), w) :=
      (e.continuousOn_symm.continuousAt (hopen.mem_nhds hmem))
    refine (hopen.mem_nhds hmem |> eventually_of_mem <| fun z hz ↦ hz.1).and
      (hcont.preimage_mem_nhds (hP.isOpen_compl.mem_nhds ?_))
    rintro ⟨hx', hPx⟩
    obtain ⟨q, hq, rfl⟩ := hwW
    have hsymm : e.symm (x : B) (φx q) = q := e.symm_apply_apply_mk hxe q
    have hq0 : q = 0 := by
      refine (Submodule.disjoint_def.1 hPQ) q ?_ hq
      simpa [g, hsymm] using hPx
    simp [hq0] at hw1
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun y w ↦ y ∈ e.baseSet ∧ g (y, w) ∉ subspaceFamilySet F P) hgood,
    e.open_baseSet.mem_nhds hxe] with y hy hye hyΛ
  set φy := e.continuousLinearEquivAt 𝕜 y hye
  -- `φ_y(P y)` meets `W` only in `0`
  have hdisj : Disjoint ((P ⟨y, hyΛ⟩).map (φy : V y →ₗ[𝕜] F)) W := by
    refine Submodule.disjoint_def.2 fun u hu huW ↦ ?_
    by_contra hu0
    obtain ⟨p, hp, rfl⟩ := hu
    set c : 𝕜 := (‖φy p‖⁻¹ : 𝕜)
    have hwK : c • φy p ∈ K := ⟨W.smul_mem _ huW, by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hu0⟩
    refine (hy _ hwK).2 ⟨hyΛ, ?_⟩
    have : e.symm y (c • φy p) = c • p := by
      rw [show c • φy p = φy (c • p) by simp]
      exact e.symm_apply_apply_mk hye _
    simpa [g, this] using (P ⟨y, hyΛ⟩).smul_mem c hp
  have h := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  rwa [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq] at h

/-- *Locally constant rank.* If the unions of two families of subspaces $`P(y)` and $`Q(y)` are
closed in the total space and $`P(y)`, $`Q(y)` are complementary at every $`y \in \Lambda`, then
$`\dim(P, y)` is constant for $`y \in \Lambda` near each point of {lean}`Λ`. -/
theorem eventually_finrank_eq_of_isClosed_of_isCompl {P Q : ∀ x : Λ, Submodule 𝕜 (V x)}
    (hP : IsClosed (subspaceFamilySet F P)) (hQ : IsClosed (subspaceFamilySet F Q))
    (hPQ : ∀ x, IsCompl (P x) (Q x)) (x : Λ) :
    ∀ᶠ y in 𝓝 (x : B), ∀ hy : y ∈ Λ, finrank 𝕜 (P ⟨y, hy⟩) = finrank 𝕜 (P x) := by
  filter_upwards [eventually_finrank_add_finrank_le_of_isClosed hP x (hPQ x).disjoint,
    eventually_finrank_add_finrank_le_of_isClosed hQ x (hPQ x).symm.disjoint] with y h₁ h₂ hy
  have a₁ : finrank 𝕜 (P ⟨y, hy⟩) + finrank 𝕜 (Q ⟨y, hy⟩) = finrank 𝕜 F :=
    finrank_add_finrank_eq_of_isCompl F (hPQ ⟨y, hy⟩)
  have a₂ : finrank 𝕜 (P x) + finrank 𝕜 (Q x) = finrank 𝕜 F :=
    finrank_add_finrank_eq_of_isCompl F (hPQ x)
  have a₃ : finrank 𝕜 (P ⟨y, hy⟩) + finrank 𝕜 (Q x) ≤ finrank 𝕜 F := h₁ hy
  have a₄ : finrank 𝕜 (Q ⟨y, hy⟩) + finrank 𝕜 (P x) ≤ finrank 𝕜 F := h₂ hy
  linarith

end TauCeti
