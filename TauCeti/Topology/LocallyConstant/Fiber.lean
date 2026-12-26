/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Sets.Clopens
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibers of a locally constant function as clopen sets

The fibers $`f^{-1}\{a\}` of a locally constant function $`f : X \to \alpha` are clopen
({name}`IsLocallyConstant.isClopen_fiber`). Because these open fibers cover $`X`, a map out of $`X`
is continuous if and only if its restriction to each fiber is continuous
({forward}`IsLocallyConstant.continuous_iff`), and likewise for joint fibers of two locally constant
functions ({forward}`IsLocallyConstant.continuous_iff₂`) and for maps into a sigma space landing in
each corresponding summand ({forward}`IsLocallyConstant.continuous_iff_of_eq_sigmaMk`).

This file also packages the fibers of $`f`, a {name}`LocallyConstant` function from $`X` to
$`\alpha`, as elements of {name (full := TopologicalSpace.Clopens)}`Clopens` $`X`
({forward}`LocallyConstant.fiberClopens`). They are pairwise disjoint
({forward (full := LocallyConstant.pairwise_disjoint_fiberClopens)}`pairwise_disjoint_fiberClopens`),
their underlying open sets {name}`TopologicalSpace.Clopens.toOpens` of
{forward}`LocallyConstant.fiberClopens` $`f` $`a` can index restrictions of sheaves and cover $`X`
({forward (full := LocallyConstant.iSup_toOpens_fiberClopens)}`iSup_toOpens_fiberClopens`), on a
compact space the fibers over the finite range cover $`X`
({forward (full := LocallyConstant.finset_sup_fiberClopens)}`finset_sup_fiberClopens`, and without
compactness for any finite superset of the range via
{forward (full := LocallyConstant.finset_sup_fiberClopens_of_forall_mem)}`finset_sup_fiberClopens_of_forall_mem`),
and their preimages under a continuous map $`g` are the fibers of $`f \circ g`
({forward}`LocallyConstant.comap_toOpens_fiberClopens`,
{forward}`LocallyConstant.preimage_fiberClopens`). For a locally constant function $`f` on an open
$`U` of $`X`, {forward}`LocallyConstant.fiberOpen` $`f` $`y` is the fiber over $`y` as an open
subset of $`X` ({forward}`LocallyConstant.mem_fiberOpen_iff`); these fibers lie in $`U` and cover it
({forward}`LocallyConstant.fiberOpen_le`, {forward}`LocallyConstant.mem_fiberOpen`).

When $`f` takes a constant value $`b_0` off a compact set, its fibers over the other values are
compact open, and {forward}`IsLocallyConstant.fiberCompactOpens` packages them as pairwise disjoint
elements of {name (full := TopologicalSpace.CompactOpens)}`CompactOpens` $`X`. A compact open set
$`K \subseteq X \times Y` whose slice at $`x` is $`\pi(f(x))`, with $`\pi b_0 = \bot`, is then the
union of the rectangles over these fibers
({forward}`IsLocallyConstant.mem_iff_exists_fiberCompactOpens`).

Locally constant functions on two spaces whose images cover $`X` glue to a locally constant function
on $`X` when each pair of fibers is cut out by a common open set
({forward}`LocallyConstant.exists_apply_eq_and_apply_eq_of_fibers`).
-/

public section

open TopologicalSpace

namespace IsLocallyConstant

/-- A map out of {lean}`X` is continuous if and only if its restriction to each fiber of a locally
constant function $`f : X \to \alpha` is continuous. -/
theorem continuous_iff {X α T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f : X → α} (hf : IsLocallyConstant f) {g : X → T} :
    Continuous g ↔ ∀ a : α, Continuous (fun x : {x : X // f x = a} => g x.val) := by
  refine ⟨fun hg _ => hg.comp continuous_subtypeVal, fun hg => ?_⟩
  exact continuous_of_cover_nhds (s := fun a => {x : X | f x = a})
    (fun x => ⟨f x, (hf.isOpen_fiber (f x)).mem_nhds rfl⟩)
    (fun a => continuousOn_iff_continuous_domRestrict.2 (hg a))

/-- A map {lean}`g : X → Σ a, Z a` into a disjoint union that lands in summand $`Z(a)` via $`h(a)`
on each fiber $`\{x \mid f(x) = a\}` of a locally constant function {lean}`f` is continuous if and
only if each $`h(a)` is continuous. -/
theorem continuous_iff_of_eq_sigmaMk {X α : Type*} {Z : α → Type*}
    [TopologicalSpace X] [∀ a, TopologicalSpace (Z a)]
    {f : X → α} (hf : IsLocallyConstant f) {g : X → Σ a, Z a}
    (h : ∀ a, {x : X // f x = a} → Z a)
    (hg : ∀ a (x : {x : X // f x = a}), g x.val = ⟨a, h a x⟩) :
    Continuous g ↔ ∀ a : α, Continuous (h a) := by
  rw [hf.continuous_iff]
  refine forall_congr' fun a ↦ ?_
  rw [(Topology.IsEmbedding.sigmaMk (σ := Z) (i := a)).continuous_iff]
  exact ⟨fun h' ↦ h'.congr (hg a), fun h' ↦ h'.congr fun x ↦ (hg a x).symm⟩

/-- A map out of {lean}`X` is continuous if and only if its restriction to each joint fiber of two
locally constant functions $`f_1 : X \to \alpha` and $`f_2 : X \to \beta` is continuous. -/
theorem continuous_iff₂ {X α β T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f₁ : X → α} {f₂ : X → β} (hf₁ : IsLocallyConstant f₁) (hf₂ : IsLocallyConstant f₂)
    {g : X → T} :
    Continuous g ↔
      ∀ (a : α) (b : β), Continuous (fun x : {x : X // f₁ x = a ∧ f₂ x = b} => g x.val) := by
  rw [(hf₁.prodMk hf₂).continuous_iff, Prod.forall]
  exact forall₂_congr fun a b =>
    ⟨fun h => h.comp ((continuous_subtypeVal (p := fun x => f₁ x = a ∧ f₂ x = b)).subtype_mk
        fun x => Prod.ext x.property.1 x.property.2),
     fun h => h.comp ((continuous_subtypeVal
        (p := fun x => (fun y => (f₁ y, f₂ y)) x = (a, b))).subtype_mk
        fun x => ⟨congrArg Prod.fst x.property, congrArg Prod.snd x.property⟩)⟩

section CompactOpens

variable {X β : Type*} [TopologicalSpace X] {f : X → β} (hf : IsLocallyConstant f) {c : Set X}
  (hc : IsCompact c) {b₀ : β} (hfc : ∀ x ∉ c, f x = b₀)

/-- The fiber of a locally constant function {lean}`f` over a value {lean}`b` other than the value
{lean}`b₀` that {lean}`f` takes off a compact set {lean}`c`, as a compact open set; it is empty for
$`b = b_0`. -/
def fiberCompactOpens (b : β) : CompactOpens X where
  carrier := {x | f x = b ∧ b ≠ b₀}
  isCompact' := hc.of_isClosed_subset ((hf.isClosed_fiber b).inter isClosed_const)
    fun x hx ↦ by_contra fun hxc ↦ hx.2 (hx.1 ▸ hfc x hxc)
  isOpen' := (hf.isOpen_fiber b).inter isOpen_const

@[simp]
theorem mem_fiberCompactOpens {b : β} {x : X} :
    x ∈ hf.fiberCompactOpens hc hfc b ↔ f x = b ∧ b ≠ b₀ :=
  Iff.rfl

@[simp]
theorem coe_fiberCompactOpens {b : β} (hb : b ≠ b₀) :
    (hf.fiberCompactOpens hc hfc b : Set X) = f ⁻¹' {b} := by
  ext x
  simp [hb]

theorem pairwiseDisjoint_fiberCompactOpens (s : Set β) :
    s.PairwiseDisjoint fun b ↦ (hf.fiberCompactOpens hc hfc b : Set X) :=
  fun _ _ _ _ hbb' ↦ Set.disjoint_left.2 fun _ hx hx' ↦
    hbb' (((hf.mem_fiberCompactOpens hc hfc).1 hx).1.symm.trans
      ((hf.mem_fiberCompactOpens hc hfc).1 hx').1)

/-- If a compact open set $`K \subseteq X \times Y` has slice {lean}`π (f x)` at each {lean}`x`,
with {lean}`π b₀ = ⊥`, then {lean}`K` is the union of the rectangles $`F(p) \times \pi(p)`, where
$`F` is {lean}`hf.fiberCompactOpens hc hfc`, over any finite set {lean}`P` of values containing
$`f '' c`.
-/
theorem mem_iff_exists_fiberCompactOpens {Y : Type*} [TopologicalSpace Y]
    (π : β → CompactOpens Y) (hπ : π b₀ = ⊥) {K : CompactOpens (X × Y)}
    (hK : ∀ x y, (x, y) ∈ K ↔ y ∈ π (f x)) {P : Finset β} (hP : ∀ x ∈ c, f x ∈ P) (x : X) (y : Y) :
    (x, y) ∈ K ↔ ∃ p ∈ P, x ∈ hf.fiberCompactOpens hc hfc p ∧ y ∈ π p := by
  rw [hK]
  refine ⟨fun hy ↦ ?_, fun ⟨p, _, hxp, hy⟩ ↦ (hf.mem_fiberCompactOpens hc hfc).1 hxp |>.1 ▸ hy⟩
  have hb : f x ≠ b₀ := fun hb ↦ by
    rw [hb, hπ, ← SetLike.mem_coe, CompactOpens.coe_bot] at hy
    exact Set.notMem_empty y hy
  exact ⟨f x, hP x (by_contra fun hx ↦ hb (hfc x hx)),
    (hf.mem_fiberCompactOpens hc hfc).2 ⟨rfl, hb⟩, hy⟩

end CompactOpens

end IsLocallyConstant

namespace LocallyConstant

variable {X α : Type*} [TopologicalSpace X]

/-- The fiber $`f^{-1}\{a\}` of a locally constant function {lean}`f`, as a clopen subset of
{lean}`X`. -/
def fiberClopens (f : LocallyConstant X α) (a : α) : Clopens X :=
  ⟨f ⁻¹' {a}, f.isLocallyConstant.isClopen_fiber a⟩

@[simp]
theorem mem_fiberClopens {f : LocallyConstant X α} {a : α} {x : X} :
    x ∈ f.fiberClopens a ↔ f x = a :=
  (Iff.rfl)

@[simp]
theorem coe_fiberClopens (f : LocallyConstant X α) (a : α) :
    (f.fiberClopens a : Set X) = f ⁻¹' {a} :=
  (rfl)

/-- A property holds at every point of the fiber of {lean}`f` over {lean}`a` if and only if it holds
at every $`x` with $`f(x) = a`. -/
theorem forall_fiberClopens_iff {f : LocallyConstant X α} {a : α} {P : X → Prop} :
    (∀ x : f.fiberClopens a, P x) ↔ ∀ x, f x = a → P x :=
  ⟨fun h x hx ↦ h ⟨x, mem_fiberClopens.2 hx⟩, fun h x ↦ h x (mem_fiberClopens.1 x.property)⟩

/-- Away from the value taken off the compact set, the compact-open and clopen fibers
have the same underlying set. -/
@[simp]
theorem toClopens_fiberCompactOpens [T2Space X] (f : LocallyConstant X α) {s : Set X}
    (hs : IsCompact s) {a₀ a : α} (hf : ∀ x ∉ s, f x = a₀) (ha : a ≠ a₀) :
    (f.isLocallyConstant.fiberCompactOpens hs hf a).toClopens = f.fiberClopens a :=
  Clopens.ext (by rw [CompactOpens.coe_toClopens, IsLocallyConstant.coe_fiberCompactOpens _ _ _ ha,
    toFun_eq_coe, coe_fiberClopens])

/-- Distinct fibers of a locally constant function are disjoint clopen sets. -/
theorem pairwise_disjoint_fiberClopens (f : LocallyConstant X α) :
    Pairwise (Function.onFun Disjoint f.fiberClopens) := by
  intro a b hab
  dsimp only [Function.onFun]
  rw [← Clopens.coe_disjoint, Set.disjoint_left]
  intro x hxa hxb
  exact hab ((mem_fiberClopens.1 hxa).symm.trans (mem_fiberClopens.1 hxb))

/-- The fibers of a locally constant function, as open sets, cover its domain. -/
theorem iSup_toOpens_fiberClopens (f : LocallyConstant X α) :
    ⨆ a, (f.fiberClopens a).toOpens = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨f x, mem_fiberClopens.2 rfl⟩

/-- If a finite set {lean}`s` contains every value of a locally constant function {lean}`f`, then
the fibers over {lean}`s` cover the domain. -/
theorem finset_sup_fiberClopens_of_forall_mem (f : LocallyConstant X α) {s : Finset α}
    (hs : ∀ x, f x ∈ s) :
    s.sup f.fiberClopens = ⊤ := by
  apply Clopens.ext
  rw [Clopens.coe_finset_sup, Clopens.coe_top]
  exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion₂.2 ⟨f x, hs x, mem_fiberClopens.2 rfl⟩

/-- On a compact space, the fibers over the finite range of a locally constant function cover the
whole space. -/
theorem finset_sup_fiberClopens [CompactSpace X] (f : LocallyConstant X α) :
    f.range_finite.toFinset.sup f.fiberClopens = ⊤ :=
  f.finset_sup_fiberClopens_of_forall_mem fun x ↦ f.range_finite.mem_toFinset.2 ⟨x, rfl⟩

/-- The preimage under a continuous map {lean}`g` of the fiber of {lean}`f` over {lean}`a` is the
fiber of $`f \circ g` over {lean}`a`. -/
theorem comap_toOpens_fiberClopens {Y : Type*} [TopologicalSpace Y] (g : C(Y, X))
    (f : LocallyConstant X α) (a : α) :
    Opens.comap g (f.fiberClopens a).toOpens = ((f.comap g).fiberClopens a).toOpens :=
  Opens.ext (by ext; simp)

/-- The clopen preimage under a continuous map {lean}`g` of the fiber of {lean}`f` over {lean}`a` is
the fiber of $`f \circ g` over {lean}`a`. -/
@[simp]
theorem preimage_fiberClopens {Y : Type*} [TopologicalSpace Y] (g : C(Y, X))
    (f : LocallyConstant X α) (a : α) :
    Clopens.comap g (f.fiberClopens a) = (f.comap g).fiberClopens a :=
  Clopens.ext (by ext; simp)

/-- If the images of $`f_1 : X_1 \to X` and $`f_2 : X_2 \to X` cover {lean}`X`, then locally
constant functions {lean}`x` on {lean}`X₁` and {lean}`y` on {lean}`X₂` glue to a locally constant
function on {lean}`X` provided every fiber pair {forward_lean}`(x ⁻¹' {c}, y ⁻¹' {c})` is the
preimage of a single open set $`W \subseteq X`. -/
theorem exists_apply_eq_and_apply_eq_of_fibers {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ → X} {f₂ : X₂ → X} (hcover : ∀ p : X, p ∈ Set.range f₁ ∨ p ∈ Set.range f₂)
    (x : LocallyConstant X₁ α) (y : LocallyConstant X₂ α)
    (hfiber : ∀ c : α, ∃ W : Set X, IsOpen W ∧ x ⁻¹' {c} = f₁ ⁻¹' W ∧ y ⁻¹' {c} = f₂ ⁻¹' W) :
    ∃ f : LocallyConstant X α, (∀ p : X₁, f (f₁ p) = x p) ∧ ∀ p : X₂, f (f₂ p) = y p := by
  choose W hW_open hWx hWy using hfiber
  have hval : ∀ p : X, ∃ c : α, ∀ k : α, c = k ↔ p ∈ W k := fun p ↦ by
    obtain ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩ := hcover p
    · exact ⟨x p₁, fun k ↦ Set.ext_iff.mp (hWx k) p₁⟩
    · exact ⟨y p₂, fun k ↦ Set.ext_iff.mp (hWy k) p₂⟩
  choose f hf using hval
  have hfiber_eq : ∀ c : α, f ⁻¹' {c} = W c := fun c ↦ Set.ext fun p ↦ hf p c
  have hlc : IsLocallyConstant f :=
    IsLocallyConstant.iff_isOpen_fiber.mpr fun c ↦ by simpa only [hfiber_eq] using hW_open c
  exact ⟨⟨f, hlc⟩, fun p ↦ (hf (f₁ p) (x p)).mpr ((hWx (x p)).subset rfl),
    fun p ↦ (hf (f₂ p) (y p)).mpr ((hWy (y p)).subset rfl)⟩

section Opens

variable {Y : Type*} {U : Opens X}

/-- The fiber over {lean}`y` of a locally constant function {lean}`f` on an open {lean}`U` of
{lean}`X`, as an open subset of {lean}`X`. -/
def fiberOpen (f : LocallyConstant U Y) (y : Y) : Opens X :=
  ⟨Subtype.val '' (f ⁻¹' {y}),
    U.isOpen.isOpenMap_subtypeVal _ (f.isLocallyConstant.isOpen_fiber y)⟩

@[simp]
theorem coe_fiberOpen (f : LocallyConstant U Y) (y : Y) :
    (f.fiberOpen y : Set X) = Subtype.val '' (f ⁻¹' {y}) :=
  (rfl)

@[simp]
theorem mem_fiberOpen_iff {f : LocallyConstant U Y} {y : Y} {x : X} :
    x ∈ f.fiberOpen y ↔ ∃ hx : x ∈ U, f ⟨x, hx⟩ = y := by
  rw [← SetLike.mem_coe, coe_fiberOpen, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨z.property, hz⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- A fiber of a locally constant function on {lean}`U` is contained in {lean}`U`. -/
theorem fiberOpen_le (f : LocallyConstant U Y) (y : Y) : f.fiberOpen y ≤ U :=
  fun _ hx ↦ (mem_fiberOpen_iff.1 hx).1

/-- A point of {lean}`U` lies in the fiber of {lean}`f` over the value of {lean}`f` at that point.
-/
theorem mem_fiberOpen (f : LocallyConstant U Y) {x : X} (hx : x ∈ U) :
    x ∈ f.fiberOpen (f ⟨x, hx⟩) :=
  mem_fiberOpen_iff.2 ⟨hx, rfl⟩

/-- On the fiber of {lean}`f` over {lean}`y`, the function {lean}`f` takes the value {lean}`y`. -/
theorem apply_eq_of_mem_fiberOpen (f : LocallyConstant U Y) {y : Y} {x : X}
    (h : x ∈ f.fiberOpen y) (hx : x ∈ U) : f ⟨x, hx⟩ = y :=
  (mem_fiberOpen_iff.1 h).2

end Opens

end LocallyConstant
