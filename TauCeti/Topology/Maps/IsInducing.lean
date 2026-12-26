/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Sets.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading neighbourhoods, limits and inverses through an inducing restriction

If the restriction of a map $`f` to a set $`K` is inducing, then at every point $`x \in K` the
within-neighbourhood filter $`\mathcal{N}[K] x` is the pullback
$`\operatorname{comap}(f, \mathcal{N}(f(x))) \sqcap \mathcal{P}(K)`
({forward}`Topology.IsInducing.nhdsWithin_eq_comap_inf_principal_of_domRestrict`), generalizing
{name (scope := "Mathlib.Topology.OpenPartialHomeomorph.Basic")}`OpenPartialHomeomorph.nhds_eq_comap_inf_principal`
to arbitrary subsets without openness. Hence within-neighbourhoods of $`x \in K`
({forward}`Topology.IsInducing.mem_nhdsWithin_iff_of_domRestrict`,
{forward}`Topology.IsInducing.exists_mem_nhds_inter_preimage_subset`) and convergence to
$`\mathcal{N}[K] x` or $`\mathcal{N} x` for families eventually in $`K`
({forward}`Topology.IsInducing.tendsto_nhdsWithin_iff_of_domRestrict`,
{forward}`Topology.IsInducing.tendsto_nhds_iff_of_domRestrict`,
{forward}`Topology.IsInducing.tendsto_nhds_of_tendsto_comp`) can be read through $`f`. So can limits
of maps: let the values at each point of a set $`\Omega` of maps $`x(i)` eventually lie in $`K`
along a nontrivial filter. A limit $`g`, continuous on $`\Omega` and with values in $`f '' K` on
$`\Omega`, of the maps $`f \circ x i` pointwise on $`\Omega` is $`f \circ y` on $`\Omega` for a map
$`y` continuous on $`\Omega`, and the $`x(i)` converge to $`y` pointwise on $`\Omega`
({forward}`Topology.IsInducing.exists_tendsto_of_tendsto_comp`). If $`f '' K` is closed, the limit
$`g` takes values in it automatically. This is how a limit in a manifold without a metric is
constructed from a limit measured through an embedding into a normed space.

If the restriction {name}`Set.domRestrict` of $`f` to $`s` is inducing, then
{name}`Function.invFunOn` applied to $`f` and $`s`, a right inverse of $`f` on $`f '' s` that
selects a preimage in $`s`, is continuous on $`f '' s`
({forward}`Topology.IsInducing.continuousOn_invFunOn`). If moreover $`f` is injective on $`s`, then
the inverse of the partial equivalence {name}`Set.InjOn.toPartialEquiv` applied to $`f` and $`s` is
continuous on its target $`f '' s`
({forward}`Topology.IsInducing.continuousOn_toPartialEquiv_symm`), so $`f` maps $`s`
homeomorphically onto $`f '' s`.

A continuous injection on a compact set with values in a Hausdorff space restricts to a closed
embedding, so all of this applies to it; see
{module -checked}`TauCeti.Topology.Compactness.Compact`.

An inducing map $`f : X \to Y` with closed range extends an open $`V` of $`X` to the open
$`f(V) \cup (\operatorname{range} f)^c` of $`Y` ({forward}`Topology.IsInducing.extendOpens`), whose
preimage under $`f` is $`V` ({forward}`Topology.IsInducing.preimage_extendOpens`).
-/

public section

open Filter Function Set Topology

namespace Topology.IsInducing

variable {X : Type*} [TopologicalSpace X]

/-- If {lean}`f` restricts to a topologically inducing map on {lean}`s`, then at every $`x \in s`
the within-neighbourhood filter $`\mathcal{N}[s] x` is the pullback along {lean}`f` of
{lean}`𝓝 (f x)` restricted to {lean}`s`. -/
theorem nhdsWithin_eq_comap_inf_principal_of_domRestrict {Y : Type*} [TopologicalSpace Y]
    {s : Set X} {f : X → Y} (hf : IsInducing (s.domRestrict f)) {x : X} (hx : x ∈ s) :
    𝓝[s] x = comap f (𝓝 (f x)) ⊓ 𝓟 s := by
  rw [nhdsWithin_eq_map_subtypeVal hx, hf.nhds_eq_comap, domRestrict_eq, Function.comp_apply,
    ← comap_comap, map_comap_setCoe_val]

/-- If {lean}`f` restricts to a topologically inducing map on {lean}`s`, then at $`x \in s` the
within-neighbourhoods $`W \in \mathcal{N}[s] x` are precisely the sets containing
$`\{y \in s \mid f(y) \in V\}` for some $`V \in \mathcal{N}(f(x))`. -/
theorem mem_nhdsWithin_iff_of_domRestrict {Y : Type*} [TopologicalSpace Y] {s : Set X}
    {f : X → Y} (hf : IsInducing (s.domRestrict f)) {x : X} (hx : x ∈ s) {W : Set X} :
    W ∈ 𝓝[s] x ↔ ∃ V ∈ 𝓝 (f x), ∀ y ∈ s, f y ∈ V → y ∈ W := by
  rw [hf.nhdsWithin_eq_comap_inf_principal_of_domRestrict hx, mem_inf_principal, mem_comap]
  exact ⟨fun ⟨V, hV, hVW⟩ ↦ ⟨V, hV, fun _ hys hfy ↦ hVW hfy hys⟩,
    fun ⟨V, hV, hVW⟩ ↦ ⟨V, hV, fun _ hfy hys ↦ hVW _ hys hfy⟩⟩

/-- If {lean}`f` restricts to a topologically inducing map on {lean}`s`, then convergence to
$`\mathcal{N}[s] x` at $`x \in s` is equivalent to convergence of $`f \circ g` to {lean}`𝓝 (f x)`
together with eventual membership in {lean}`s`. -/
theorem tendsto_nhdsWithin_iff_of_domRestrict {Y ι : Type*} [TopologicalSpace Y] {s : Set X}
    {f : X → Y} {g : ι → X} {l : Filter ι} (hf : IsInducing (s.domRestrict f)) {x : X}
    (hx : x ∈ s) :
    Tendsto g l (𝓝[s] x) ↔ Tendsto (f ∘ g) l (𝓝 (f x)) ∧ ∀ᶠ i in l, g i ∈ s := by
  rw [hf.nhdsWithin_eq_comap_inf_principal_of_domRestrict hx, tendsto_inf, tendsto_comap_iff,
    tendsto_principal]

/-- If {lean}`f` restricts to a topologically inducing map on {lean}`s`, $`x \in s`, and {lean}`g`
eventually takes values in {lean}`s`, then {lean}`g` tends to {lean}`x` if and only if $`f \circ g`
tends to {lean}`f x`. -/
theorem tendsto_nhds_iff_of_domRestrict {Y ι : Type*} [TopologicalSpace Y] {s : Set X}
    {f : X → Y} {g : ι → X} {l : Filter ι} (hf : IsInducing (s.domRestrict f)) {x : X}
    (hx : x ∈ s) (hg : ∀ᶠ i in l, g i ∈ s) :
    Tendsto g l (𝓝 x) ↔ Tendsto (f ∘ g) l (𝓝 (f x)) :=
  (and_iff_left hg).symm.trans <| tendsto_nhdsWithin_iff.symm.trans <|
    (hf.tendsto_nhdsWithin_iff_of_domRestrict hx).trans (and_iff_left hg)

/-- *Neighbourhoods in a set are read through a map inducing its topology.* Let the restriction of
{lean}`f` to a set {lean}`K` be inducing. For $`x \in K` and a neighbourhood {lean}`s` of {lean}`x`
within {lean}`K`, there is a neighbourhood $`t` of {lean}`f x` such that every point of {lean}`K`
that {lean}`f` maps into $`t` lies in {lean}`s`. -/
theorem exists_mem_nhds_inter_preimage_subset {Y : Type*} [TopologicalSpace Y] {K : Set X}
    {f : X → Y} (hf : IsInducing (K.domRestrict f)) {x : X} (hx : x ∈ K) {s : Set X}
    (hs : s ∈ 𝓝[K] x) : ∃ t ∈ 𝓝 (f x), K ∩ f ⁻¹' t ⊆ s :=
  ((hf.mem_nhdsWithin_iff_of_domRestrict hx).1 hs).imp fun _ ⟨ht, hts⟩ ↦
    ⟨ht, fun _ ⟨hpK, hpt⟩ ↦ hts _ hpK hpt⟩

/-- *Convergence in a set is read through a map inducing its topology.* Let the restriction of
{lean}`f` to a set {lean}`K` be inducing, and let {lean}`g` eventually take values in {lean}`K`. If
$`f \circ g` tends to {lean}`f x` for some $`x \in K`, then {lean}`g` tends to {lean}`x`. -/
theorem tendsto_nhds_of_tendsto_comp {Y ι : Type*} [TopologicalSpace Y] {K : Set X}
    {f : X → Y} (hf : IsInducing (K.domRestrict f)) {l : Filter ι} {g : ι → X}
    (hg : ∀ᶠ i in l, g i ∈ K) {x : X} (hx : x ∈ K) (h : Tendsto (f ∘ g) l (𝓝 (f x))) :
    Tendsto g l (𝓝 x) :=
  (hf.tendsto_nhds_iff_of_domRestrict hx hg).2 h

/-- *Limits read back through a map inducing the topology of a set.* Let the restriction of
{lean}`f` to a set {lean}`K` be inducing, and let $`x(i)` be maps from a space {lean}`T` whose
values at each point of a set $`\Omega \subseteq T` eventually lie in {lean}`K` along a nontrivial
filter {lean}`l`. If the maps $`f \circ x i` converge along {lean}`l` pointwise on {lean}`Ω` to a
map {lean}`g` continuous on {lean}`Ω` with values in $`f '' K` on {lean}`Ω`, then $`g = f \circ y`
on {lean}`Ω` for a map $`y` that is continuous on {lean}`Ω` and maps {lean}`Ω` into {lean}`K`, and
the $`x(i)` converge along {lean}`l` pointwise on {lean}`Ω` to $`y`. -/
theorem exists_tendsto_of_tendsto_comp {Y : Type*} [TopologicalSpace Y] {K : Set X}
    {f : X → Y} (hf : IsInducing (K.domRestrict f)) {T : Type*} [TopologicalSpace T] {Ω : Set T}
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → T → X} (hxK : ∀ t ∈ Ω, ∀ᶠ i in l, x i t ∈ K)
    {g : T → Y} (hg : ContinuousOn g Ω) (hgK : MapsTo g Ω (f '' K))
    (hlim : ∀ t ∈ Ω, Tendsto (fun i ↦ f (x i t)) l (𝓝 (g t))) :
    ∃ y : T → X, ContinuousOn y Ω ∧ MapsTo y Ω K ∧ EqOn (f ∘ y) g Ω ∧
      ∀ t ∈ Ω, Tendsto (fun i ↦ x i t) l (𝓝 (y t)) := by
  -- Lift `g` to `K` on `Ω`, and extend the lift to `T` by one of the maps `x i`.
  choose z hzK hfz using fun t : Ω ↦ hgK t.property
  obtain ⟨i⟩ := l.nonempty_of_neBot
  set y := Function.extend ((↑) : Ω → T) z (x i)
  have hy (t : T) (ht : t ∈ Ω) : y t ∈ K ∧ f (y t) = g t := by
    rw [show y t = z ⟨t, ht⟩ from Subtype.val_injective.extend_apply z (x i) ⟨t, ht⟩]
    exact ⟨hzK _, hfz _⟩
  -- Both the continuity of `y` and the convergence to it are read in `K` through `f`.
  refine ⟨y, fun t ht ↦ hf.tendsto_nhds_of_tendsto_comp
      (eventually_nhdsWithin_of_forall fun t' ht' ↦ (hy t' ht').1) (hy t ht).1 ?_,
    fun t ht ↦ (hy t ht).1, fun t ht ↦ (hy t ht).2,
    fun t ht ↦ hf.tendsto_nhds_of_tendsto_comp (hxK t ht) (hy t ht).1 ?_⟩
  · rw [(hy t ht).2]
    exact tendsto_nhdsWithin_congr (fun t' ht' ↦ (hy t' ht').2.symm) (hg t ht)
  · rw [(hy t ht).2]
    exact hlim t ht

/-- If the restriction of {lean}`f` to {lean}`s` is inducing, then {lean}`invFunOn f s`, a right
inverse of {lean}`f` on $`f '' s` that selects a preimage in {lean}`s`, is continuous on $`f '' s`.
Injectivity of {lean}`f` on {lean}`s` is not needed: $`f(\operatorname{invFunOn}(f, s, y)) = y` for
$`y \in f '' s`, and a map into {lean}`s` is continuous as soon as its composite with
{lean}`s.domRestrict f` is. -/
theorem continuousOn_invFunOn {Y : Type*} [TopologicalSpace Y] [Nonempty X] {f : X → Y}
    {s : Set X} (hf : IsInducing (s.domRestrict f)) : ContinuousOn (invFunOn f s) (f '' s) := by
  let g : f '' s → s := fun y ↦ ⟨invFunOn f s y, invFunOn_mem y.property⟩
  have hg : Continuous g :=
    hf.continuous_iff.2 (continuous_subtypeVal.congr fun y ↦ (invFunOn_eq y.property).symm)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtypeVal.comp hg)

/-- If the restriction of {lean}`f` to {lean}`s` is inducing and {lean}`f` is injective on
{lean}`s`, then the inverse of the partial equivalence {lean}`hinj.toPartialEquiv f s` is continuous
on its target $`f '' s`. -/
theorem continuousOn_toPartialEquiv_symm {Y : Type*} [TopologicalSpace Y] [Nonempty X]
    {f : X → Y} {s : Set X} (hf : IsInducing (s.domRestrict f)) (hinj : InjOn f s) :
    ContinuousOn (hinj.toPartialEquiv f s).symm (hinj.toPartialEquiv f s).target := by
  rw [InjOn.toPartialEquiv, BijOn.toPartialEquiv_symm_apply, BijOn.toPartialEquiv_target]
  exact hf.continuousOn_invFunOn

section ExtendOpens

open TopologicalSpace

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y}

/-- The preimage of the closure of an image point under an inducing map is the closure
of the original point. -/
theorem preimage_closure_singleton (hf : IsInducing f) (x : X) :
    f ⁻¹' closure {f x} = closure {x} := by
  simpa only [Set.image_singleton] using (hf.closure_eq_preimage_closure_image {x}).symm

/-- For an inducing map {lean}`f` with closed range, the open
$`f(V) \cup (\operatorname{range} f)^c` of {lean}`Y` extending an open {lean}`V` of {lean}`X`. Its
preimage under {lean}`f` is {lean}`V` ({forward}`Topology.IsInducing.preimage_extendOpens`). -/
def extendOpens (hf : IsInducing f) (hr : IsClosed (Set.range f))
    (V : Opens X) : Opens Y :=
  ⟨f '' V ∪ (Set.range f)ᶜ, by
    obtain ⟨O, hO, hOV⟩ := hf.isOpen_iff.1 V.isOpen
    -- `f (f⁻¹ O) ∪ (range f)ᶜ = (O ∩ range f) ∪ (range f)ᶜ = O ∪ (range f)ᶜ`
    rw [← hOV, Set.image_preimage_eq_inter_range, Set.inter_union_distrib_right,
      Set.union_compl_self, Set.inter_univ]
    exact hO.union hr.isOpen_compl⟩

/-- The extension of {lean}`V` is the set $`f(V) \cup (\operatorname{range} f)^c`. -/
theorem coe_extendOpens (hf : IsInducing f)
    (hr : IsClosed (Set.range f)) (V : Opens X) :
    (hf.extendOpens hr V : Set Y) = f '' V ∪ (Set.range f)ᶜ := (rfl)

/-- A point lies in the extension of {lean}`V` exactly when it is the image of a point of {lean}`V`
or lies outside the range of {lean}`f`. -/
@[simp]
theorem mem_extendOpens (hf : IsInducing f)
    (hr : IsClosed (Set.range f)) {V : Opens X} {y : Y} :
    y ∈ hf.extendOpens hr V ↔ y ∈ f '' V ∨ y ∉ Set.range f := Iff.rfl

/-- The preimage of the extension of an open {lean}`V` is {lean}`V`. -/
@[simp]
theorem preimage_extendOpens (hf : IsInducing f)
    (hr : IsClosed (Set.range f)) (V : Opens X) : f ⁻¹' hf.extendOpens hr V = V := by
  obtain ⟨O, -, hOV⟩ := hf.isOpen_iff.1 V.isOpen
  rw [hf.coe_extendOpens hr, ← hOV]
  simp [Set.preimage_image_preimage]

end ExtendOpens

end Topology.IsInducing
