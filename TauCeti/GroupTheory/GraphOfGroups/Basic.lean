/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Subgroup.Ker
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs of groups

A graph of groups $`\mathbb{A}` over a Serre graph $`\Gamma` attaches a group $`A_v` to each vertex
$`v`, a group $`A_e` to each dart $`e` with $`A_{\operatorname{rev}(e)} = A_e`, and to each dart an
injective homomorphism $`\omega_e` from $`A_e` to $`A_{\operatorname{tgt}(e)}`. The other boundary
monomorphism of $`e` is $`\alpha_e := \omega_{\operatorname{rev}(e)}`, into
$`A_{\operatorname{src}(e)}`. Loops and parallel edges are allowed, and no finiteness is assumed.

Graphs of groups are the data from which the fundamental group of a splitting and its Bass–Serre
tree are built. The one-edge examples are
{forward (full := TauCeti.GraphOfGroups.segment)}`GraphOfGroups.segment`, the data of an amalgamated
product $`A *_C B`, and {forward (full := TauCeti.GraphOfGroups.loop)}`GraphOfGroups.loop`, the data
of an HNN extension.

The equality $`A_{\operatorname{rev}(e)} = A_e` is built in by indexing the edge groups by the
geometric edges {name (full := TauCeti.SerreGraph.GeomEdge)}`SerreGraph.GeomEdge` of $`\Gamma`. Only
the monomorphisms {forward (full := TauCeti.GraphOfGroups.ω)}`ω` are data, so
{forward (full := TauCeti.GraphOfGroups.α)}`α` and {forward (full := TauCeti.GraphOfGroups.ω)}`ω`
cannot disagree across reversal: {forward (full := TauCeti.GraphOfGroups.α_rev_apply)}`α_rev_apply`
and {forward (full := TauCeti.GraphOfGroups.ω_rev_apply)}`ω_rev_apply` identify
$`\alpha_{\operatorname{rev}(e)}` with $`\omega_e` and $`\omega_{\operatorname{rev}(e)}` with
$`\alpha_e`. Since $`\operatorname{rev}(\operatorname{rev}(e))` and $`e` are only propositionally
equal, these identifications go through Mathlib's {name}`MulEquiv.cast` along equalities of indices.

## Main definitions

* {forward}`TauCeti.GraphOfGroups`: a graph of groups over a Serre graph.
* {forward}`TauCeti.GraphOfGroups.α`: the boundary monomorphism $`\alpha_e` from $`A_e` to
  $`A_{\operatorname{src}(e)}`.
* {forward}`TauCeti.GraphOfGroups.αArrow`, {forward}`TauCeti.GraphOfGroups.ωArrow`: the boundary
  monomorphisms of a dart $`e : a \longrightarrow b` of the quiver of $`\Gamma`, with values in
  $`A_a` and $`A_b`.
* {forward}`TauCeti.GraphOfGroups.segment`: the graph of groups of an amalgamated product.
* {forward}`TauCeti.GraphOfGroups.coprod`: the segment graph of groups of a free product $`A * B`.
* {forward}`TauCeti.GraphOfGroups.loop`: the graph of groups of an HNN extension.
* {forward}`TauCeti.GraphOfGroups.trivial`: the graph of groups with trivial vertex and edge groups.
* {forward}`TauCeti.GraphOfGroups.restrict`: the restriction of a graph of groups to the subgraph
  spanned by a reversal-closed set of darts, with all vertices of the graph.

## References

* J.-P. Serre, _Trees_, Chapter I, §4.4, Definition 8, and §5.1.
* I. Kapovich, R. Weidmann, A. Myasnikov, _Foldings, graphs of groups and the membership problem_,
  Internat. J. Algebra Comput. 15 (2005), §2, Convention 2.1.
-/

public section

universe u v w x

namespace TauCeti

/-- A graph of groups over a Serre graph {lean}`Γ`: a group $`A_v` for each vertex, a group $`A_e`
for each geometric edge, shared by a dart and its reverse, and for each dart $`e` an injective
homomorphism $`\omega_e` from $`A_e` to $`A_{\operatorname{tgt}(e)}`. -/
structure GraphOfGroups (Γ : SerreGraph.{u, v}) where
  /-- The vertex group $`A_v`. -/
  vertexGroup : Γ.V → Type w
  /-- The group structure on the vertex groups. -/
  [instGroupVertexGroup : ∀ a, Group (vertexGroup a)]
  /-- The edge group of a geometric edge; a dart $`e` has edge group
  $`\operatorname{edgeGroup}(\operatorname{toGeomEdge}_\Gamma(e))`. -/
  edgeGroup : Γ.GeomEdge → Type x
  /-- The group structure on the edge groups. -/
  [instGroupEdgeGroup : ∀ y, Group (edgeGroup y)]
  /-- The boundary monomorphism $`\omega_e` from $`A_e` to $`A_{\operatorname{tgt}(e)}` of a dart.
-/
  ω : ∀ e : Γ.E, edgeGroup (Γ.toGeomEdge e) →* vertexGroup (Γ.tgt e)
  /-- The boundary maps are injective. -/
  ω_injective : ∀ e, Function.Injective (ω e)

namespace GraphOfGroups

attribute [instance] instGroupVertexGroup instGroupEdgeGroup

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- The boundary monomorphism $`\alpha_e` from $`A_e` to $`A_{\operatorname{src}(e)}` of a dart: the
map $`\omega_{\operatorname{rev}(e)}`, read through the identification
$`A_{\operatorname{rev}(e)} = A_e` and
$`\operatorname{tgt}(\operatorname{rev}(e)) = \operatorname{src}(e)`. -/
def α (e : Γ.E) : 𝔸.edgeGroup (Γ.toGeomEdge e) →* 𝔸.vertexGroup (Γ.src e) :=
  ((MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e)).toMonoidHom.comp (𝔸.ω (Γ.rev e))).comp
    (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm).toMonoidHom

theorem α_apply (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    𝔸.α e c = MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e)
      (𝔸.ω (Γ.rev e) (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c)) :=
  (rfl)

theorem α_injective (e : Γ.E) : Function.Injective (𝔸.α e) := by
  intro c c' h
  simpa only [α_apply, EmbeddingLike.apply_eq_iff_eq, (𝔸.ω_injective _).eq_iff] using h

/-- The map {name}`α` of a reversed dart is {name}`ω` of the dart:
$`\alpha_{\operatorname{rev}(e)} = \omega_e`. -/
@[simp] theorem α_rev_apply (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e))) :
    𝔸.α (Γ.rev e) c = 𝔸.ω e (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c) := by
  -- `α (rev e)` is defined through `ω (rev (rev e))`; transport along `rev (rev e) = e`.
  have key : ∀ f (_ : f = e) (d : 𝔸.edgeGroup (Γ.toGeomEdge f))
      (d' : 𝔸.edgeGroup (Γ.toGeomEdge e)), d ≍ d' → 𝔸.ω f d ≍ 𝔸.ω e d' := by
    rintro f rfl d d' h
    rw [eq_of_heq h]
  rw [α_apply]
  apply eq_of_heq
  simp only [MulEquiv.cast_apply]
  exact (cast_heq _ _).trans
    (key _ (Γ.rev_rev e) _ _ ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- The map {name}`ω` of a reversed dart is {name}`α` of the dart:
$`\omega_{\operatorname{rev}(e)} = \alpha_e`. -/
@[simp] theorem ω_rev_apply (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e))) :
    𝔸.ω (Γ.rev e) c = MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e).symm
      (𝔸.α e (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c)) := by
  simp only [α_apply, MulEquiv.cast_apply, cast_cast, cast_eq]

/-- {name}`α` of a dart {lean}`e'` equal to the reverse of {lean}`e` is {name}`ω` of {lean}`e`, read
through the identifications of the edge groups and of the vertex groups. -/
theorem cast_α_eq_ω {e e' : Γ.E} (he : e' = Γ.rev e) (h₁ : Γ.src e' = Γ.tgt e)
    (h₂ : Γ.toGeomEdge e = Γ.toGeomEdge e') (d : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := 𝔸.vertexGroup) h₁ (𝔸.α e' (MulEquiv.cast (M := 𝔸.edgeGroup) h₂ d)) =
      𝔸.ω e d := by
  subst he
  rw [α_rev_apply]
  simp only [MulEquiv.cast_apply, cast_cast, cast_eq]
  -- What remains is a transport from `A_{o(e⁻¹)}` to `A_{t(e)}`, the same group by definition.
  rfl

/-- {name}`ω` of a dart {lean}`e'` equal to the reverse of {lean}`e` is {name}`α` of {lean}`e`, read
through the identifications of the edge groups and of the vertex groups. -/
theorem cast_ω_eq_α {e e' : Γ.E} (he : e' = Γ.rev e) (h₁ : Γ.tgt e' = Γ.src e)
    (h₂ : Γ.toGeomEdge e = Γ.toGeomEdge e') (d : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := 𝔸.vertexGroup) h₁ (𝔸.ω e' (MulEquiv.cast (M := 𝔸.edgeGroup) h₂ d)) =
      𝔸.α e d := by
  subst he
  rw [ω_rev_apply]
  simp only [MulEquiv.cast_apply, cast_cast, cast_eq]

/-- {name}`α` commutes with transport along an equality of darts $`e = e'`, read through the
identifications of the edge groups and of the vertex groups at the sources. -/
theorem cast_α {e e' : Γ.E} (h : e = e') (d : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) h (𝔸.α e d) =
      𝔸.α e' (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge h) d) := by
  subst h
  simp only [MulEquiv.cast_apply, cast_eq]

section Arrow

variable {a b : Γ.V}

/-- The boundary monomorphism $`\alpha_e` from $`A_e` to $`A_a` of a dart $`e : a \longrightarrow b`
of the quiver of {lean}`Γ`: the map {name}`α` of the underlying dart, read in $`A_a` through
$`\operatorname{src}(e) = a`. -/
def αArrow (e : a ⟶ b) : 𝔸.edgeGroup (Γ.toGeomEdge e.val) →* 𝔸.vertexGroup a :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.property.1).toMonoidHom.comp (𝔸.α e.val)

/-- The boundary monomorphism $`\omega_e` from $`A_e` to $`A_b` of a dart $`e : a \longrightarrow b`
of the quiver of {lean}`Γ`: the map {name}`ω` of the underlying dart, read in $`A_b` through
$`\operatorname{tgt}(e) = b`. -/
def ωArrow (e : a ⟶ b) : 𝔸.edgeGroup (Γ.toGeomEdge e.val) →* 𝔸.vertexGroup b :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.property.2).toMonoidHom.comp (𝔸.ω e.val)

theorem αArrow_apply (e : a ⟶ b) (c : 𝔸.edgeGroup (Γ.toGeomEdge e.val)) :
    𝔸.αArrow e c = MulEquiv.cast (M := 𝔸.vertexGroup) e.property.1 (𝔸.α e.val c) :=
  (rfl)

theorem ωArrow_apply (e : a ⟶ b) (c : 𝔸.edgeGroup (Γ.toGeomEdge e.val)) :
    𝔸.ωArrow e c = MulEquiv.cast (M := 𝔸.vertexGroup) e.property.2 (𝔸.ω e.val c) :=
  (rfl)

@[simp] theorem αArrow_mk (e : Γ.E) : 𝔸.αArrow (⟨e, rfl, rfl⟩ : Γ.src e ⟶ Γ.tgt e) = 𝔸.α e :=
  (rfl)

@[simp] theorem ωArrow_mk (e : Γ.E) : 𝔸.ωArrow (⟨e, rfl, rfl⟩ : Γ.src e ⟶ Γ.tgt e) = 𝔸.ω e :=
  (rfl)

theorem αArrow_injective (e : a ⟶ b) : Function.Injective (𝔸.αArrow e) :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.property.1).injective.comp (𝔸.α_injective e.val)

theorem ωArrow_injective (e : a ⟶ b) : Function.Injective (𝔸.ωArrow e) :=
  (MulEquiv.cast (M := 𝔸.vertexGroup) e.property.2).injective.comp (𝔸.ω_injective e.val)

/-- The map {name}`α` of an arrow {lean}`e'` whose dart is the reverse of the dart of {lean}`e` is
$`\omega_e`. -/
private theorem αArrow_eq_ωArrow_of_val_eq_rev (e' : b ⟶ a) (e : a ⟶ b) (h : e'.val = Γ.rev e.val)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e'.val)) :
    𝔸.αArrow e' c =
      𝔸.ωArrow e (MulEquiv.cast (M := 𝔸.edgeGroup) (by rw [h, Γ.toGeomEdge_rev]) c) := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨f, h₁, h₂⟩ := e'
  obtain rfl : f = Γ.rev e := h
  rw [αArrow_apply, ωArrow_mk, α_rev_apply]
  -- Only the cast along `h₁ : src (rev e) = tgt e` is left. It is the identity because `tgt e`
  -- is defined as `src (rev e)` (`SerreGraph.tgt` is exposed for this); the statement of
  -- `α_rev_apply` relies on the same definitional equality.
  rfl

/-- The map {name}`α` of a reversed dart is {name}`ω` of the dart. -/
theorem αArrow_reverse_apply (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge (Quiver.reverse e).val)) :
    𝔸.αArrow (Quiver.reverse e) c =
      𝔸.ωArrow e (MulEquiv.cast (M := 𝔸.edgeGroup) (by simp) c) :=
  𝔸.αArrow_eq_ωArrow_of_val_eq_rev _ e (Γ.reverse_val e) c

/-- The map {name}`ω` of a reversed dart is {name}`α` of the dart. -/
theorem ωArrow_reverse_apply (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge (Quiver.reverse e).val)) :
    𝔸.ωArrow (Quiver.reverse e) c =
      𝔸.αArrow e (MulEquiv.cast (M := 𝔸.edgeGroup) (by simp) c) := by
  rw [𝔸.αArrow_eq_ωArrow_of_val_eq_rev e (Quiver.reverse e) (by simp)]
  simp only [MulEquiv.cast_apply, cast_cast, cast_eq]

/-- An edge group element {lean}`c` of a dart {lean}`e`, read as an element $`c'` of the edge group
of $`\operatorname{rev}(e)`: $`\alpha_{\operatorname{rev}(e)}(c') = \omega_e(c)` and
$`\omega_{\operatorname{rev}(e)}(c') = \alpha_e(c)`. -/
theorem exists_αArrow_reverse_eq_and_ωArrow_reverse_eq (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e.val)) :
    ∃ c' : 𝔸.edgeGroup (Γ.toGeomEdge (Quiver.reverse e).val),
      𝔸.αArrow (Quiver.reverse e) c' = 𝔸.ωArrow e c ∧
        𝔸.ωArrow (Quiver.reverse e) c' = 𝔸.αArrow e c :=
  ⟨(MulEquiv.cast (M := 𝔸.edgeGroup) (by simp)).symm c, by
    rw [αArrow_reverse_apply, MulEquiv.apply_symm_apply], by
    rw [ωArrow_reverse_apply, MulEquiv.apply_symm_apply]⟩

@[simp] theorem range_αArrow_reverse (e : a ⟶ b) :
    (𝔸.αArrow (Quiver.reverse e)).range = (𝔸.ωArrow e).range := by
  ext g
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, (𝔸.αArrow_reverse_apply e c).symm.trans hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨c', hc', -⟩ := 𝔸.exists_αArrow_reverse_eq_and_ωArrow_reverse_eq e c
  exact ⟨c', hc'.trans hc⟩

@[simp] theorem range_ωArrow_reverse (e : a ⟶ b) :
    (𝔸.ωArrow (Quiver.reverse e)).range = (𝔸.αArrow e).range := by
  rw [← 𝔸.range_αArrow_reverse, Quiver.reverse_reverse]

@[simp] theorem range_αArrow_dart (e : Γ.E) : (𝔸.αArrow (Γ.dart e)).range = (𝔸.α e).range := by
  rw [Γ.dart_def, αArrow_mk]

@[simp] theorem range_ωArrow_dart (e : Γ.E) : (𝔸.ωArrow (Γ.dart e)).range = (𝔸.ω e).range := by
  rw [Γ.dart_def, ωArrow_mk]

/-- At a vertex where a dart {lean}`e'` is followed by its reverse {lean}`e`, the image of
$`\omega_{e'}` is the image of $`\alpha_e`. -/
theorem range_ωArrow_eq_range_αArrow {c : Γ.V} (e' : a ⟶ b) (e : b ⟶ c) (h : e'.val = Γ.rev e.val) :
    (𝔸.ωArrow e').range = (𝔸.αArrow e).range := by
  obtain rfl := Γ.src_eq_tgt_of_val_eq_rev h
  obtain rfl := Γ.eq_reverse_of_val_eq_rev h
  exact 𝔸.range_ωArrow_reverse e

/-- A dart with trivial edge group has trivial {name}`α`-image. -/
@[simp] theorem range_α_eq_bot_of_subsingleton (e : Γ.E)
    [Subsingleton (𝔸.edgeGroup (Γ.toGeomEdge e))] : (𝔸.α e).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim _ _)

/-- A dart with trivial edge group has trivial {name}`ω`-image. -/
@[simp] theorem range_ω_eq_bot_of_subsingleton (e : Γ.E)
    [Subsingleton (𝔸.edgeGroup (Γ.toGeomEdge e))] : (𝔸.ω e).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim _ _)

/-- An arrow with trivial edge group has trivial {name}`αArrow`-image. -/
@[simp] theorem range_αArrow_eq_bot_of_subsingleton (e : a ⟶ b)
    [Subsingleton (𝔸.edgeGroup (Γ.toGeomEdge e.val))] : (𝔸.αArrow e).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim _ _)

/-- An arrow with trivial edge group has trivial {name}`ωArrow`-image. -/
@[simp] theorem range_ωArrow_eq_bot_of_subsingleton (e : a ⟶ b)
    [Subsingleton (𝔸.edgeGroup (Γ.toGeomEdge e.val))] : (𝔸.ωArrow e).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim _ _)

end Arrow

/-- The graph of groups of an amalgamated product $`A *_C B`: the segment with vertex groups
{lean}`A` at {name}`false` and {lean}`B` at {name}`true`, edge group {lean}`C`, and monomorphisms
{lean}`f : C →* A` and {lean}`g : C →* B`. The dart {name}`false`, from the vertex of {lean}`A` to
the vertex of {lean}`B`, has $`\alpha = f` and $`\omega = g`. -/
@[expose] def segment {A B : Type w} {C : Type x} [instA : Group A] [instB : Group B] [Group C]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    GraphOfGroups.{0, 0, w, x} SerreGraph.segment where
  vertexGroup b := cond b B A
  instGroupVertexGroup b := Bool.rec (motive := fun b => Group (cond b B A)) instA instB b
  edgeGroup _ := C
  ω
    | false => g
    | true => f
  ω_injective
    | false => hg
    | true => hf

section segment

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C] (f : C →* A) (g : C →* B)
  (hf : Function.Injective f) (hg : Function.Injective g)

@[simp] theorem segment_ω_false : (segment f g hf hg).ω false = g := (rfl)

@[simp] theorem segment_ω_true : (segment f g hf hg).ω true = f := (rfl)

-- `α false = α (rev true)`; the cast in `α_rev_apply` is along the constant family `C`.
@[simp] theorem segment_α_false : (segment f g hf hg).α false = f :=
  MonoidHom.ext fun c => (segment f g hf hg).α_rev_apply true c

@[simp] theorem segment_α_true : (segment f g hf hg).α true = g :=
  MonoidHom.ext fun c => (segment f g hf hg).α_rev_apply false c

instance [Subsingleton C] (y : SerreGraph.segment.GeomEdge) :
    Subsingleton ((segment f g hf hg).edgeGroup y) :=
  inferInstanceAs (Subsingleton C)

end segment

/-- The one-edge graph of groups of a free product $`A * B`: the segment with vertex groups
{lean}`A` at {name}`false` and {lean}`B` at {name}`true` and trivial edge group {name}`PUnit`. -/
abbrev coprod (A B : Type w) [Group A] [Group B] :
    GraphOfGroups.{0, 0, w, 0} SerreGraph.segment :=
  segment (1 : PUnit →* A) (1 : PUnit →* B) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _)

/-- The graph of groups of an HNN extension: one vertex with group {lean}`G`, one loop with edge
group {lean}`C`, and monomorphisms {lean}`f` and {lean}`g` from {lean}`C` to {lean}`G`. The dart
{lean}`((), true)` has $`\alpha = f` and $`\omega = g`. -/
@[expose] def loop {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    GraphOfGroups.{0, 0, w, x} (SerreGraph.rose Unit) where
  vertexGroup _ := G
  edgeGroup _ := C
  ω
    | (_, true) => g
    | (_, false) => f
  ω_injective
    | (_, true) => hg
    | (_, false) => hf

section loop

variable {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G)
  (hf : Function.Injective f) (hg : Function.Injective g)

@[simp] theorem loop_ω_true : (loop f g hf hg).ω ((), true) = g := (rfl)

@[simp] theorem loop_ω_false : (loop f g hf hg).ω ((), false) = f := (rfl)

-- As for `segment_α_false`, `α ((), true) = α (rev ((), false))`.
@[simp] theorem loop_α_true : (loop f g hf hg).α ((), true) = f :=
  MonoidHom.ext fun c => (loop f g hf hg).α_rev_apply ((), false) c

@[simp] theorem loop_α_false : (loop f g hf hg).α ((), false) = g :=
  MonoidHom.ext fun c => (loop f g hf hg).α_rev_apply ((), true) c

instance [Subsingleton C] (y : (SerreGraph.rose Unit).GeomEdge) :
    Subsingleton ((loop f g hf hg).edgeGroup y) :=
  inferInstanceAs (Subsingleton C)

end loop

/-- The graph of groups on {lean}`Γ` all of whose vertex and edge groups are trivial. -/
def trivial (Γ : SerreGraph.{u, v}) : GraphOfGroups.{u, v, 0, 0} Γ where
  vertexGroup _ := PUnit
  edgeGroup _ := PUnit
  ω _ := 1
  ω_injective _ := Function.injective_of_subsingleton _

instance (a : Γ.V) : Subsingleton ((trivial Γ).vertexGroup a) :=
  inferInstanceAs (Subsingleton PUnit)

instance (y : Γ.GeomEdge) : Subsingleton ((trivial Γ).edgeGroup y) :=
  inferInstanceAs (Subsingleton PUnit)

section restrict

variable (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S)

/-- The restriction of a graph of groups {lean}`𝔸` over {lean}`Γ` to the subgraph
{lean}`Γ.restrict S hS`, which has all vertices of {lean}`Γ` and the darts of a reversal-closed set
{lean}`S`: the vertex groups are those of {lean}`𝔸`, and a dart of {lean}`S` keeps its edge group
and its boundary monomorphism $`\omega_e`. The body is exposed and unfolds at instance transparency,
so that an element of a vertex group of {lean}`𝔸` is accepted as an element of the corresponding
vertex group of the restriction by rewriting and simplification. -/
@[expose, instance_reducible] def restrict : GraphOfGroups.{u, v, w, x} (Γ.restrict S hS) where
  vertexGroup := 𝔸.vertexGroup
  edgeGroup y := 𝔸.edgeGroup
    (SerreGraph.GeomEdge.lift (Γ.restrict S hS) (fun e : S => Γ.toGeomEdge e.val)
      (fun e => Γ.toGeomEdge_rev e.val) y)
  ω e := (𝔸.ω e.val).comp
    (MulEquiv.cast (M := 𝔸.edgeGroup) (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e)).toMonoidHom
  ω_injective e := (𝔸.ω_injective e.val).comp (MulEquiv.injective _)

/-- The boundary monomorphism $`\omega_e` of a dart of the restriction is $`\omega_e` of {lean}`𝔸`,
read through the identification of the edge groups. -/
@[simp] theorem restrict_ω_apply (e : (Γ.restrict S hS).E)
    (c : (𝔸.restrict S hS).edgeGroup ((Γ.restrict S hS).toGeomEdge e)) :
    (𝔸.restrict S hS).ω e c =
      𝔸.ω e.val (MulEquiv.cast (M := 𝔸.edgeGroup) (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e) c)
          :=
  (rfl)

/-- The boundary monomorphism $`\alpha_e` of a dart of the restriction is $`\alpha_e` of {lean}`𝔸`,
read through the identification of the edge groups. -/
@[simp] theorem restrict_α_apply (e : (Γ.restrict S hS).E)
    (c : (𝔸.restrict S hS).edgeGroup ((Γ.restrict S hS).toGeomEdge e)) :
    (𝔸.restrict S hS).α e c =
      𝔸.α e.val (MulEquiv.cast (M := 𝔸.edgeGroup)
        (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e) c) := by
  rw [α_apply, α_apply, restrict_ω_apply]
  simp only [MulEquiv.cast_apply, cast_cast]
  -- The cast into the vertex group of the restriction is `cast` by `MulEquiv.cast_apply`, and the
  -- two transports of `c` agree by proof irrelevance.
  rfl

end restrict

end GraphOfGroups

end TauCeti
