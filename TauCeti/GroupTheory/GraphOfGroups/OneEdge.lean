/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.GroupTheory.GraphOfGroups.SpanningTree
public import TauCeti.GroupTheory.PushoutI.TrivialBase
public import Mathlib.GroupTheory.HNNExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# One-edge graphs of groups: amalgamated products and HNN extensions

A graph of groups with a single geometric edge is either a segment or a loop, and its
fundamental group is Mathlib's amalgamated product or HNN extension respectively.

* For the segment {name (full := TauCeti.GraphOfGroups.segment)}`GraphOfGroups.segment` of $`f`,
  $`g` and the injectivity proofs hf and hg with vertex groups $`A`, $`B`, edge group $`C` and
  monomorphisms $`f` from $`C` to $`A`, $`g` from $`C` to $`B`, the group $`\pi_1(\mathbb{A}, T)`
  relative to any nonempty set $`T` of darts (for instance the maximal tree, which is the whole
  segment) is the amalgamated product $`A *_C B`, Mathlib's {name}`Monoid.PushoutI` indexed by the
  two vertices. The isomorphism is the identity on $`A` and on $`B` and kills both darts. When the
  edge group $`C` is trivial this is the free product $`A * B`, Mathlib's {name}`Monoid.Coprod` of
  $`A` and $`B`.
* For the loop {name (full := TauCeti.GraphOfGroups.loop)}`GraphOfGroups.loop` of $`f`, $`g` and the
  injectivity proofs hf and hg with vertex group $`G`, edge group $`C` and monomorphisms $`f, g`
  from $`C` to $`G`, the group $`\pi_1(\mathbb{A}, \emptyset)` relative to the empty maximal tree is
  the HNN extension
  $`\operatorname{HNNExtension}(G, \operatorname{range}(f), \operatorname{range}(g), \varphi)` with
  $`\varphi(f(c)) = g(c)`. The isomorphism is the identity on $`G` and sends the dart
  {lean}`((), true)`, whose boundary maps are $`\alpha = f` and $`\omega = g`, to $`t^{-1}`:
  Mathlib's relation $`t f(c) t^{-1} = g(c)` is the relation $`e g(c) e^{-1} = f(c)` of the dart
  {forward_lean}`e = ((), true)`, read for $`e = t^{-1}`. Every HNN extension
  $`\operatorname{HNNExtension}(G, A, B, \varphi)` along an isomorphism $`\varphi : A \simeq_{*} B`
  of subgroups arises in this way, from the loop with edge group $`A` and edge maps the inclusion of
  $`A` and $`a \mapsto \varphi a`.

The same holds for the group $`\pi_1(\mathbb{A}, a)` of closed $`\mathbb{A}`-paths: reading the
letters of a closed path identifies it with $`\pi_1(\mathbb{A}, T)` for a maximal tree $`T`
({forward_lean (ns := TauCeti.GraphOfGroups.π₁Tree)}`π₁Equiv`), so
$`\pi_1(\operatorname{segment}, a)` is $`A *_C B` at either vertex $`a` and
$`\pi_1(\operatorname{loop}, ())` is the HNN extension. Along these isomorphisms the vertex group at
the base vertex maps to its factor, or to the base group, by the identity; for the segment so does
the vertex group at the other end, conjugated into $`\pi_1(\mathbb{A}, a)` along the dart, and for
the loop the closed path along the dart {lean}`((), false)` maps to the stable letter $`t`.

These comparisons transport the normal form theorems of {name}`Monoid.PushoutI` and
{name}`HNNExtension` to one-edge graphs of groups; in particular the vertex groups of a one-edge
graph of groups embed in its fundamental group.

## Main definitions

* {forward}`TauCeti.GraphOfGroups.segmentMaps`: the monomorphisms of the segment as the
  vertex-indexed family amalgamated by {name}`Monoid.PushoutI`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivPushoutI`:
  $`\pi_1(\operatorname{segment}, T) \simeq_{*} A *_C B` for nonempty $`T`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivCoprod`:
  $`\pi_1(\operatorname{segment}, T) \simeq_{*} A * B` for nonempty $`T` and trivial edge group.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivHNNExtension`:
  $`\pi_1(\operatorname{loop}, \emptyset) \simeq_{*} \operatorname{HNNExtension}(G, \operatorname{range}(f), \operatorname{range}(g), \varphi)`,
  along the isomorphism $`\varphi` = {name}`MonoidHom.rangeEquivRange` of $`f` and $`g`, from
  $`\operatorname{range}(f)` to $`\operatorname{range}(g)`, $`f c \mapsto g c`.
* {forward}`TauCeti.GraphOfGroups.π₁.equivPushoutI`,
  {forward}`TauCeti.GraphOfGroups.π₁.equivHNNExtension`: the same isomorphisms for the groups
  $`\pi_1(\operatorname{segment}, a)` and $`\pi_1(\operatorname{loop}, ())` of closed paths.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivHNNExtensionOfMulEquiv`:
  $`\pi_1(\operatorname{loop}, \emptyset) \simeq_{*} \operatorname{HNNExtension}(G, A, B, \varphi)`
  for the loop with edge maps the inclusion of $`A` and $`a \mapsto \varphi a`.

## Main results

* {forward}`TauCeti.GraphOfGroups.π₁Tree.of_injective_segment` and
  {forward}`TauCeti.GraphOfGroups.π₁Tree.of_injective_loop`: the vertex groups of a one-edge graph
  of groups embed in its fundamental group.

## References

* J.-P. Serre, _Trees_, Chapter I, §1.1 and §5.1.
* V. Guirardel, G. Levitt, _JSJ decompositions of groups_, Astérisque 395 (2017), §1.1.
-/

public section

universe w x

namespace TauCeti

namespace GraphOfGroups

/-! ### The segment: amalgamated products -/

section segment

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C] (f : C →* A) (g : C →* B)
  (hf : Function.Injective f) (hg : Function.Injective g)

/-- The monomorphisms {lean}`f : C →* A` and {lean}`g : C →* B` of the segment, as the family of
maps into its vertex groups, indexed by its two vertices, that {name}`Monoid.PushoutI` amalgamates.
-/
def segmentMaps : ∀ b : SerreGraph.segment.V, C →* (segment f g hf hg).vertexGroup b
  | false => f
  | true => g

@[simp] theorem segmentMaps_false : segmentMaps f g hf hg false = f := (rfl)

@[simp] theorem segmentMaps_true : segmentMaps f g hf hg true = g := (rfl)

theorem segmentMaps_injective (b : SerreGraph.segment.V) :
    Function.Injective (segmentMaps f g hf hg b) := by
  cases b
  · exact hf
  · exact hg

/-- The boundary map $`\alpha_e` of a dart {lean}`e` of the segment is the edge map into the vertex
group at the source of {lean}`e`. -/
theorem segment_α_eq_segmentMaps (e : SerreGraph.segment.E) :
    (segment f g hf hg).α e = segmentMaps f g hf hg (SerreGraph.segment.src e) := by
  cases e
  · exact segment_α_false f g hf hg
  · exact segment_α_true f g hf hg

/-- The boundary map of the dart leaving the vertex {lean}`b` of the segment is the edge map into
the vertex group at {lean}`b`. -/
@[simp] theorem αArrow_segmentArrow (b : SerreGraph.segment.V) :
    (segment f g hf hg).αArrow (SerreGraph.segmentArrow b) = segmentMaps f g hf hg b := by
  -- `segmentArrow b` is the arrow `⟨b, rfl, rfl⟩` of the dart `b`, the argument of `αArrow_mk`.
  have h : SerreGraph.segmentArrow b = ⟨b, rfl, rfl⟩ := Subtype.ext (SerreGraph.segmentArrow_val b)
  rw [h]
  exact ((segment f g hf hg).αArrow_mk b).trans (segment_α_eq_segmentMaps f g hf hg b)

/-- The group structures of the vertex groups of the segment at Boolean indices. The vertex type of
the segment is only definitionally {name}`Bool`, so instance search does not find the group
structures of the family at an index of type {name}`Bool`, as the API of {name}`Monoid.PushoutI`
over {name}`Bool` (for instance its Dehn twists) requires. -/
instance (b : Bool) : Group ((segment f g hf hg).vertexGroup b) :=
  (segment f g hf hg).instGroupVertexGroup b

namespace π₁Tree

variable {f g hf hg} {T : Set SerreGraph.segment.E}

/-- The defining relation $`e \omega_e(c) = \alpha_e(c) e` of the dart {name}`false` of the segment,
which runs from the vertex {name}`false` to the vertex {name}`true`. -/
private theorem edge_false_mul_of_true (c : C) :
    edge T false * of (𝔸 := segment f g hf hg) T true (g c) =
      of (𝔸 := segment f g hf hg) T false (f c) * edge T false := by
  have h := edge_mul_of_ω (𝔸 := segment f g hf hg) (T := T) false c
  rwa [segment_ω_false, segment_α_false] at h

/-- In $`\pi_1(\operatorname{segment}, T)` with {lean}`T` nonempty, both darts are trivial: one of
them lies in {lean}`T`, and the other is its inverse. -/
@[simp] theorem edge_segment_eq_one (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    (edge T e : π₁Tree (segment f g hf hg) T) = 1 := by
  obtain ⟨e', he'⟩ := hT
  obtain rfl | rfl : e = e' ∨ e = SerreGraph.segment.rev e' := by
    cases e <;> cases e' <;> first | exact .inl rfl | exact .inr rfl
  · exact edge_eq_one he'
  · rw [edge_rev, edge_eq_one he', inv_one]

/-- In $`\pi_1(\operatorname{segment}, T)` with {lean}`T` nonempty, the two images of the edge group
agree: the dart {name}`false` is trivial, so its relation $`e g(c) e^{-1} = f(c)` becomes
$`g(c) = f(c)`. -/
@[simp] theorem of_true_eq_of_false (hT : T.Nonempty) (c : C) :
    of (𝔸 := segment f g hf hg) T true (g c) = of (𝔸 := segment f g hf hg) T false (f c) := by
  have h := edge_false_mul_of_true (f := f) (hf := hf) (hg := hg) (T := T) c
  rwa [edge_segment_eq_one hT false, one_mul, mul_one] at h

variable (f g hf hg) in
/-- The fundamental group of the segment, relative to a nonempty set {lean}`T` of darts, is the
amalgamated product $`A *_C B` of its vertex groups over the edge group, Mathlib's
{name}`Monoid.PushoutI` of {lean}`segmentMaps f g hf hg`. The vertex groups map by the identity and
both darts map to $`1`. The hypothesis on {lean}`T` is needed: relative to $`T = \emptyset` the dart
is an extra generator of $`\pi_1(\operatorname{segment}, \emptyset)`. -/
noncomputable def equivPushoutI (hT : T.Nonempty) :
    π₁Tree (segment f g hf hg) T ≃* Monoid.PushoutI (segmentMaps f g hf hg) :=
  MonoidHom.toMulEquiv
    (lift (fun b => Monoid.PushoutI.of b) (fun _ => 1) (fun _ _ => rfl) (fun _ => by simp)
      (fun e c => by
        simp only [one_mul, inv_one, mul_one]
        -- `segment.tgt e` and `segment.src e` reduce to `!e` and `e`; rewriting them inside the
        -- dependent index of `Monoid.PushoutI.of` is not possible, so the cases close by `exact`.
        cases e
        · simp only [segment_ω_false, segment_α_false]
          exact (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) true c).trans
            (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) false c).symm
        · simp only [segment_ω_true, segment_α_true]
          exact (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) false c).trans
            (Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) true c).symm))
    -- The literal `false : Bool` is not syntactically a vertex of the segment, so the group
    -- structure at it is supplied by naming the middle group `A` of the composite.
    (Monoid.PushoutI.lift (fun b => of T b)
      (MonoidHom.comp (N := A) (of (𝔸 := segment f g hf hg) T false) f) fun b => by
      cases b
      · rfl
      · exact MonoidHom.ext (of_true_eq_of_false hT))
    (hom_ext (fun b => by ext; simp) fun e => by simp [hT])
    (by
      have : Nonempty SerreGraph.segment.V := ⟨false⟩
      exact Monoid.PushoutI.hom_ext_nonempty fun b => by ext; simp)

@[simp] theorem equivPushoutI_of (hT : T.Nonempty) (b : SerreGraph.segment.V)
    (a : (segment f g hf hg).vertexGroup b) :
    equivPushoutI f g hf hg hT (of T b a) = Monoid.PushoutI.of b a :=
  lift_of ..

theorem equivPushoutI_edge (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    equivPushoutI f g hf hg hT (edge T e) = 1 :=
  lift_edge ..

@[simp] theorem equivPushoutI_symm_of (hT : T.Nonempty) (b : SerreGraph.segment.V)
    (a : (segment f g hf hg).vertexGroup b) :
    (equivPushoutI f g hf hg hT).symm (Monoid.PushoutI.of b a) = of T b a :=
  (MulEquiv.symm_apply_eq _).2 (equivPushoutI_of hT b a).symm

/-- The vertex groups of the segment embed in its fundamental group relative to a nonempty set
of darts: this is the normal form theorem for amalgamated products. -/
theorem of_injective_segment (hT : T.Nonempty) (b : SerreGraph.segment.V) :
    Function.Injective (of (𝔸 := segment f g hf hg) T b) := by
  intro a a' h
  refine Monoid.PushoutI.of_injective (segmentMaps_injective f g hf hg) b ?_
  rw [← equivPushoutI_of hT, ← equivPushoutI_of hT, h]

/-! #### Trivial edge group: free products -/

section Coprod

variable [Subsingleton C]

variable (f g hf hg) in
/-- The amalgamated product of the vertex groups of the segment over a trivial edge group is their
free product. This is {name}`Monoid.PushoutI.equivCoprod` for the family of vertex groups of the
segment: its index type is only definitionally {name}`Bool`, so the monoid structures of the family
over {name}`Bool` are not found by unification and are supplied here. -/
private noncomputable def pushoutIEquivCoprod :
    Monoid.PushoutI (segmentMaps f g hf hg) ≃* Monoid.Coprod A B :=
  @Monoid.PushoutI.equivCoprod _ _ (fun _ : SerreGraph.segment.V => inferInstance) _
    (segmentMaps f g hf hg) _

private theorem pushoutIEquivCoprod_of_false (a : A) :
    pushoutIEquivCoprod f g hf hg (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) false a) =
      Monoid.Coprod.inl a :=
  @Monoid.PushoutI.equivCoprod_of_false _ _ (fun _ : SerreGraph.segment.V => inferInstance) _
    (segmentMaps f g hf hg) _ a

private theorem pushoutIEquivCoprod_of_true (b : B) :
    pushoutIEquivCoprod f g hf hg (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) true b) =
      Monoid.Coprod.inr b :=
  @Monoid.PushoutI.equivCoprod_of_true _ _ (fun _ : SerreGraph.segment.V => inferInstance) _
    (segmentMaps f g hf hg) _ b

variable (f g hf hg) in
/-- The fundamental group of the segment with trivial edge group, relative to a nonempty set
{lean}`T` of darts, is the free product $`A * B` of its vertex groups, Mathlib's
{name}`Monoid.Coprod`. The vertex group {lean}`A` maps by {name}`Monoid.Coprod.inl`, the vertex
group {lean}`B` by {name}`Monoid.Coprod.inr`, and both darts map to $`1`. -/
noncomputable def equivCoprod (hT : T.Nonempty) :
    π₁Tree (segment f g hf hg) T ≃* Monoid.Coprod A B :=
  (equivPushoutI f g hf hg hT).trans (pushoutIEquivCoprod f g hf hg)

@[simp] theorem equivCoprod_of_false (hT : T.Nonempty) (a : A) :
    equivCoprod f g hf hg hT (of T false a) = Monoid.Coprod.inl a :=
  (congrArg (pushoutIEquivCoprod f g hf hg) (equivPushoutI_of hT false a)).trans
    (pushoutIEquivCoprod_of_false a)

@[simp] theorem equivCoprod_of_true (hT : T.Nonempty) (b : B) :
    equivCoprod f g hf hg hT (of T true b) = Monoid.Coprod.inr b :=
  (congrArg (pushoutIEquivCoprod f g hf hg) (equivPushoutI_of hT true b)).trans
    (pushoutIEquivCoprod_of_true b)

theorem equivCoprod_edge (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    equivCoprod f g hf hg hT (edge T e) = 1 := by
  rw [edge_segment_eq_one hT, map_one]

@[simp] theorem equivCoprod_symm_inl (hT : T.Nonempty) (a : A) :
    (equivCoprod f g hf hg hT).symm (Monoid.Coprod.inl a) = of T false a :=
  (MulEquiv.symm_apply_eq _).2 (equivCoprod_of_false hT a).symm

@[simp] theorem equivCoprod_symm_inr (hT : T.Nonempty) (b : B) :
    (equivCoprod f g hf hg hT).symm (Monoid.Coprod.inr b) = of T true b :=
  (MulEquiv.symm_apply_eq _).2 (equivCoprod_of_true hT b).symm

end Coprod

end π₁Tree

namespace π₁

variable {f g hf hg}

variable (f g hf hg) in
/-- The group $`\pi_1(\mathbb{A}, a)` of closed $`\mathbb{A}`-paths of the segment $`\mathbb{A}`, at
either vertex {lean}`a`, is the amalgamated product $`A *_C B`: reading the letters of a closed path
identifies $`\pi_1(\mathbb{A}, a)` with $`\pi_1(\mathbb{A}, T)` for the spanning tree $`T` of all
darts of the segment ({name}`π₁Equiv`), and $`\pi_1(\mathbb{A}, T)` is $`A *_C B` by
{name}`π₁Tree.equivPushoutI`.

On generators: the vertex group at the base vertex {lean}`a` maps to its factor $`A_a` by the
identity ({forward}`π₁.equivPushoutI_mk_ofVertex`). The vertex group at the other vertex $`b`,
conjugated into $`\pi_1(\mathbb{A}, a)` along the dart from {lean}`a` to $`b`, maps to its factor
$`A_b` by the identity ({forward}`π₁.equivPushoutI_vertexHom_ofDart`), because the dart reads $`1`
in $`\pi_1(\mathbb{A}, T)`. -/
noncomputable def equivPushoutI (a : SerreGraph.segment.V) :
    π₁ (segment f g hf hg) a ≃* Monoid.PushoutI (segmentMaps f g hf hg) :=
  ((π₁Equiv (segment f g hf hg) a SerreGraph.segment_isTree.spanningTree).trans
    (MulEquiv.cast (SerreGraph.IsTree.spanningTree_darts _))).trans
    (π₁Tree.equivPushoutI f g hf hg ⟨false, Set.mem_univ _⟩)

/-- The isomorphism {name}`π₁.equivPushoutI` reads an element of $`\pi_1(\mathbb{A}, a)` in
$`\pi_1(\mathbb{A}, T)`, for the set $`T` of all darts of the segment, and then applies
{name}`π₁Tree.equivPushoutI`. -/
theorem equivPushoutI_apply (a : SerreGraph.segment.V) (x : π₁ (segment f g hf hg) a) :
    equivPushoutI f g hf hg a x =
      π₁Tree.equivPushoutI f g hf hg ⟨false, Set.mem_univ _⟩ (toπ₁Tree _ a Set.univ x) := by
  simp only [equivPushoutI, MulEquiv.trans_apply, cast_π₁Equiv_apply]

/-- The isomorphism {name}`π₁.equivPushoutI` sends the class of a closed path {lean}`p` to the image
under {name}`π₁Tree.equivPushoutI` of the element of $`\pi_1(\mathbb{A}, T)` read off {lean}`p`, for
the set $`T` of all darts. -/
-- The evaluations on generators below are tried first.
@[simp low]
theorem equivPushoutI_mk (a : SerreGraph.segment.V) (p : (segment f g hf hg).Path ⟨a⟩ ⟨a⟩) :
    equivPushoutI f g hf hg a (mk p) =
      π₁Tree.equivPushoutI f g hf hg ⟨false, Set.mem_univ _⟩ (p.toπ₁Tree Set.univ) := by
  rw [equivPushoutI_apply, toπ₁Tree_mk]

/-- The vertex group at the base vertex {lean}`a` maps to the factor $`A_a` by the identity. -/
@[simp] theorem equivPushoutI_mk_ofVertex (a : SerreGraph.segment.V)
    (x : (segment f g hf hg).vertexGroup a) :
    equivPushoutI f g hf hg a (mk (Path.ofVertex x)) = Monoid.PushoutI.of a x := by
  rw [equivPushoutI_mk, Path.toπ₁Tree_ofVertex]
  exact π₁Tree.equivPushoutI_of _ a x

/-- The inverse sends the factor $`A_a` at the base vertex {lean}`a` to the vertex group at
{lean}`a`. -/
@[simp] theorem equivPushoutI_symm_of_self (a : SerreGraph.segment.V)
    (x : (segment f g hf hg).vertexGroup a) :
    (equivPushoutI f g hf hg a).symm (Monoid.PushoutI.of a x) = mk (Path.ofVertex x) :=
  (MulEquiv.symm_apply_eq _).2 (equivPushoutI_mk_ofVertex a x).symm

/-- The vertex group at the other end {lean}`b` of a dart {lean}`d` from the base vertex {lean}`a`,
conjugated into $`\pi_1(\mathbb{A}, a)` along {lean}`d`, maps to the factor $`A_b` by the identity.
-/
@[simp] theorem equivPushoutI_vertexHom_ofDart {a b : SerreGraph.segment.V} (d : a ⟶ b)
    (x : (segment f g hf hg).vertexGroup b) :
    equivPushoutI f g hf hg a (vertexHom (Path.ofDart d) x) = Monoid.PushoutI.of b x := by
  -- The dart lies in the tree `T` of all darts, so it reads `1` in `π₁(𝔸, T)`, which leaves the
  -- image of `x` in the factor `A_b`.
  rw [equivPushoutI_apply, toπ₁Tree_vertexHom, Path.toπ₁Tree_ofDart,
    π₁Tree.edge_eq_one (Set.mem_univ _), one_mul, inv_one, mul_one]
  exact π₁Tree.equivPushoutI_of _ b x

/-- Along the empty path, the vertex group at the base vertex {lean}`a` maps to the factor $`A_a` by
the identity: as homomorphisms, {name}`π₁.equivPushoutI` composed with {name}`π₁.vertexHom` of
{name}`Quiver.Path.nil` is the inclusion of $`A_a`.
-/
@[simp] theorem equivPushoutI_comp_vertexHom_nil (a : SerreGraph.segment.V) :
    (MonoidHom.ofClass (equivPushoutI f g hf hg a)).comp
      (vertexHom (Quiver.Path.nil : (segment f g hf hg).Path ⟨a⟩ ⟨a⟩)) = Monoid.PushoutI.of a :=
  MonoidHom.ext fun x ↦ (congrArg _ (vertexHom_nil_apply x)).trans (equivPushoutI_mk_ofVertex a x)

/-- Along a dart {lean}`d` from the base vertex {lean}`a` to {lean}`b`, the vertex group at
{lean}`b` maps to the factor $`A_b` by the identity: as homomorphisms, {name}`π₁.equivPushoutI`
composed with {name}`π₁.vertexHom` of {lean}`d` is the inclusion of $`A_b`. -/
@[simp] theorem equivPushoutI_comp_vertexHom_ofDart {a b : SerreGraph.segment.V} (d : a ⟶ b) :
    (MonoidHom.ofClass (equivPushoutI f g hf hg a)).comp
      (vertexHom (Path.ofDart (𝔸 := segment f g hf hg) d)) = Monoid.PushoutI.of b :=
  MonoidHom.ext (equivPushoutI_vertexHom_ofDart d)

/-- The inverse sends the factor $`A_b` at the other vertex {forward_lean}`b = !a` to the vertex
group at $`b`, conjugated into $`\pi_1(\mathbb{A}, a)` along the dart from {lean}`a` to $`b`. -/
@[simp] theorem equivPushoutI_symm_of_not (a : SerreGraph.segment.V)
    (x : (segment f g hf hg).vertexGroup (!a)) :
    (equivPushoutI f g hf hg a).symm (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (!a) x) =
      vertexHom (Path.ofDart (SerreGraph.segment.dart a)) x :=
  (MulEquiv.symm_apply_eq _).2 (equivPushoutI_vertexHom_ofDart _ x).symm

end π₁

end segment

/-! ### The loop: HNN extensions -/

section loop

variable {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G)
  (hf : Function.Injective f) (hg : Function.Injective g)

open MonoidHom (ker_eq_ker_of_injective)

namespace π₁Tree

/-! The vertex {lean}`()` and the darts $`((), b)` of {lean}`SerreGraph.rose Unit` are terms of
{name}`Unit` and {lean}`Unit × Bool`, which are only definitionally the vertex and dart types of the
loop. Generic lemmas about {name}`π₁Tree` therefore do not rewrite at them, and are instantiated
explicitly below. -/

/-- The defining relation $`e \omega_e(c) = \alpha_e(c) e` of the dart {lean}`((), false)` of the
loop, with $`\alpha = g` and $`\omega = f`. -/
private theorem edge_false_mul_of (c : C) :
    edge ∅ ((), false) * of (𝔸 := loop f g hf hg) ∅ () (f c) =
      of (𝔸 := loop f g hf hg) ∅ () (g c) * edge ∅ ((), false) := by
  have h := edge_mul_of_ω (𝔸 := loop f g hf hg) (T := ∅) ((), false) c
  rwa [loop_ω_false, loop_α_false] at h

/-- The map from $`\pi_1(\operatorname{loop}, \emptyset)` to
$`\operatorname{HNNExtension}(G, \operatorname{range}(f), \operatorname{range}(g), \varphi)`, the
identity on {lean}`G`, sending the dart {lean}`((), true)` to $`t^{-1}` and its reverse
{lean}`((), false)` to $`t`. -/
private noncomputable def toHNN :
    π₁Tree (loop f g hf hg) ∅ →*
      HNNExtension G f.range g.range (f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) :=
  lift (fun _ => HNNExtension.of) (fun e => cond e.2 HNNExtension.t⁻¹ HNNExtension.t)
    (fun _ h => h.elim)
    (fun e => by
      obtain ⟨⟨⟩, _ | _⟩ := e
      · simp
      · simp)
    -- The edge group of every dart of the loop is `C` by definition, so after the `loop_ω` and
    -- `loop_α` rules the conjugation relations of the HNN extension close the goals by `exact`;
    -- `simpa` rejects them, as its final check does not unfold the edge groups of `loop` to `C`.
    (fun e (c : C) => by
      obtain ⟨⟨⟩, _ | _⟩ := e
      · simp only [loop_ω_false, loop_α_false]
        have h := HNNExtension.equiv_eq_conj
          (φ := f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) (f.rangeRestrict c)
        simp only [MonoidHom.rangeEquivRange_rangeRestrict, MonoidHom.coe_rangeRestrict] at h
        exact h.symm
      · simp only [loop_ω_true, loop_α_true]
        have h := HNNExtension.equiv_symm_eq_conj
          (φ := f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) (g.rangeRestrict c)
        simp only [MonoidHom.rangeEquivRange_symm_rangeRestrict, MonoidHom.coe_rangeRestrict] at h
        exact h.symm)

private theorem toHNN_of (a : G) : toHNN f g hf hg (of ∅ () a) = HNNExtension.of a :=
  lift_of (𝔸 := loop f g hf hg) (T := ∅) _ _ _ _ _ () a

private theorem toHNN_edge_true : toHNN f g hf hg (edge ∅ ((), true)) = HNNExtension.t⁻¹ :=
  lift_edge (𝔸 := loop f g hf hg) (T := ∅) _ _ _ _ _ ((), true)

private theorem toHNN_edge_false : toHNN f g hf hg (edge ∅ ((), false)) = HNNExtension.t :=
  lift_edge (𝔸 := loop f g hf hg) (T := ∅) _ _ _ _ _ ((), false)

/-- The inverse map from
$`\operatorname{HNNExtension}(G, \operatorname{range}(f), \operatorname{range}(g), \varphi)` to
$`\pi_1(\operatorname{loop}, \emptyset)`, the identity on {lean}`G`, sending $`t` to the dart
{lean}`((), false)`. -/
private noncomputable def ofHNN :
    HNNExtension G f.range g.range (f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) →*
      π₁Tree (loop f g hf hg) ∅ :=
  HNNExtension.lift (of (𝔸 := loop f g hf hg) ∅ ()) (edge ∅ ((), false)) fun a => by
    obtain ⟨c, rfl⟩ := f.rangeRestrict_surjective a
    simp only [MonoidHom.rangeEquivRange_rangeRestrict, MonoidHom.coe_rangeRestrict]
    exact edge_false_mul_of f g hf hg c

private theorem ofHNN_of (a : G) : ofHNN f g hf hg (HNNExtension.of a) = of ∅ () a :=
  HNNExtension.lift_of ..

private theorem ofHNN_t : ofHNN f g hf hg HNNExtension.t = edge ∅ ((), false) :=
  HNNExtension.lift_t ..

/-- The fundamental group of the loop relative to its maximal tree $`\emptyset` is the HNN extension
of the vertex group {lean}`G` along
$`\operatorname{rangeEquivRange}(f, g) : \operatorname{range}(f) \simeq_{*} \operatorname{range}(g)`,
$`f c \mapsto g c`. The vertex group maps by the identity and the dart {lean}`((), true)`, with
$`\alpha = f` and $`\omega = g`, maps to $`t^{-1}`, so that Mathlib's relation
$`t f(c) t^{-1} = g(c)` is the relation $`e g(c) e^{-1} = f(c)` of this dart. -/
noncomputable def equivHNNExtension :
    π₁Tree (loop f g hf hg) ∅ ≃*
      HNNExtension G f.range g.range (f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) :=
  MonoidHom.toMulEquiv (toHNN f g hf hg) (ofHNN f g hf hg)
    (hom_ext (fun _ => MonoidHom.ext fun a =>
        (congrArg (ofHNN f g hf hg) (toHNN_of f g hf hg a)).trans (ofHNN_of f g hf hg a))
      fun e => by
        obtain ⟨⟨⟩, _ | _⟩ := e
        · exact (congrArg (ofHNN f g hf hg) (toHNN_edge_false f g hf hg)).trans
            (ofHNN_t f g hf hg)
        · refine (congrArg (ofHNN f g hf hg) (toHNN_edge_true f g hf hg)).trans ?_
          rw [map_inv, ofHNN_t]
          exact (edge_rev (𝔸 := loop f g hf hg) (T := ∅) ((), false)).symm)
    (HNNExtension.hom_ext
      (MonoidHom.ext fun a =>
        (congrArg (toHNN f g hf hg) (ofHNN_of f g hf hg a)).trans (toHNN_of f g hf hg a))
      ((congrArg (toHNN f g hf hg) (ofHNN_t f g hf hg)).trans (toHNN_edge_false f g hf hg)))

@[simp] theorem equivHNNExtension_of (a : G) :
    equivHNNExtension f g hf hg (of ∅ () a) = HNNExtension.of a :=
  toHNN_of f g hf hg a

@[simp] theorem equivHNNExtension_edge_true :
    equivHNNExtension f g hf hg (edge ∅ ((), true)) = HNNExtension.t⁻¹ :=
  toHNN_edge_true f g hf hg

@[simp] theorem equivHNNExtension_edge_false :
    equivHNNExtension f g hf hg (edge ∅ ((), false)) = HNNExtension.t :=
  toHNN_edge_false f g hf hg

@[simp] theorem equivHNNExtension_symm_of (a : G) :
    (equivHNNExtension f g hf hg).symm (HNNExtension.of a) = of ∅ () a :=
  ofHNN_of f g hf hg a

@[simp] theorem equivHNNExtension_symm_t :
    (equivHNNExtension f g hf hg).symm HNNExtension.t = edge ∅ ((), false) :=
  ofHNN_t f g hf hg

/-- The vertex group of the loop embeds in its fundamental group relative to the maximal tree
$`\emptyset`: this is the normal form theorem for HNN extensions. -/
theorem of_injective_loop : Function.Injective (of (𝔸 := loop f g hf hg) ∅ ()) :=
  fun a a' h => HNNExtension.of_injective (φ := f.rangeEquivRange g _) <|
    (equivHNNExtension_of f g hf hg a).symm.trans
      ((congrArg _ h).trans (equivHNNExtension_of f g hf hg a'))

end π₁Tree

namespace π₁

variable {f g hf hg}

variable (f g hf hg) in
/-- The group $`\pi_1(\mathbb{A}, v)` of closed $`\mathbb{A}`-paths of the loop $`\mathbb{A}`, at
its only vertex {lean}`v`, is the HNN extension
$`\operatorname{HNNExtension}(G, \operatorname{range}(f), \operatorname{range}(g), \varphi)`,
$`\varphi` = {name}`MonoidHom.rangeEquivRange` of $`f` and $`g`: reading the letters of a closed
path identifies $`\pi_1(\mathbb{A}, v)` with $`\pi_1(\mathbb{A}, \emptyset)` for the spanning tree
$`\emptyset` of the rose ({name}`π₁Equiv`), and $`\pi_1(\mathbb{A}, \emptyset)` is the HNN extension
by {name}`π₁Tree.equivHNNExtension`.

On generators: the vertex group maps to the base group {lean}`G` by the identity
({forward}`π₁.equivHNNExtension_mk_ofVertex`); the loop traversing the dart {lean}`((), false)`,
whose boundary maps are $`\alpha = g` and $`\omega = f`, maps to the stable letter $`t`
({forward}`π₁.equivHNNExtension_mk_ofDart_false`), and the loop traversing its reverse
{lean}`((), true)` maps to $`t^{-1}` ({forward}`π₁.equivHNNExtension_mk_ofDart_true`). -/
noncomputable def equivHNNExtension (v : (SerreGraph.rose Unit).V) :
    π₁ (loop f g hf hg) v ≃*
      HNNExtension G f.range g.range (f.rangeEquivRange g (ker_eq_ker_of_injective hf hg)) :=
  ((π₁Equiv (loop f g hf hg) v (SerreGraph.roseTree Unit)).trans
    (MulEquiv.cast (SerreGraph.roseTree_darts Unit))).trans (π₁Tree.equivHNNExtension f g hf hg)

/-- The isomorphism {name}`π₁.equivHNNExtension` reads an element of $`\pi_1(\mathbb{A}, v)` in
$`\pi_1(\mathbb{A}, \emptyset)` and then applies {name}`π₁Tree.equivHNNExtension`. -/
theorem equivHNNExtension_apply (v : (SerreGraph.rose Unit).V) (x : π₁ (loop f g hf hg) v) :
    equivHNNExtension f g hf hg v x = π₁Tree.equivHNNExtension f g hf hg (toπ₁Tree _ v ∅ x) := by
  simp only [equivHNNExtension, MulEquiv.trans_apply, cast_π₁Equiv_apply]

/-- The isomorphism {name}`π₁.equivHNNExtension` sends the class of a closed path {lean}`p` to the
image under {name}`π₁Tree.equivHNNExtension` of the element of $`\pi_1(\mathbb{A}, \emptyset)` read
off {lean}`p`. -/
-- The evaluations on generators below are tried first.
@[simp low]
theorem equivHNNExtension_mk (v : (SerreGraph.rose Unit).V) (p : (loop f g hf hg).Path ⟨v⟩ ⟨v⟩) :
    equivHNNExtension f g hf hg v (mk p) = π₁Tree.equivHNNExtension f g hf hg (p.toπ₁Tree ∅) := by
  rw [equivHNNExtension_apply, toπ₁Tree_mk]

/-- The vertex group maps to the base group of the HNN extension by the identity. -/
@[simp] theorem equivHNNExtension_mk_ofVertex (v : (SerreGraph.rose Unit).V) (x : G) :
    equivHNNExtension f g hf hg v (mk (Path.ofVertex x)) = HNNExtension.of x := by
  -- The vertex group of the loop is only definitionally `G`, so `simp` and `rw` do not match
  -- `Path.toπ₁Tree_ofVertex` here; it is instantiated explicitly.
  rw [equivHNNExtension_mk, Path.toπ₁Tree_ofVertex (𝔸 := loop f g hf hg) ∅ (a := v) x]
  exact π₁Tree.equivHNNExtension_of f g hf hg x

/-- Along the empty path, the vertex group maps to the base group of the HNN extension by the
identity: as homomorphisms, {name}`π₁.equivHNNExtension` composed with {name}`π₁.vertexHom` of
{name}`Quiver.Path.nil` is the inclusion of the base group. -/
@[simp] theorem equivHNNExtension_comp_vertexHom_nil (v : (SerreGraph.rose Unit).V) :
    (MonoidHom.ofClass (equivHNNExtension f g hf hg v)).comp
      (vertexHom (Quiver.Path.nil : (loop f g hf hg).Path ⟨v⟩ ⟨v⟩)) = HNNExtension.of :=
  MonoidHom.ext fun x ↦
    (congrArg _ (vertexHom_nil_apply x)).trans (equivHNNExtension_mk_ofVertex v x)

/-- The loop traversing the dart $`((), b)` maps to the image of the generator of that dart in
$`\pi_1(\mathbb{A}, \emptyset)`. -/
private theorem equivHNNExtension_mk_ofDart (v : (SerreGraph.rose Unit).V) (b : Bool) :
    equivHNNExtension f g hf hg v (mk (Path.ofDart ((SerreGraph.rose Unit).dart ((), b)))) =
      π₁Tree.equivHNNExtension f g hf hg (π₁Tree.edge ∅ ((), b)) := by
  -- As above, the dart of the rose is only definitionally a dart of the loop.
  rw [equivHNNExtension_mk]
  exact congrArg _ ((Path.toπ₁Tree_ofDart (𝔸 := loop f g hf hg) ∅ _).trans
    (congrArg (π₁Tree.edge ∅) ((SerreGraph.rose Unit).dart_val ((), b))))

/-- The loop traversing the dart {lean}`((), false)`, whose boundary maps are $`\alpha = g` and
$`\omega = f`, maps to the stable letter $`t`. -/
@[simp] theorem equivHNNExtension_mk_ofDart_false (v : (SerreGraph.rose Unit).V) :
    equivHNNExtension f g hf hg v (mk (Path.ofDart ((SerreGraph.rose Unit).dart ((), false)))) =
      HNNExtension.t :=
  (equivHNNExtension_mk_ofDart v false).trans (π₁Tree.equivHNNExtension_edge_false f g hf hg)

/-- The loop traversing the dart {lean}`((), true)`, whose boundary maps are $`\alpha = f` and
$`\omega = g`, maps to $`t^{-1}`. -/
@[simp] theorem equivHNNExtension_mk_ofDart_true (v : (SerreGraph.rose Unit).V) :
    equivHNNExtension f g hf hg v (mk (Path.ofDart ((SerreGraph.rose Unit).dart ((), true)))) =
      HNNExtension.t⁻¹ :=
  (equivHNNExtension_mk_ofDart v true).trans (π₁Tree.equivHNNExtension_edge_true f g hf hg)

/-- The inverse sends the base group of the HNN extension to the vertex group. -/
@[simp] theorem equivHNNExtension_symm_of (v : (SerreGraph.rose Unit).V) (x : G) :
    (equivHNNExtension f g hf hg v).symm (HNNExtension.of x) = mk (Path.ofVertex x) :=
  (MulEquiv.symm_apply_eq _).2 (equivHNNExtension_mk_ofVertex v x).symm

/-- The inverse sends the stable letter $`t` to the loop traversing the dart {lean}`((), false)`. -/
@[simp] theorem equivHNNExtension_symm_t (v : (SerreGraph.rose Unit).V) :
    (equivHNNExtension f g hf hg v).symm HNNExtension.t =
      mk (Path.ofDart ((SerreGraph.rose Unit).dart ((), false))) :=
  (MulEquiv.symm_apply_eq _).2 (equivHNNExtension_mk_ofDart_false v).symm

end π₁

end loop

/-! ### HNN extensions along an isomorphism of subgroups -/

section HNNExtension

variable {G : Type w} [Group G] {A B : Subgroup G} (φ : A ≃* B)

open MonoidHom (ker_eq_ker_of_injective)

namespace π₁Tree

/-- The HNN extension of {lean}`G` along {name}`MonoidHom.rangeEquivRange` for the edge maps
{lean}`A.subtype` and $`a \mapsto \varphi a`. -/
private abbrev LoopHNN : Type w :=
  HNNExtension G A.subtype.range (B.subtype.comp (φ : A →* B)).range
    (A.subtype.rangeEquivRange (B.subtype.comp (φ : A →* B))
      (ker_eq_ker_of_injective A.subtype_injective (B.subtype_injective.comp φ.injective)))

/-- {lean}`HNNExtension G A B φ →* LoopHNN φ`, the identity on {lean}`G` and on $`t`. -/
private noncomputable def toLoopHNN : HNNExtension G A B φ →* LoopHNN φ :=
  HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
    simpa using HNNExtension.t_mul_of
      (φ := A.subtype.rangeEquivRange (B.subtype.comp (φ : A →* B))
        (ker_eq_ker_of_injective A.subtype_injective (B.subtype_injective.comp φ.injective)))
      (A.subtype.rangeRestrict a)

/-- {lean}`LoopHNN φ →* HNNExtension G A B φ`, the identity on {lean}`G` and on $`t`. -/
private noncomputable def ofLoopHNN : LoopHNN φ →* HNNExtension G A B φ :=
  HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
    obtain ⟨a, rfl⟩ := A.subtype.rangeRestrict_surjective a
    simpa using HNNExtension.t_mul_of (φ := φ) a

/-- Every HNN extension is the fundamental group of a loop of groups. For an isomorphism
{lean}`φ : A ≃* B` of subgroups of {lean}`G`, the fundamental group of the loop with vertex group
{lean}`G`, edge group {lean}`A` and edge maps the inclusion of {lean}`A` and $`a \mapsto \varphi a`,
relative to its maximal tree $`\emptyset`, is the HNN extension {lean}`HNNExtension G A B φ`. The
vertex group maps by the identity and the dart {lean}`((), false)` maps to $`t`. -/
noncomputable def equivHNNExtensionOfMulEquiv :
    π₁Tree (loop A.subtype (B.subtype.comp (φ : A →* B)) A.subtype_injective
      (B.subtype_injective.comp φ.injective)) ∅ ≃* HNNExtension G A B φ :=
  (equivHNNExtension _ _ _ _).trans <| MonoidHom.toMulEquiv (ofLoopHNN φ) (toLoopHNN φ)
    (HNNExtension.hom_ext (MonoidHom.ext fun _ ↦ by simp [toLoopHNN, ofLoopHNN])
      (by simp [toLoopHNN, ofLoopHNN]))
    (HNNExtension.hom_ext (MonoidHom.ext fun _ ↦ by simp [toLoopHNN, ofLoopHNN])
      (by simp [toLoopHNN, ofLoopHNN]))

@[simp] theorem equivHNNExtensionOfMulEquiv_of (a : G) :
    equivHNNExtensionOfMulEquiv φ (of ∅ () a) = HNNExtension.of a := by
  simp [equivHNNExtensionOfMulEquiv, ofLoopHNN]

@[simp] theorem equivHNNExtensionOfMulEquiv_edge_true :
    equivHNNExtensionOfMulEquiv φ (edge ∅ ((), true)) = HNNExtension.t⁻¹ := by
  simp [equivHNNExtensionOfMulEquiv, ofLoopHNN]

@[simp] theorem equivHNNExtensionOfMulEquiv_edge_false :
    equivHNNExtensionOfMulEquiv φ (edge ∅ ((), false)) = HNNExtension.t := by
  simp [equivHNNExtensionOfMulEquiv, ofLoopHNN]

@[simp] theorem equivHNNExtensionOfMulEquiv_symm_of (a : G) :
    (equivHNNExtensionOfMulEquiv φ).symm (HNNExtension.of a) = of ∅ () a := by
  simp [equivHNNExtensionOfMulEquiv, toLoopHNN]

@[simp] theorem equivHNNExtensionOfMulEquiv_symm_t :
    (equivHNNExtensionOfMulEquiv φ).symm HNNExtension.t = edge ∅ ((), false) := by
  simp [equivHNNExtensionOfMulEquiv, toLoopHNN]

end π₁Tree

end HNNExtension

end GraphOfGroups

end TauCeti
