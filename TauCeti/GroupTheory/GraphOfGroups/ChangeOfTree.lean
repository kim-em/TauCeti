/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.SpanningTree
import TauCeti.GroupTheory.GraphOfGroups.BaseVertex
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of maximal tree for the fundamental group of a graph of groups

Let $`\mathbb{A}` be a graph of groups over a Serre graph $`\Gamma`, let $`T` and $`T'` be spanning
trees of $`\Gamma` and let $`v_0` be a vertex. Both $`\pi_1(\mathbb{A}, T)` and
$`\pi_1(\mathbb{A}, T')` are identified with the group $`\pi_1(\mathbb{A}, v_0)` of closed
$`\mathbb{A}`-paths at $`v_0`, so composing the two identifications gives an isomorphism
$`\pi_1(\mathbb{A}, T) \simeq_{*} \pi_1(\mathbb{A}, T')`.

Explicitly, write $`w_v \in \pi_1(\mathbb{A}, T')` for the product of the dart generators of
$`\pi_1(\mathbb{A}, T')` along the $`T`-geodesic $`[v_0, v]_T`. The isomorphism sends $`g \in A_v`
to $`w_v g w_v^{-1}` and the generator of a dart $`e` to
$`w_{\operatorname{src}(e)}\, e\, w_{\operatorname{tgt}(e)}^{-1}`. In particular it carries the
image in $`\pi_1(\mathbb{A}, T)` of any subgroup of a vertex group $`A_v` (the vertex group itself,
or the image $`\alpha_e(A_e)` or $`\omega_e(A_e)` of an edge group) to the conjugate by $`w_v` of
its image in $`\pi_1(\mathbb{A}, T')`. Changing the base vertex $`v_0` changes the isomorphism by an
inner automorphism.

## Main definitions

* {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv`: the isomorphism
  $`\pi_1(\mathbb{A}, T) \simeq_{*} \pi_1(\mathbb{A}, T')`.

## Main results

* {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv_of`,
  {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv_edge`: the isomorphism on the generators.
* {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv_toπ₁Tree`: the isomorphism on the element read off an
  $`\mathbb{A}`-path.
* {forward}`TauCeti.GraphOfGroups.map_π₁TreeEquiv_map_of`: it carries the image of a subgroup of a
  vertex group to a conjugate of its image.
* {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv_self`,
  {forward (full := TauCeti.GraphOfGroups.π₁TreeEquiv_symm)}`π₁TreeEquiv_symm`,
  {forward (full := TauCeti.GraphOfGroups.π₁TreeEquiv_trans)}`π₁TreeEquiv_trans`: the isomorphisms
  form a groupoid.
* {forward}`TauCeti.GraphOfGroups.π₁TreeEquiv_eq_trans_conj`: the dependence on the base vertex.

## References

* J.-P. Serre, _Trees_, Chapter I, §5.1, Proposition 20.
* I. Kapovich, R. Weidmann, A. Myasnikov, _Foldings, graphs of groups and the membership problem_,
  Internat. J. Algebra Comput. 15 (2005), §2, Proposition 2.4(3).
-/

public section

universe u v w x

namespace TauCeti.GraphOfGroups

open SerreGraph

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (v₀ : Γ.V)
  (T T' T'' : Γ.SpanningTree)

/-- *Change of maximal tree.* For spanning trees {lean}`T` and {lean}`T'` of {lean}`Γ` and a base
vertex {lean}`v₀`, the isomorphism $`\pi_1(\mathbb{A}, T) \simeq_{*} \pi_1(\mathbb{A}, T')` obtained
by identifying both groups with the group $`\pi_1(\mathbb{A}, v_0)` of closed {lean}`𝔸`-paths at
{lean}`v₀`. -/
noncomputable def π₁TreeEquiv : π₁Tree 𝔸 T.darts ≃* π₁Tree 𝔸 T'.darts :=
  (π₁Equiv 𝔸 v₀ T).symm.trans (π₁Equiv 𝔸 v₀ T')

/-- The change of maximal tree is compatible with the identifications with
$`\pi_1(\mathbb{A}, v_0)`. -/
@[simp] theorem π₁TreeEquiv_π₁Equiv (g : π₁ 𝔸 v₀) :
    π₁TreeEquiv 𝔸 v₀ T T' (π₁Equiv 𝔸 v₀ T g) = π₁Equiv 𝔸 v₀ T' g := by
  simp [π₁TreeEquiv]

/-- The change of maximal tree sends the element of $`\pi_1(\mathbb{A}, T)` read off an
{lean}`𝔸`-path {lean}`p` from {lean}`a` to {lean}`b` to $`w_a p w_b^{-1}`, where {lean}`p` is read
in $`\pi_1(\mathbb{A}, T')` and $`w_v` is the product of the dart generators of
$`\pi_1(\mathbb{A}, T')` along the {lean}`T`-geodesic from {lean}`v₀` to $`v`. -/
@[simp] theorem π₁TreeEquiv_toπ₁Tree {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    π₁TreeEquiv 𝔸 v₀ T T' (p.toπ₁Tree T.darts) =
      (T.path v₀ a).weight (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge T'.darts e.val) *
        p.toπ₁Tree T'.darts *
        ((T.path v₀ b).weight (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge T'.darts e.val))⁻¹ := by
  -- Write the tree path back to `v₀` as the reverse of the tree path from `v₀`, which reads as
  -- the inverse; `reverse_path` is removed from the simp set so that this form is kept.
  rw [π₁TreeEquiv, MulEquiv.trans_apply, π₁Equiv_symm_toπ₁Tree, π₁Equiv_mk, ← T.reverse_path v₀ b]
  simp [Prefunctor.mapPath_reverse, mul_assoc, -SpanningTree.reverse_path]

/-- The change of maximal tree sends $`g \in A_v` to $`w_v g w_v^{-1}`, where $`w_v` is the product
of the dart generators of $`\pi_1(\mathbb{A}, T')` along the {lean}`T`-geodesic from {lean}`v₀` to
{lean}`v`. -/
@[simp] theorem π₁TreeEquiv_of (v : Γ.V) (g : 𝔸.vertexGroup v) :
    π₁TreeEquiv 𝔸 v₀ T T' (π₁Tree.of T.darts v g) =
      (T.path v₀ v).weight (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge T'.darts e.val) *
        π₁Tree.of T'.darts v g *
        ((T.path v₀ v).weight (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge T'.darts e.val))⁻¹ := by
  simpa using π₁TreeEquiv_toπ₁Tree 𝔸 v₀ T T' (Path.ofVertex g)

/-- The change of maximal tree sends the generator of a dart {lean}`e` to
$`w_{\operatorname{src}(e)}\, e\, w_{\operatorname{tgt}(e)}^{-1}`, where $`w_v` is the product of
the dart generators of $`\pi_1(\mathbb{A}, T')` along the {lean}`T`-geodesic from {lean}`v₀` to
$`v`. -/
@[simp] theorem π₁TreeEquiv_edge (e : Γ.E) :
    π₁TreeEquiv 𝔸 v₀ T T' (π₁Tree.edge T.darts e) =
      (T.path v₀ (Γ.src e)).weight (fun {a b : Γ.V} (d : a ⟶ b) => π₁Tree.edge T'.darts d.val) *
        π₁Tree.edge T'.darts e * ((T.path v₀ (Γ.tgt e)).weight
          fun {a b : Γ.V} (d : a ⟶ b) => π₁Tree.edge T'.darts d.val)⁻¹ := by
  simpa using π₁TreeEquiv_toπ₁Tree 𝔸 v₀ T T' (Path.ofDart (Γ.dart e))

/-- The change of maximal tree restricted to a vertex group $`A_v` is the canonical homomorphism
{name}`π₁Tree.of` of $`A_v` into $`\pi_1(\mathbb{A}, T')` followed by conjugation by $`w_v`. -/
@[simp] theorem π₁TreeEquiv_comp_of (v : Γ.V) :
    (π₁TreeEquiv 𝔸 v₀ T T' : π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T'.darts).comp (π₁Tree.of T.darts v) =
      (MulAut.conj ((T.path v₀ v).weight
          (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge (𝔸 := 𝔸) T'.darts e.val)) :
          π₁Tree 𝔸 T'.darts →* π₁Tree 𝔸 T'.darts).comp (π₁Tree.of T'.darts v) := by
  ext g
  simp

/-- *The change of maximal tree carries vertex groups and edge groups to conjugates.* The image in
$`\pi_1(\mathbb{A}, T)` of a subgroup {lean}`H` of a vertex group $`A_v` is carried to the conjugate
of its image in $`\pi_1(\mathbb{A}, T')` by $`w_v`, the product of the dart generators of
$`\pi_1(\mathbb{A}, T')` along the {lean}`T`-geodesic from {lean}`v₀` to {lean}`v`. With $`H = \top`
this is the image of the vertex group, and with {lean}`H` the image of an edge group under
$`\alpha_e` or $`\omega_e` it is an edge group image. -/
theorem map_π₁TreeEquiv_map_of (v : Γ.V) (H : Subgroup (𝔸.vertexGroup v)) :
    (H.map (π₁Tree.of T.darts v)).map
        (π₁TreeEquiv 𝔸 v₀ T T' : π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T'.darts) =
      (H.map (π₁Tree.of T'.darts v)).map
        (MulAut.conj ((T.path v₀ v).weight
          (fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge (𝔸 := 𝔸) T'.darts e.val)) :
          π₁Tree 𝔸 T'.darts →* π₁Tree 𝔸 T'.darts) := by
  simp [Subgroup.map_map]

/-- Changing to the same maximal tree is the identity. -/
@[simp] theorem π₁TreeEquiv_self : π₁TreeEquiv 𝔸 v₀ T T = MulEquiv.refl _ := by
  simp [π₁TreeEquiv]

/-- The inverse of the change from {lean}`T` to {lean}`T'` is the change from {lean}`T'` to
{lean}`T`. -/
@[simp] theorem π₁TreeEquiv_symm : (π₁TreeEquiv 𝔸 v₀ T T').symm = π₁TreeEquiv 𝔸 v₀ T' T := by
  ext
  simp [π₁TreeEquiv]

/-- Changing from {lean}`T` to {lean}`T'` and then from {lean}`T'` to {lean}`T''` is changing from
{lean}`T` to {lean}`T''`. -/
@[simp] theorem π₁TreeEquiv_trans :
    (π₁TreeEquiv 𝔸 v₀ T T').trans (π₁TreeEquiv 𝔸 v₀ T' T'') = π₁TreeEquiv 𝔸 v₀ T T'' := by
  ext
  simp [π₁TreeEquiv]

/-- Changing the base vertex from {lean}`v₀` to {lean}`v₁` composes the change of maximal tree with
the inner automorphism of $`\pi_1(\mathbb{A}, T')` by the inverse of the product of the dart
generators of $`\pi_1(\mathbb{A}, T')` along the {lean}`T`-geodesic from {lean}`v₀` to {lean}`v₁`.
-/
theorem π₁TreeEquiv_eq_trans_conj (v₁ : Γ.V) :
    π₁TreeEquiv 𝔸 v₁ T T' = (π₁TreeEquiv 𝔸 v₀ T T').trans (MulAut.conj
      ((T.path v₀ v₁).weight fun {a b : Γ.V} (e : a ⟶ b) => π₁Tree.edge T'.darts e.val)⁻¹) := by
  -- Compare the two base vertices through the change of base vertex along the tree path from
  -- `v₀` to `v₁`, which is read as `1` in `π₁(𝔸, T)` and as the conjugator in `π₁(𝔸, T')`.
  ext x
  obtain ⟨y, rfl⟩ := (π₁Equiv 𝔸 v₀ T).surjective x
  have h : π₁Equiv 𝔸 v₀ T y =
      π₁Equiv 𝔸 v₁ T (π₁.mulEquivOfPath ((dartPrefunctor 𝔸).mapPath (T.path v₀ v₁)) y) := by
    simp [π₁Equiv_apply]
  rw [MulEquiv.trans_apply, π₁TreeEquiv_π₁Equiv, h, π₁TreeEquiv_π₁Equiv]
  simp [π₁Equiv_apply]

end TauCeti.GraphOfGroups
