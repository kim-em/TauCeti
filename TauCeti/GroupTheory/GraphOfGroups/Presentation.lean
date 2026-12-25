/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental group of a graph of groups relative to a set of edges

For a graph of groups $`\mathbb{A}` over a Serre graph $`\Gamma` and a set $`T` of darts of
$`\Gamma`, the group $`\pi_1(\mathbb{A}, T)` is the quotient of the free product of the vertex
groups $`A_v` and the free group on the darts of $`\Gamma` by the relations

* $`\operatorname{rev}(e) = e^{-1}` for every dart $`e`;
* $`e \omega_e(c) e^{-1} = \alpha_e(c)` for every dart $`e` and every $`c \in A_e`;
* $`e = 1` for every dart $`e \in T`.

When $`\Gamma` is connected and $`T` is the set of darts of a maximal tree, this is Serre's group
$`\pi_1(\mathbb{A}, T)`, one of the two standard models of the fundamental group of the graph of
groups; the other is the group of closed $`\mathbb{A}`-paths at a base vertex. The construction
itself makes sense for every set of darts, and only the comparison with the path model uses that
$`T` is a maximal tree.

The group is characterised by its universal property: {forward}`TauCeti.GraphOfGroups.π₁Tree.lift`
builds a homomorphism $`\pi_1(\mathbb{A}, T) \to H` (a {name}`MonoidHom`) from homomorphisms
$`\varphi_v` from $`A_v` to $`H` and elements $`h_e \in H` that satisfy the three relations, and
{forward}`TauCeti.GraphOfGroups.π₁Tree.homEquiv` states that every homomorphism arises in this way
from exactly one such family. Conjugating a family that satisfies the reversal and edge relations by
elements $`g_v \in H` attached to the vertices gives
{forward}`TauCeti.GraphOfGroups.π₁Tree.conjLift`, as soon as the conjugated dart elements
$`g_{\operatorname{src}(e)} h_e g_{\operatorname{tgt}(e)}^{-1}` are trivial for $`e \in T`.

## Main definitions

* {forward}`TauCeti.GraphOfGroups.π₁Tree`: the group $`\pi_1(\mathbb{A}, T)`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.of`: the homomorphism from $`A_v` to
  $`\pi_1(\mathbb{A}, T)`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.edge`: the element of $`\pi_1(\mathbb{A}, T)` given by a
  dart.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.lift`: the universal property.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.conjLift`: the homomorphism given by a family conjugated by
  elements attached to the vertices.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.dartWord`: the signed coordinate of a dart in the free
  group on the darts of $`O \setminus T`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.ofCoprod`: the homomorphism to $`\pi_1(\mathbb{A}, T)` from
  the free product of the vertex groups and of the free group on the darts of $`O \setminus T`.

## Main results

* {forward}`TauCeti.GraphOfGroups.π₁Tree.homEquiv`: homomorphisms out of $`\pi_1(\mathbb{A}, T)` are
  the families $`(\varphi_v, h_e)` satisfying the defining relations.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.vertexEquivOfIsEmpty`: over a graph with one vertex and no
  edges, $`\pi_1(\mathbb{A}, T)` is the vertex group.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivFreeGroup`: with trivial vertex groups and $`T` closed
  under reversal, $`\pi_1(\mathbb{A}, T)` is the free group on the darts of $`O \setminus T` for any
  orientation $`O`. For the rose, whose maximal tree is empty, this is the free group on the petals
  ({forward (full := TauCeti.GraphOfGroups.π₁Tree.roseEquivFreeGroup)}`roseEquivFreeGroup`). A dart
  generator corresponds to its signed coordinate
  ({forward (full := TauCeti.GraphOfGroups.π₁Tree.equivFreeGroup_edge_eq_dartWord)}`equivFreeGroup_edge_eq_dartWord`).
* {forward}`TauCeti.GraphOfGroups.π₁Tree.edge_eq_one_iff`: the generator of a dart is trivial in
  $`\pi_1(\mathbb{A}, T)` exactly when the dart or its reverse lies in $`T`; in particular no dart
  generator is trivial in $`\pi_1(\mathbb{A}, \emptyset)`
  ({forward}`TauCeti.GraphOfGroups.π₁Tree.edge_empty_ne_one`).
* {forward}`TauCeti.GraphOfGroups.π₁Tree.freeGroupLift_edge_injective`: the darts of a set that
  contains no dart together with its reverse, and meets neither $`T` nor its reverse, freely
  generate a subgroup of $`\pi_1(\mathbb{A}, T)`.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.ofCoprod_surjective`: $`\pi_1(\mathbb{A}, T)` is generated
  by the vertex groups and the darts of $`O \setminus T` whenever $`O` contains a dart of every
  edge.
* {forward}`TauCeti.GraphOfGroups.π₁Tree.equivCoprodFreeGroup`,
  {forward}`TauCeti.GraphOfGroups.π₁Tree.ofCoprod_bijective`: with trivial edge groups and $`T`
  closed under reversal, $`\pi_1(\mathbb{A}, T)` is the free product of the vertex groups and of the
  free group on the darts of $`O \setminus T` for any orientation $`O`, since the relations
  $`e \omega_e(c) e^{-1} = \alpha_e(c)` become trivial; a dart generator corresponds to its signed
  coordinate in the free factor
  ({forward (full := TauCeti.GraphOfGroups.π₁Tree.equivCoprodFreeGroup_edge_eq_dartWord)}`equivCoprodFreeGroup_edge_eq_dartWord`).
  For a segment with trivial edge group and $`T` its two darts this is the free product of the two
  vertex groups. Combined with the description of a group acting on a tree as the fundamental group
  of its quotient graph of groups, this is the algebraic input of the proof of Kurosh's subgroup
  theorem.

## References

* J.-P. Serre, _Trees_, Chapter I, §5.1, and §5.5, Theorem 14.
* I. Kapovich, R. Weidmann, A. Myasnikov, _Foldings, graphs of groups and the membership problem_,
  Internat. J. Algebra Comput. 15 (2005), §2, and §6, proof of Theorem 6.2.
-/

public section

universe u v w x

namespace TauCeti

namespace GraphOfGroups

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- The free product of the vertex groups of {lean}`𝔸` with the free group on the darts of the
underlying graph, of which $`\pi_1(\mathbb{A}, T)` is a quotient. -/
abbrev π₁TreeCover : Type (max u v w) :=
  Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup Γ.E)

/-- The defining relators of $`\pi_1(\mathbb{A}, T)` in {lean}`π₁TreeCover 𝔸`:
$`\operatorname{rev}(e) \cdot e` for every dart $`e`, $`e \omega_e(c) e^{-1} \alpha_e(c)^{-1}` for
every dart $`e` and $`c \in A_e`, and $`e` for every dart $`e \in T`. -/
def π₁TreeRels (T : Set Γ.E) : Set 𝔸.π₁TreeCover :=
  Set.range (fun e : Γ.E =>
      Monoid.Coprod.inr (FreeGroup.of (Γ.rev e)) * Monoid.Coprod.inr (FreeGroup.of e)) ∪
    Set.range (fun p : Σ e : Γ.E, 𝔸.edgeGroup (Γ.toGeomEdge e) =>
      Monoid.Coprod.inr (FreeGroup.of p.1) *
          Monoid.Coprod.inl (Monoid.CoprodI.of (𝔸.ω p.1 p.2)) *
          (Monoid.Coprod.inr (FreeGroup.of p.1))⁻¹ *
        (Monoid.Coprod.inl (Monoid.CoprodI.of (𝔸.α p.1 p.2)))⁻¹) ∪
    (fun e => Monoid.Coprod.inr (FreeGroup.of e)) '' T

/-- The fundamental group $`\pi_1(\mathbb{A}, T)` of the graph of groups {lean}`𝔸` relative to a set
{lean}`T` of darts: the free product of the vertex groups and the free group on the darts, modulo
$`\operatorname{rev}(e) = e^{-1}`, $`e \omega_e(c) e^{-1} = \alpha_e(c)`, and $`e = 1` for
$`e \in T`. For a maximal tree {lean}`T` of a connected graph this is Serre's
$`\pi_1(\mathbb{A}, T)`. -/
def π₁Tree (T : Set Γ.E) : Type (max u v w) :=
  𝔸.π₁TreeCover ⧸ Subgroup.normalClosure (𝔸.π₁TreeRels T)
deriving Group

namespace π₁Tree

variable {𝔸} {T : Set Γ.E}

/-- The quotient map from the free product onto $`\pi_1(\mathbb{A}, T)`. -/
def mk : 𝔸.π₁TreeCover →* π₁Tree 𝔸 T :=
  QuotientGroup.mk' _

theorem mk_surjective : Function.Surjective (mk : 𝔸.π₁TreeCover →* π₁Tree 𝔸 T) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem mk_eq_one_iff {r : 𝔸.π₁TreeCover} :
    (mk r : π₁Tree 𝔸 T) = 1 ↔ r ∈ Subgroup.normalClosure (𝔸.π₁TreeRels T) :=
  QuotientGroup.eq_one_iff r

theorem mk_eq_one_of_mem {r : 𝔸.π₁TreeCover} (hr : r ∈ 𝔸.π₁TreeRels T) :
    (mk r : π₁Tree 𝔸 T) = 1 :=
  mk_eq_one_iff.2 (Subgroup.subset_normalClosure hr)

variable (T) in
/-- The homomorphism from the vertex group $`A_v` to $`\pi_1(\mathbb{A}, T)`. -/
def of (v : Γ.V) : 𝔸.vertexGroup v →* π₁Tree 𝔸 T :=
  mk.comp (Monoid.Coprod.inl.comp Monoid.CoprodI.of)

variable (T) in
/-- The element of $`\pi_1(\mathbb{A}, T)` given by a dart {lean}`e`. -/
def edge (e : Γ.E) : π₁Tree 𝔸 T :=
  mk (Monoid.Coprod.inr (FreeGroup.of e))

/-- The homomorphisms from $`A_v` to $`\pi_1(\mathbb{A}, T)` do not see transport along an equality
of vertices. -/
theorem of_cast {v v' : Γ.V} (h : v = v') (a : 𝔸.vertexGroup v) :
    of T v' (MulEquiv.cast (M := 𝔸.vertexGroup) h a) = of T v a := by
  subst h
  rfl

/-- Reversing a dart inverts its element: $`\operatorname{rev}(e) = e^{-1}`. -/
@[simp] theorem edge_rev (e : Γ.E) : (edge T (Γ.rev e) : π₁Tree 𝔸 T) = (edge T e)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    simpa only [edge, map_mul] using
      mk_eq_one_of_mem (T := T) (Or.inl (Or.inl ⟨e, rfl⟩))

/-- The defining relation of an edge: $`e \omega_e(c) e^{-1} = \alpha_e(c)`. -/
theorem edge_mul_of_ω_mul_edge_inv (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edge T e * of T (Γ.tgt e) (𝔸.ω e c) * (edge T e)⁻¹ = of T (Γ.src e) (𝔸.α e c) :=
  mul_inv_eq_one.1 <| by
    simpa only [edge, of, MonoidHom.comp_apply, map_mul, map_inv] using
      mk_eq_one_of_mem (T := T) (Or.inl (Or.inr ⟨⟨e, c⟩, rfl⟩))

/-- The defining relation of an edge, in the form $`e \omega_e(c) = \alpha_e(c) e`. -/
theorem edge_mul_of_ω (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edge T e * of T (Γ.tgt e) (𝔸.ω e c) = of T (Γ.src e) (𝔸.α e c) * edge T e := by
  rw [← edge_mul_of_ω_mul_edge_inv, inv_mul_cancel_right]

/-- The darts of {lean}`T` are trivial in $`\pi_1(\mathbb{A}, T)`. -/
@[simp] theorem edge_eq_one {e : Γ.E} (he : e ∈ T) : (edge T e : π₁Tree 𝔸 T) = 1 :=
  mk_eq_one_of_mem (Or.inr ⟨e, he, rfl⟩)

/-- A dart whose reverse lies in {lean}`T` is trivial in $`\pi_1(\mathbb{A}, T)`. -/
@[simp] theorem edge_eq_one_of_rev_mem {e : Γ.E} (he : Γ.rev e ∈ T) :
    (edge T e : π₁Tree 𝔸 T) = 1 := by
  rw [← inv_inv (edge T e), ← edge_rev, edge_eq_one he, inv_one]

/-- Two homomorphisms out of $`\pi_1(\mathbb{A}, T)` agree when they agree on every vertex group and
on every dart. -/
@[ext high]
theorem hom_ext {M : Type*} [Monoid M] {f g : π₁Tree 𝔸 T →* M}
    (hof : ∀ v, f.comp (of T v) = g.comp (of T v)) (hedge : ∀ e, f (edge T e) = g (edge T e)) :
    f = g :=
  (MonoidHom.cancel_right mk_surjective).1 <|
    Monoid.Coprod.hom_ext (Monoid.CoprodI.ext_hom _ _ hof) (FreeGroup.ext_hom _ _ hedge)

variable {H : Type*} [Group H]

/-- The universal property of $`\pi_1(\mathbb{A}, T)`: homomorphisms $`\varphi_v` from $`A_v` to
$`H` and elements $`h_e \in H` with $`h_e = 1` for $`e \in T`,
$`h_{\operatorname{rev}(e)} = h_e^{-1}` and
$`h_e \varphi(\omega_e c) h_e^{-1} = \varphi(\alpha_e c)` define a homomorphism from
$`\pi_1(\mathbb{A}, T)` to $`H` sending $`A_v` by $`\varphi_v` and the dart $`e` to $`h_e`. -/
def lift (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H) (hT : ∀ e ∈ T, h e = 1)
    (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
    (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c)) :
    π₁Tree 𝔸 T →* H :=
  QuotientGroup.lift _ (Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift h)) <|
    Subgroup.normalClosure_le_normal <| by
      rintro _ ((⟨e, rfl⟩ | ⟨⟨e, c⟩, rfl⟩) | ⟨e, he, rfl⟩)
      · simp [hrev]
      · simp [hrel]
      · simp [hT e he]

section lift

variable (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H) (hT : ∀ e ∈ T, h e = 1)
  (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
  (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c))

@[simp] theorem lift_mk (r : 𝔸.π₁TreeCover) :
    lift φ h hT hrev hrel (mk r) =
      Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift h) r :=
  QuotientGroup.lift_mk' ..

@[simp] theorem lift_of (v : Γ.V) (a : 𝔸.vertexGroup v) :
    lift φ h hT hrev hrel (of T v a) = φ v a := by
  simp [of]

@[simp] theorem lift_comp_of (v : Γ.V) : (lift φ h hT hrev hrel).comp (of T v) = φ v :=
  MonoidHom.ext (lift_of φ h hT hrev hrel v)

@[simp] theorem lift_edge (e : Γ.E) : lift φ h hT hrev hrel (edge T e) = h e := by
  simp [edge]

/-- The range of {lean}`lift φ h` is generated by the ranges of the $`\varphi_v` and the elements
$`h_e`. -/
@[simp] theorem range_lift :
    (lift φ h hT hrev hrel).range = (⨆ v, (φ v).range) ⊔ Subgroup.closure (Set.range h) := by
  refine le_antisymm ?_ (sup_le (iSup_le fun v => ?_) (Subgroup.closure_le _ |>.2 ?_))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := mk_surjective x
    rw [lift_mk, ← Monoid.CoprodI.range_eq_iSup, ← FreeGroup.range_lift_eq_closure,
      ← Monoid.Coprod.range_lift]
    exact ⟨r, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨of T v a, lift_of ..⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨edge T e, lift_edge ..⟩

end lift

section conjLift

/-- Conjugating a family $`(\varphi_v, h_e)` that satisfies the reversal and edge relations by
elements $`g_v \in H` gives a homomorphism from $`\pi_1(\mathbb{A}, T)` to $`H` sending $`a \in A_v`
to $`g_v \varphi_v(a) g_v^{-1}` and the dart $`e` to
$`g_{\operatorname{src}(e)} h_e g_{\operatorname{tgt}(e)}^{-1}`, as soon as these conjugated dart
elements are trivial on {lean}`T`. -/
def conjLift (g : Γ.V → H) (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H)
    (hT : ∀ e ∈ T, g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ = 1) (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
    (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c)) :
    π₁Tree 𝔸 T →* H :=
  lift (fun v => (MulAut.conj (g v)).toMonoidHom.comp (φ v))
    (fun e => g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹) hT (fun e => by simp [hrev, mul_assoc])
    (fun e c => by simp [← hrel e c, mul_assoc])

variable (g : Γ.V → H) (φ : ∀ v, 𝔸.vertexGroup v →* H) (h : Γ.E → H)
  (hT : ∀ e ∈ T, g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ = 1) (hrev : ∀ e, h (Γ.rev e) = (h e)⁻¹)
  (hrel : ∀ e c, h e * φ (Γ.tgt e) (𝔸.ω e c) * (h e)⁻¹ = φ (Γ.src e) (𝔸.α e c))

@[simp] theorem conjLift_of (v : Γ.V) (a : 𝔸.vertexGroup v) :
    conjLift g φ h hT hrev hrel (of T v a) = g v * φ v a * (g v)⁻¹ := by
  simp [conjLift]

@[simp] theorem conjLift_comp_of (v : Γ.V) :
    (conjLift g φ h hT hrev hrel).comp (of T v) = (MulAut.conj (g v) : H →* H).comp (φ v) := by
  ext a
  simp

@[simp] theorem conjLift_edge (e : Γ.E) :
    conjLift g φ h hT hrev hrel (edge T e) = g (Γ.src e) * h e * (g (Γ.tgt e))⁻¹ := by
  simp [conjLift]

end conjLift

variable (𝔸 T H) in
/-- Homomorphisms from $`\pi_1(\mathbb{A}, T)` to $`H` correspond to families of homomorphisms
$`\varphi_v` from $`A_v` to $`H` together with elements $`h_e \in H` such that $`h_e = 1` for
$`e \in T`, $`h_{\operatorname{rev}(e)} = h_e^{-1}` and
$`h_e \varphi(\omega_e c) h_e^{-1} = \varphi(\alpha_e c)`. -/
def homEquiv :
    (π₁Tree 𝔸 T →* H) ≃
      { p : (∀ v, 𝔸.vertexGroup v →* H) × (Γ.E → H) //
        (∀ e ∈ T, p.2 e = 1) ∧ (∀ e, p.2 (Γ.rev e) = (p.2 e)⁻¹) ∧
          ∀ e c, p.2 e * p.1 (Γ.tgt e) (𝔸.ω e c) * (p.2 e)⁻¹ = p.1 (Γ.src e) (𝔸.α e c) } where
  toFun f := ⟨(fun v => f.comp (of T v), fun e => f (edge T e)),
    fun e he => by simp [edge_eq_one he], fun e => by simp,
    fun e c => by
      simp only [MonoidHom.comp_apply, ← map_inv, ← map_mul, edge_mul_of_ω_mul_edge_inv]⟩
  invFun p := lift p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2
  left_inv f := hom_ext (fun v => lift_comp_of ..) (fun e => lift_edge ..)
  right_inv p := by
    ext
    · simp
    · simp

@[simp] theorem homEquiv_apply_coe (f : π₁Tree 𝔸 T →* H) :
    (homEquiv 𝔸 T H f : (∀ v, 𝔸.vertexGroup v →* H) × (Γ.E → H)) =
      (fun v => f.comp (of T v), fun e => f (edge T e)) :=
  (rfl)

@[simp] theorem homEquiv_symm_apply (p) :
    (homEquiv 𝔸 T H).symm p = lift p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2 :=
  (rfl)

variable (𝔸 T) in
/-- The group $`\pi_1(\mathbb{A}, T)` is generated by the vertex groups and the darts. -/
theorem iSup_range_of_sup_closure_range_edge :
    (⨆ v, (of (𝔸 := 𝔸) T v).range) ⊔ Subgroup.closure (Set.range (edge T)) = ⊤ := by
  have hid : lift (of T) (edge T) (fun _ => edge_eq_one) edge_rev edge_mul_of_ω_mul_edge_inv =
      MonoidHom.id (π₁Tree 𝔸 T) :=
    hom_ext (fun _ => lift_comp_of ..) fun _ => lift_edge ..
  rw [← (MonoidHom.id _).range_eq_top_of_surjective Function.surjective_id, ← hid, range_lift]

section isEmpty

/-- Over a graph without edges, the vertex groups embed in $`\pi_1(\mathbb{A}, T)`: there are no
relations. -/
theorem of_injective_of_isEmpty [IsEmpty Γ.E] (v : Γ.V) :
    Function.Injective (of T v : 𝔸.vertexGroup v →* π₁Tree 𝔸 T) := by
  have hrels : 𝔸.π₁TreeRels T = ∅ := by
    ext
    simp [π₁TreeRels]
  have hmk : Function.Injective (mk : 𝔸.π₁TreeCover →* π₁Tree 𝔸 T) :=
    (injective_iff_map_eq_one _).2 fun r hr => by
      rwa [mk_eq_one_iff, hrels, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hr
  exact hmk.comp (Monoid.Coprod.inl_injective.comp (Monoid.CoprodI.of_injective v))

variable [Unique Γ.V] [IsEmpty Γ.E]

variable (𝔸 T) in
/-- Over a graph with a single vertex and no edges, $`\pi_1(\mathbb{A}, T)` is the vertex group. -/
def vertexEquivOfIsEmpty : 𝔸.vertexGroup default ≃* π₁Tree 𝔸 T :=
  MonoidHom.toMulEquiv (of T default)
    (lift (fun v => (MulEquiv.cast (M := 𝔸.vertexGroup) (Subsingleton.elim v default)).toMonoidHom)
      isEmptyElim isEmptyElim isEmptyElim isEmptyElim)
    (MonoidHom.ext fun a => by simp)
    (hom_ext (fun v => by
        obtain rfl := Subsingleton.elim v default
        ext a
        simp)
      isEmptyElim)

@[simp] theorem vertexEquivOfIsEmpty_apply (a : 𝔸.vertexGroup default) :
    vertexEquivOfIsEmpty 𝔸 T a = of T default a :=
  (rfl)

end isEmpty

section trivialEdgeGroups

variable {O : Set Γ.E}

open Classical in
/-- The signed coordinate of a dart in the free group on the darts of {lean}`O \ T`: the generator
{lean}`e` if {lean}`e ∈ O \ T`, the inverse of the generator $`\operatorname{rev}(e)` if
{lean}`Γ.rev e ∈ O \ T`, and $`1` otherwise. For an orientation {lean}`O` and a set {lean}`T` closed
under reversal the last case is $`e \in T`, so a product of these coordinates along a path records
the darts crossed outside {lean}`T`, with signs. -/
noncomputable def dartWord (O T : Set Γ.E) (e : Γ.E) : FreeGroup ↥(O \ T) :=
  if h₁ : e ∈ O \ T then FreeGroup.of ⟨e, h₁⟩
  else if h₂ : Γ.rev e ∈ O \ T then (FreeGroup.of ⟨Γ.rev e, h₂⟩)⁻¹ else 1

@[simp] theorem dartWord_of_mem {e : Γ.E} (he : e ∈ O \ T) :
    dartWord O T e = FreeGroup.of ⟨e, he⟩ := by
  simp [dartWord, he]

@[simp] theorem dartWord_of_rev_mem {e : Γ.E} (he : e ∉ O \ T) (hr : Γ.rev e ∈ O \ T) :
    dartWord O T e = (FreeGroup.of ⟨Γ.rev e, hr⟩)⁻¹ := by
  simp [dartWord, he, hr]

@[simp] theorem dartWord_of_notMem {e : Γ.E} (he : e ∉ O \ T) (hr : Γ.rev e ∉ O \ T) :
    dartWord O T e = 1 := by
  simp [dartWord, he, hr]

/-- Reversing a dart inverts its coordinate, as soon as {lean}`O` contains no dart together with its
reverse. -/
@[simp] theorem dartWord_rev (hO : ∀ e ∈ O, Γ.rev e ∉ O) (e : Γ.E) :
    dartWord O T (Γ.rev e) = (dartWord O T e)⁻¹ := by
  by_cases he : e ∈ O \ T
  · have hr : Γ.rev e ∉ O \ T := fun h => hO e he.1 h.1
    rw [dartWord_of_rev_mem hr (by rwa [Γ.rev_rev]), dartWord_of_mem he]
    congr 2
    exact Subtype.ext (Γ.rev_rev e)
  by_cases hr : Γ.rev e ∈ O \ T
  · rw [dartWord_of_mem hr, dartWord_of_rev_mem he hr, inv_inv]
  · rw [dartWord_of_notMem hr (by rwa [Γ.rev_rev]), dartWord_of_notMem he hr, inv_one]

/-- The darts of a reversal-closed set {lean}`T` have trivial coordinate. -/
theorem dartWord_of_mem_tree (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ T) :
    dartWord O T e = 1 :=
  dartWord_of_notMem (fun h => h.2 he) (fun h => h.2 (hT e he))

/-- A dart weight compatible with reversal at {lean}`e` is recovered from the coordinate of
{lean}`e`, as soon as {lean}`e` or its reverse lies in {lean}`O \ T` or the weight of {lean}`e` is
trivial. -/
theorem freeGroupLift_dartWord {wt : Γ.E → H} {e : Γ.E} (hwt : wt (Γ.rev e) = (wt e)⁻¹)
    (he : e ∈ O \ T ∨ Γ.rev e ∈ O \ T ∨ wt e = 1) :
    FreeGroup.lift (fun x : ↥(O \ T) => wt x.val) (dartWord O T e) = wt e := by
  by_cases h₁ : e ∈ O \ T
  · simp [dartWord_of_mem h₁]
  by_cases h₂ : Γ.rev e ∈ O \ T
  · simp [dartWord_of_rev_mem h₁ h₂, hwt]
  simp [dartWord_of_notMem h₁ h₂, (he.resolve_left h₁).resolve_left h₂]

/-- The darts of a set {lean}`S` that contains no dart together with its reverse, and meets neither
{lean}`T` nor its reverse, freely generate a subgroup of $`\pi_1(\mathbb{A}, T)`. -/
theorem freeGroupLift_edge_injective {S : Set Γ.E} (hS : ∀ e ∈ S, Γ.rev e ∉ S)
    (hST : ∀ e ∈ S, e ∉ T ∧ Γ.rev e ∉ T) :
    Function.Injective (FreeGroup.lift fun x : ↥S => (edge T x.val : π₁Tree 𝔸 T)) := by
  -- Killing the vertex groups and reading off the coordinates of the darts of `S` gives a
  -- retraction onto the free group on `S`.
  have hT (e : Γ.E) (he : e ∈ T) : dartWord S T e = 1 :=
    dartWord_of_notMem (fun h => h.2 he) fun h => (hST _ h.1).2 (by rwa [Γ.rev_rev])
  let r : π₁Tree 𝔸 T →* FreeGroup ↥S := (FreeGroup.map (Set.inclusion Set.sdiff_subset)).comp
    (lift (fun _ => 1) (dartWord S T) hT (dartWord_rev hS) (by simp))
  have h : r.comp (FreeGroup.lift fun x : ↥S => edge T x.val) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun x => by simp [r, dartWord_of_mem (T := T) ⟨x.property,
        (hST _ x.property).1⟩]
  exact Function.LeftInverse.injective (g := r) (DFunLike.congr_fun h)

/-- The generator of a dart is trivial in $`\pi_1(\mathbb{A}, T)` if and only if the dart or its
reverse lies in {lean}`T`. -/
@[simp] theorem edge_eq_one_iff {e : Γ.E} : (edge T e : π₁Tree 𝔸 T) = 1 ↔ e ∈ T ∨ Γ.rev e ∈ T := by
  refine ⟨fun h => ?_, fun h => h.elim edge_eq_one edge_eq_one_of_rev_mem⟩
  by_contra! he
  -- The dart `e` alone freely generates a subgroup.
  refine FreeGroup.of_ne_one (⟨e, Set.mem_singleton e⟩ : ↥({e} : Set Γ.E))
    (freeGroupLift_edge_injective (𝔸 := 𝔸) (S := {e})
      (fun d hd hr => Γ.rev_ne d ((Set.mem_singleton_iff.1 hr).trans
        (Set.mem_singleton_iff.1 hd).symm))
      (fun d hd => by rwa [Set.mem_singleton_iff.1 hd]) ?_)
  simpa using h

/-- In $`\pi_1(\mathbb{A}, \emptyset)`, where no relation $`e = 1` is imposed, the generator of
every dart is nontrivial. -/
theorem edge_empty_ne_one (e : Γ.E) : (edge ∅ e : π₁Tree 𝔸 ∅) ≠ 1 := by
  simp

/-- Read back in $`\pi_1(\mathbb{A}, T)`, the dart word of {lean}`e` is {lean}`e`, as soon as
{lean}`O` contains a dart of every geometric edge. -/
private theorem freeGroupLift_edge_dartWord (hO : ∀ e, e ∈ O ∨ Γ.rev e ∈ O) (e : Γ.E) :
    FreeGroup.lift (fun x : ↥(O \ T) => (edge T x.val : π₁Tree 𝔸 T)) (dartWord O T e) = edge T e :=
  freeGroupLift_dartWord (edge_rev e) <| by
    have := hO e
    simp only [Set.mem_sdiff, edge_eq_one_iff]
    tauto

variable (𝔸 T O) in
/-- The homomorphism from the free product of the vertex groups and of the free group on the darts
of {lean}`O` outside {lean}`T` to $`\pi_1(\mathbb{A}, T)`: the inclusions of the vertex groups, and
the dart $`e` on the generator $`e`. -/
def ofCoprod :
    Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup ↥(O \ T)) →* π₁Tree 𝔸 T :=
  Monoid.Coprod.lift (Monoid.CoprodI.lift (of T)) (FreeGroup.lift fun y => edge T y.val)

theorem ofCoprod_def :
    ofCoprod 𝔸 T O =
      Monoid.Coprod.lift (Monoid.CoprodI.lift (of T)) (FreeGroup.lift fun y => edge T y.val) :=
  (rfl)

@[simp] theorem ofCoprod_inl (x : Monoid.CoprodI 𝔸.vertexGroup) :
    ofCoprod 𝔸 T O (Monoid.Coprod.inl x) = Monoid.CoprodI.lift (of T) x :=
  Monoid.Coprod.lift_apply_inl ..

@[simp] theorem ofCoprod_inr (w : FreeGroup ↥(O \ T)) :
    ofCoprod 𝔸 T O (Monoid.Coprod.inr w) = FreeGroup.lift (fun y => edge T y.val) w :=
  Monoid.Coprod.lift_apply_inr ..

@[simp] theorem ofCoprod_comp_inl :
    (ofCoprod 𝔸 T O).comp Monoid.Coprod.inl = Monoid.CoprodI.lift (of T) :=
  Monoid.Coprod.lift_comp_inl ..

@[simp] theorem ofCoprod_comp_inr :
    (ofCoprod 𝔸 T O).comp Monoid.Coprod.inr = FreeGroup.lift fun y => edge T y.val :=
  Monoid.Coprod.lift_comp_inr ..

/-- $`\pi_1(\mathbb{A}, T)` is generated by the vertex groups and by the darts of {lean}`O \ T` as
soon as {lean}`O` contains a dart of every geometric edge: every other dart is trivial or the
inverse of one of them. -/
theorem ofCoprod_surjective (hO : ∀ e, e ∈ O ∨ Γ.rev e ∈ O) :
    Function.Surjective (ofCoprod 𝔸 T O) := by
  have h : (ofCoprod 𝔸 T O).comp
      (Monoid.Coprod.map (.id _) (FreeGroup.lift (dartWord O T))) = mk := by
    ext
    · simp [of]
    · simpa [edge] using freeGroupLift_edge_dartWord hO _
  intro x
  obtain ⟨r, rfl⟩ := mk_surjective x
  exact ⟨_, DFunLike.congr_fun h r⟩

variable (𝔸) in
/-- With trivial edge groups, the fundamental group relative to a reversal-closed set {lean}`T` of
darts is the free product of the vertex groups and of the free group on the darts of an orientation
{lean}`O` outside {lean}`T`: $`A_v` goes to its factor and the dart $`e \in O \setminus T` to the
generator $`e`. -/
noncomputable def equivCoprodFreeGroup [∀ y, Subsingleton (𝔸.edgeGroup y)]
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) :
    π₁Tree 𝔸 T ≃* Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup ↥(O \ T)) :=
  -- A dart goes to its dart word: with trivial edge groups the relations
  -- `e ω_e(c) e⁻¹ = α_e(c)` are `1 = 1`.
  MonoidHom.toMulEquiv
    (lift (fun v => Monoid.Coprod.inl.comp Monoid.CoprodI.of)
      (fun e => Monoid.Coprod.inr (dartWord O T e))
      (fun _ he => by simp [dartWord_of_mem_tree hT he])
      (fun e => by simp [dartWord_rev (hO.rev_notMem_of_mem _)])
      (fun _ c => by simp [Subsingleton.elim c 1]))
    (ofCoprod 𝔸 T O)
    (by ext <;> simp [freeGroupLift_edge_dartWord hO.mem_or_rev_mem])
    (by ext <;> simp)

@[simp] theorem equivCoprodFreeGroup_of [∀ y, Subsingleton (𝔸.edgeGroup y)]
    (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) (v : Γ.V) (a : 𝔸.vertexGroup v) :
    equivCoprodFreeGroup 𝔸 hO hT (of T v a) = Monoid.Coprod.inl (Monoid.CoprodI.of a) := by
  simp [equivCoprodFreeGroup]

/-- The free-product coordinate of a dart generator is the signed coordinate of the dart in the
free factor. -/
theorem equivCoprodFreeGroup_edge_eq_dartWord [∀ y, Subsingleton (𝔸.edgeGroup y)]
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) :
    equivCoprodFreeGroup 𝔸 hO hT (edge T e) = Monoid.Coprod.inr (dartWord O T e) := by
  simp [equivCoprodFreeGroup]

@[simp] theorem equivCoprodFreeGroup_edge [∀ y, Subsingleton (𝔸.edgeGroup y)]
    (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ O \ T) :
    equivCoprodFreeGroup 𝔸 hO hT (edge T e) = Monoid.Coprod.inr (FreeGroup.of ⟨e, he⟩) := by
  rw [equivCoprodFreeGroup_edge_eq_dartWord, dartWord_of_mem he]

@[simp] theorem equivCoprodFreeGroup_symm_apply [∀ y, Subsingleton (𝔸.edgeGroup y)]
    (hO : Γ.IsOrientation O) (hT : ∀ e ∈ T, Γ.rev e ∈ T)
    (x : Monoid.Coprod (Monoid.CoprodI 𝔸.vertexGroup) (FreeGroup ↥(O \ T))) :
    (equivCoprodFreeGroup 𝔸 hO hT).symm x = ofCoprod 𝔸 T O x :=
  (rfl)

variable (𝔸) in
/-- With trivial edge groups, {name}`ofCoprod` is a bijection from the free product of the vertex
groups and of the free group on the darts of an orientation {lean}`O` outside a reversal-closed
{lean}`T` onto $`\pi_1(\mathbb{A}, T)`. -/
theorem ofCoprod_bijective [∀ y, Subsingleton (𝔸.edgeGroup y)] (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) : Function.Bijective (ofCoprod 𝔸 T O) :=
  (equivCoprodFreeGroup 𝔸 hO hT).symm.bijective

end trivialEdgeGroups

section trivialVertexGroups

variable [∀ v, Subsingleton (𝔸.vertexGroup v)] {O : Set Γ.E}

variable (𝔸) in
/-- A graph of groups with trivial vertex groups, relative to a set {lean}`T` of darts closed under
reversal, has fundamental group free on the darts of {lean}`O \ T` for any orientation {lean}`O`;
the dart $`e \in O \setminus T` corresponds to the generator $`e`. When {lean}`T` is a maximal tree,
{lean}`O \ T` is the set of positively oriented edges outside the tree. For the rose with petals
{name}`α`, the maximal tree is {lean}`(∅ : Set Γ.E)` and the positive darts
$`\{(a, b) \mid b = \mathrm{true}\}` form an orientation, giving a free group on the petals. -/
noncomputable def equivFreeGroup (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) : π₁Tree 𝔸 T ≃* FreeGroup ↥(O \ T) :=
  MonoidHom.toMulEquiv
    (lift (fun _ => 1) (dartWord O T) (fun _ => dartWord_of_mem_tree hT)
      (dartWord_rev (hO.rev_notMem_of_mem _))
      (fun _ _ => by simp))
    (FreeGroup.lift fun x => edge T x.val)
    (hom_ext (fun v => MonoidHom.ext fun a => by simp [Subsingleton.elim a 1]) fun e => by
      simpa using freeGroupLift_edge_dartWord hO.mem_or_rev_mem e)
    (FreeGroup.ext_hom _ _ fun x => by simp)

/-- The free-group coordinate of a dart generator is the signed coordinate of the dart. -/
theorem equivFreeGroup_edge_eq_dartWord (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) (e : Γ.E) : equivFreeGroup 𝔸 hO hT (edge T e) = dartWord O T e := by
  simp [equivFreeGroup]

@[simp] theorem equivFreeGroup_edge (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) {e : Γ.E} (he : e ∈ O \ T) :
    equivFreeGroup 𝔸 hO hT (edge T e) = FreeGroup.of ⟨e, he⟩ := by
  rw [equivFreeGroup_edge_eq_dartWord, dartWord_of_mem he]

@[simp] theorem equivFreeGroup_symm_of (hO : Γ.IsOrientation O)
    (hT : ∀ e ∈ T, Γ.rev e ∈ T) (x : ↥(O \ T)) :
    (equivFreeGroup 𝔸 hO hT).symm (FreeGroup.of x) = edge T x.val := by
  simp [equivFreeGroup]

end trivialVertexGroups

end π₁Tree

end GraphOfGroups

end TauCeti

namespace TauCeti.GraphOfGroups.π₁Tree

variable {α : Type v} (𝔸 : GraphOfGroups.{0, v, w, x} (SerreGraph.rose α))
  [∀ a, Subsingleton (𝔸.vertexGroup a)] (T : Set (SerreGraph.rose α).E) [IsEmpty T]

/-- The positive darts of a rose outside an empty set of darts are its petals. -/
private def rosePositiveDartEquiv : ↥({e : (SerreGraph.rose α).E | e.2 = true} \ T) ≃ α where
  toFun e := e.val.1
  invFun a := ⟨(a, true), rfl, fun h => IsEmpty.false (⟨_, h⟩ : T)⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hb, -⟩
    obtain rfl : b = true := hb
    rfl
  right_inv _ := rfl

/-- A graph of groups with trivial vertex groups over the rose with petals {name}`α` has fundamental
group, relative to its maximal tree, free on the petals: the positive dart {forward_lean}`(a, true)`
of the petal $`a` corresponds to the generator $`a`. The maximal tree of a rose has no darts, so
this is stated for any empty set {lean}`T` of darts, such as $`\emptyset` or the darts of a spanning
tree. For the rose with $`n` petals this is the free group of rank $`n`. -/
noncomputable def roseEquivFreeGroup : π₁Tree 𝔸 T ≃* FreeGroup α :=
  (equivFreeGroup 𝔸 (SerreGraph.rose_isOrientation α) fun e he =>
    isEmptyElim (⟨e, he⟩ : T)).trans (FreeGroup.freeGroupCongr (rosePositiveDartEquiv T))

@[simp] theorem roseEquivFreeGroup_edge_true (a : α) :
    roseEquivFreeGroup 𝔸 T (edge T (a, true)) = FreeGroup.of a := by
  have ha : ((a, true) : (SerreGraph.rose α).E) ∈ {e : (SerreGraph.rose α).E | e.2 = true} \ T :=
    ⟨rfl, fun h => IsEmpty.false (⟨_, h⟩ : T)⟩
  simp [roseEquivFreeGroup, equivFreeGroup_edge _ _ ha, rosePositiveDartEquiv]

@[simp] theorem roseEquivFreeGroup_edge_false (a : α) :
    roseEquivFreeGroup 𝔸 T (edge T (a, false)) = (FreeGroup.of a)⁻¹ := by
  rw [← roseEquivFreeGroup_edge_true 𝔸 T, ← map_inv]
  exact congrArg _ (edge_rev (𝔸 := 𝔸) (T := T) (a, true))

@[simp] theorem roseEquivFreeGroup_symm_of (a : α) :
    (roseEquivFreeGroup 𝔸 T).symm (FreeGroup.of a) = edge T (a, true) := by
  rw [MulEquiv.symm_apply_eq, roseEquivFreeGroup_edge_true]

end TauCeti.GraphOfGroups.π₁Tree
