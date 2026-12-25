/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-graphs of groups

A pre-graph of groups $`\mathbb{A}` over a Serre graph $`\Gamma` is the data of a
{name}`TauCeti.GraphOfGroups` without the injectivity requirement on the boundary homomorphisms: it
attaches a group $`A_v` to each vertex $`v`, a group $`A_e` to each geometric edge $`e`, and an
arbitrary group homomorphism $`\omega_e : A_e \to A_{\operatorname{tgt}(e)}` to each dart $`e`,
with $`\alpha_e := \omega_{\operatorname{rev}(e)}`, a homomorphism from $`A_e` to
$`A_{\operatorname{src}(e)}`.

Non-injective boundary homomorphisms arise naturally from graphs of spaces whose edge maps are not
$`\pi_1`-injective, such as gluing two solid tori along their boundary tori to obtain $`S^3` or
$`S^1 \times S^2`. Every {name}`TauCeti.GraphOfGroups` embeds into
{forward (full := TauCeti.PreGraphOfGroups)}`PreGraphOfGroups` via
{forward (full := TauCeti.PreGraphOfGroups.ofGraphOfGroups)}`ofGraphOfGroups`, and a pre-graph of
groups whose edge homomorphisms are all injective lifts back via
{forward (full := TauCeti.PreGraphOfGroups.toGraphOfGroups)}`toGraphOfGroups`.

This file also develops morphisms, isomorphisms, twisted morphisms (Bass's morphisms over the
identity of $`\Gamma` without injectivity, conjugating the boundary homomorphisms by vertex elements
$`\gamma_e \in B_{\operatorname{tgt}(e)}`), and twisted isomorphisms, together with the one-edge
examples {forward (full := TauCeti.PreGraphOfGroups.segment)}`segment` and
{forward (full := TauCeti.PreGraphOfGroups.loop)}`loop`.

## Main definitions

* {forward}`TauCeti.PreGraphOfGroups`: a graph of groups without injectivity of boundary
  homomorphisms.
* {forward}`TauCeti.PreGraphOfGroups.α`: the boundary homomorphism $`\alpha_e` from $`A_e` to
  $`A_{\operatorname{src}(e)}`.
* {forward}`TauCeti.PreGraphOfGroups.ofGraphOfGroups`,
  {forward}`TauCeti.PreGraphOfGroups.toGraphOfGroups`: conversion between
  {forward_lean (ns := TauCeti.PreGraphOfGroups.TwistedHom)}`GraphOfGroups` and
  {forward (full := TauCeti.PreGraphOfGroups)}`PreGraphOfGroups`.
* {forward}`TauCeti.PreGraphOfGroups.Hom`, {forward}`TauCeti.PreGraphOfGroups.Iso`: morphisms and
  isomorphisms of pre-graphs of groups over the identity of $`\Gamma`.
* {forward}`TauCeti.PreGraphOfGroups.TwistedHom`, {forward}`TauCeti.PreGraphOfGroups.TwistedIso`:
  twisted morphisms and twisted isomorphisms over the identity of $`\Gamma`.
* {forward}`TauCeti.PreGraphOfGroups.segment`, {forward}`TauCeti.PreGraphOfGroups.loop`: the
  one-edge pre-graphs of groups for amalgamated products and generalized HNN extensions.

## References

* H. Bass, _Covering theory for graphs of groups_, J. Pure Appl. Algebra 89 (1993), §2.
* R. Geoghegan, _Topological Methods in Group Theory_, Graduate Texts in Mathematics 243,
  Springer, 2008, Appendix to Section 6.2.
-/

public section

universe u v w x w₁ x₁ w₂ x₂ w₃ x₃

namespace TauCeti

/-- A pre-graph of groups over a Serre graph {lean}`Γ`: a group $`A_v` for each vertex, a group
$`A_e` for each geometric edge, and for each dart $`e` an arbitrary homomorphism
$`\omega_e` from $`A_e` to $`A_{\operatorname{tgt}(e)}`. -/
structure PreGraphOfGroups (Γ : SerreGraph.{u, v}) where
  /-- The vertex group $`A_v`. -/
  vertexGroup : Γ.V → Type w
  /-- The group structure on the vertex groups. -/
  [instGroupVertexGroup : ∀ a, Group (vertexGroup a)]
  /-- The edge group of a geometric edge. -/
  edgeGroup : Γ.GeomEdge → Type x
  /-- The group structure on the edge groups. -/
  [instGroupEdgeGroup : ∀ y, Group (edgeGroup y)]
  /-- The boundary homomorphism $`\omega_e` from $`A_e` to $`A_{\operatorname{tgt}(e)}` of a dart.
-/
  ω : ∀ e : Γ.E, edgeGroup (Γ.toGeomEdge e) →* vertexGroup (Γ.tgt e)

namespace PreGraphOfGroups

attribute [instance] instGroupVertexGroup instGroupEdgeGroup

variable {Γ : SerreGraph.{u, v}} (𝔸 : PreGraphOfGroups.{u, v, w, x} Γ)

/-- The boundary homomorphism $`\alpha_e` from $`A_e` to $`A_{\operatorname{src}(e)}` of a dart: the
map $`\omega_{\operatorname{rev}(e)}`, read through $`A_{\operatorname{rev}(e)} = A_e` and
$`\operatorname{tgt}(\operatorname{rev}(e)) = \operatorname{src}(e)`. -/
def α (e : Γ.E) : 𝔸.edgeGroup (Γ.toGeomEdge e) →* 𝔸.vertexGroup (Γ.src e) :=
  ((MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e)).toMonoidHom.comp (𝔸.ω (Γ.rev e))).comp
    (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm).toMonoidHom

theorem α_apply (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    𝔸.α e c = MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e)
      (𝔸.ω (Γ.rev e) (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c)) :=
  (rfl)

/-- {name}`ω` commutes with transport along an equality of darts $`e = e'`. -/
theorem ω_cast {e e' : Γ.E} (he : e = e') (h₁ : Γ.tgt e = Γ.tgt e')
    (h₂ : Γ.toGeomEdge e = Γ.toGeomEdge e') (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    MulEquiv.cast (M := 𝔸.vertexGroup) h₁ (𝔸.ω e c) =
      𝔸.ω e' (MulEquiv.cast (M := 𝔸.edgeGroup) h₂ c) := by
  subst he
  simp only [MulEquiv.cast_apply, cast_eq]

/-- The map {name}`α` of a reversed dart is {name}`ω` of the dart:
$`\alpha_{\operatorname{rev}(e)} = \omega_e`. -/
@[simp] theorem α_rev_apply (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e))) :
    𝔸.α (Γ.rev e) c = 𝔸.ω e (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c) := by
  rw [α_apply]
  refine (𝔸.ω_cast (Γ.rev_rev e) (Γ.tgt_rev (Γ.rev e))
    (congrArg Γ.toGeomEdge (Γ.rev_rev e)) _).trans ?_
  simp only [MulEquiv.cast_apply, cast_cast]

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
  -- `src (rev e)` and `tgt e` agree definitionally, so the remaining cast on `A_{tgt e}` is `rfl`.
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

/-! ### Comparison with {name}`GraphOfGroups` -/

/-- A {name}`GraphOfGroups` viewed as a {name}`PreGraphOfGroups` by forgetting injectivity of the
boundary maps. Exposed at instance reducibility so vertex and edge groups and {name}`ω` agree
definitionally without extra casts. -/
@[expose, instance_reducible] def ofGraphOfGroups (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    PreGraphOfGroups.{u, v, w, x} Γ where
  vertexGroup := 𝔸.vertexGroup
  edgeGroup := 𝔸.edgeGroup
  ω := 𝔸.ω

/-- A {name}`PreGraphOfGroups` whose boundary maps are all injective, promoted to a
{name}`GraphOfGroups`. Exposed at instance reducibility so vertex and edge groups and {name}`ω`
agree definitionally. -/
@[expose, instance_reducible] def toGraphOfGroups (hω : ∀ e, Function.Injective (𝔸.ω e)) :
    GraphOfGroups.{u, v, w, x} Γ where
  vertexGroup := 𝔸.vertexGroup
  edgeGroup := 𝔸.edgeGroup
  ω := 𝔸.ω
  ω_injective := hω

@[simp] theorem ofGraphOfGroups_ω (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (e : Γ.E) :
    (ofGraphOfGroups 𝔸).ω e = 𝔸.ω e :=
  (rfl)

@[simp] theorem toGraphOfGroups_ω (hω : ∀ e, Function.Injective (𝔸.ω e)) (e : Γ.E) :
    (𝔸.toGraphOfGroups hω).ω e = 𝔸.ω e :=
  (rfl)

@[simp] theorem ofGraphOfGroups_α (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (e : Γ.E) :
    (ofGraphOfGroups 𝔸).α e = 𝔸.α e := by
  ext c
  rw [α_apply, GraphOfGroups.α_apply, ofGraphOfGroups_ω]

@[simp] theorem toGraphOfGroups_α (hω : ∀ e, Function.Injective (𝔸.ω e)) (e : Γ.E) :
    (𝔸.toGraphOfGroups hω).α e = 𝔸.α e := by
  ext c
  rw [GraphOfGroups.α_apply, α_apply, toGraphOfGroups_ω]

@[simp] theorem ofGraphOfGroups_toGraphOfGroups (hω : ∀ e, Function.Injective (𝔸.ω e)) :
    ofGraphOfGroups (𝔸.toGraphOfGroups hω) = 𝔸 :=
  rfl

@[simp] theorem toGraphOfGroups_ofGraphOfGroups (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (hω : ∀ e, Function.Injective ((ofGraphOfGroups 𝔸).ω e) := 𝔸.ω_injective) :
    (ofGraphOfGroups 𝔸).toGraphOfGroups hω = 𝔸 :=
  rfl

/-! ### Morphisms and isomorphisms over the identity of $`\Gamma` -/

/-- A morphism of pre-graphs of groups over the identity of {lean}`Γ`: vertex and edge group
homomorphisms commuting strictly with {name}`ω` (and hence with {name}`α`). -/
@[ext] structure Hom (𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ)
    (𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ) where
  /-- The homomorphisms of vertex groups $`\varphi_v` from $`A_v` to $`B_v`. -/
  vertexHom : ∀ v, 𝔸.vertexGroup v →* 𝔹.vertexGroup v
  /-- The homomorphisms of edge groups $`\varphi_y` from $`A_y` to $`B_y`. -/
  edgeHom : ∀ y, 𝔸.edgeGroup y →* 𝔹.edgeGroup y
  /-- Compatibility with $`\omega_e`:
  $`\varphi_{\operatorname{tgt}(e)}(\omega_e(c)) = \omega'_e(\varphi_{[e]}(c))`. -/
  vertexHom_ω : ∀ e c,
    vertexHom (Γ.tgt e) (𝔸.ω e c) = 𝔹.ω e (edgeHom (Γ.toGeomEdge e) c)

namespace Hom

variable {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ} {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ}
  {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

variable (𝔸) in
/-- The identity morphism of a pre-graph of groups. -/
protected def id : Hom 𝔸 𝔸 where
  vertexHom _ := MonoidHom.id _
  edgeHom _ := MonoidHom.id _
  vertexHom_ω _ _ := rfl

/-- Composition of morphisms of pre-graphs of groups over the identity of {lean}`Γ`. -/
def comp (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) : Hom 𝔸 ℂ where
  vertexHom v := (G.vertexHom v).comp (F.vertexHom v)
  edgeHom y := (G.edgeHom y).comp (F.edgeHom y)
  vertexHom_ω e c := by simp [F.vertexHom_ω, G.vertexHom_ω]

@[simp] theorem id_vertexHom (v : Γ.V) : (Hom.id 𝔸).vertexHom v = MonoidHom.id _ := (rfl)

@[simp] theorem id_edgeHom (y : Γ.GeomEdge) : (Hom.id 𝔸).edgeHom y = MonoidHom.id _ := (rfl)

@[simp] theorem comp_vertexHom (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) (v : Γ.V) :
    (G.comp F).vertexHom v = (G.vertexHom v).comp (F.vertexHom v) := (rfl)

@[simp] theorem comp_edgeHom (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) (y : Γ.GeomEdge) :
    (G.comp F).edgeHom y = (G.edgeHom y).comp (F.edgeHom y) := (rfl)

@[simp] theorem id_comp (F : Hom 𝔸 𝔹) : (Hom.id 𝔹).comp F = F := by
  ext <;> rfl

@[simp] theorem comp_id (F : Hom 𝔸 𝔹) : F.comp (Hom.id 𝔸) = F := by
  ext <;> rfl

theorem comp_assoc {𝔻 : PreGraphOfGroups Γ} (H : Hom ℂ 𝔻) (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext <;> rfl

end Hom

/-- An isomorphism of pre-graphs of groups over the identity of {lean}`Γ`: componentwise
{name}`MulEquiv`s commuting with {name}`ω`. -/
@[ext] structure Iso (𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ)
    (𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ) where
  /-- The isomorphisms of vertex groups from $`A_v` to $`B_v`. -/
  vertexEquiv : ∀ v, 𝔸.vertexGroup v ≃* 𝔹.vertexGroup v
  /-- The isomorphisms of edge groups from $`A_y` to $`B_y`. -/
  edgeEquiv : ∀ y, 𝔸.edgeGroup y ≃* 𝔹.edgeGroup y
  /-- Compatibility with $`\omega_e`. -/
  vertexEquiv_ω : ∀ e c,
    vertexEquiv (Γ.tgt e) (𝔸.ω e c) = 𝔹.ω e (edgeEquiv (Γ.toGeomEdge e) c)

namespace Iso

variable {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ} {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ}
  {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

/-- Forget the inverses to obtain a morphism of pre-graphs of groups. -/
def toHom (F : Iso 𝔸 𝔹) : Hom 𝔸 𝔹 where
  vertexHom v := (F.vertexEquiv v).toMonoidHom
  edgeHom y := (F.edgeEquiv y).toMonoidHom
  vertexHom_ω := F.vertexEquiv_ω

@[simp] theorem toHom_vertexHom (F : Iso 𝔸 𝔹) (v : Γ.V) :
    F.toHom.vertexHom v = (F.vertexEquiv v).toMonoidHom := (rfl)

@[simp] theorem toHom_edgeHom (F : Iso 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.toHom.edgeHom y = (F.edgeEquiv y).toMonoidHom := (rfl)

variable (𝔸) in
/-- The identity isomorphism of a pre-graph of groups. -/
protected def refl : Iso 𝔸 𝔸 where
  vertexEquiv _ := MulEquiv.refl _
  edgeEquiv _ := MulEquiv.refl _
  vertexEquiv_ω _ _ := rfl

/-- The inverse of an isomorphism of pre-graphs of groups. -/
def symm (F : Iso 𝔸 𝔹) : Iso 𝔹 𝔸 where
  vertexEquiv v := (F.vertexEquiv v).symm
  edgeEquiv y := (F.edgeEquiv y).symm
  vertexEquiv_ω e c := by
    apply (F.vertexEquiv (Γ.tgt e)).injective
    simp [F.vertexEquiv_ω]

/-- Composition of isomorphisms of pre-graphs of groups. -/
def trans (F : Iso 𝔸 𝔹) (G : Iso 𝔹 ℂ) : Iso 𝔸 ℂ where
  vertexEquiv v := (F.vertexEquiv v).trans (G.vertexEquiv v)
  edgeEquiv y := (F.edgeEquiv y).trans (G.edgeEquiv y)
  vertexEquiv_ω e c := by simp [F.vertexEquiv_ω, G.vertexEquiv_ω]

@[simp] theorem refl_vertexEquiv (v : Γ.V) :
    (Iso.refl 𝔸).vertexEquiv v = MulEquiv.refl _ := (rfl)

@[simp] theorem refl_edgeEquiv (y : Γ.GeomEdge) :
    (Iso.refl 𝔸).edgeEquiv y = MulEquiv.refl _ := (rfl)

@[simp] theorem symm_vertexEquiv (F : Iso 𝔸 𝔹) (v : Γ.V) :
    F.symm.vertexEquiv v = (F.vertexEquiv v).symm := (rfl)

@[simp] theorem symm_edgeEquiv (F : Iso 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.symm.edgeEquiv y = (F.edgeEquiv y).symm := (rfl)

@[simp] theorem trans_vertexEquiv (F : Iso 𝔸 𝔹) (G : Iso 𝔹 ℂ) (v : Γ.V) :
    (F.trans G).vertexEquiv v = (F.vertexEquiv v).trans (G.vertexEquiv v) := (rfl)

@[simp] theorem trans_edgeEquiv (F : Iso 𝔸 𝔹) (G : Iso 𝔹 ℂ) (y : Γ.GeomEdge) :
    (F.trans G).edgeEquiv y = (F.edgeEquiv y).trans (G.edgeEquiv y) := (rfl)

@[simp] theorem toHom_refl : (Iso.refl 𝔸).toHom = Hom.id 𝔸 := by
  ext <;> rfl

@[simp] theorem toHom_trans (F : Iso 𝔸 𝔹) (G : Iso 𝔹 ℂ) :
    (F.trans G).toHom = G.toHom.comp F.toHom := by
  ext <;> rfl

@[simp] theorem symm_symm (F : Iso 𝔸 𝔹) : F.symm.symm = F := by
  ext <;> rfl

@[simp] theorem symm_comp_toHom (F : Iso 𝔸 𝔹) : F.symm.toHom.comp F.toHom = Hom.id 𝔸 := by
  ext <;> simp

@[simp] theorem toHom_comp_symm (F : Iso 𝔸 𝔹) : F.toHom.comp F.symm.toHom = Hom.id 𝔹 := by
  ext <;> simp

end Iso

/-! ### Twisted morphisms and twisted isomorphisms over the identity of $`\Gamma` -/

/-- A twisted morphism of pre-graphs of groups over the identity of {lean}`Γ`: homomorphisms
$`\varphi_v` from $`A_v` to $`B_v` and $`\varphi_y` from $`A_y` to $`B_y` together with twisting
elements $`\gamma_e \in B_{\operatorname{tgt}(e)}` such that
$`\varphi_{\operatorname{tgt}(e)}(\omega_e(c)) = \gamma_e \cdot \omega'_e(\varphi_{[e]}(c)) \cdot \gamma_e^{-1}`.
-/
@[ext] structure TwistedHom (𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ)
    (𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ) where
  /-- The homomorphisms of vertex groups $`\varphi_v` from $`A_v` to $`B_v`. -/
  vertexHom : ∀ v, 𝔸.vertexGroup v →* 𝔹.vertexGroup v
  /-- The homomorphisms of edge groups $`\varphi_y` from $`A_y` to $`B_y`. -/
  edgeHom : ∀ y, 𝔸.edgeGroup y →* 𝔹.edgeGroup y
  /-- The twisting element $`\gamma_e \in B_{\operatorname{tgt}(e)}` of a dart {lean}`e`. -/
  twist : ∀ e : Γ.E, 𝔹.vertexGroup (Γ.tgt e)
  /-- Compatibility with $`\omega_e` up to conjugation by $`\gamma_e`. -/
  vertexHom_ω : ∀ e c, vertexHom (Γ.tgt e) (𝔸.ω e c) =
    twist e * 𝔹.ω e (edgeHom (Γ.toGeomEdge e) c) * (twist e)⁻¹

namespace TwistedHom

variable {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ} {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ}
  {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

/-- Vertex homomorphisms of a twisted morphism commute with transport along an equality of
vertices. -/
theorem vertexHom_cast (F : TwistedHom 𝔸 𝔹) {u v : Γ.V} (h : u = v) (a : 𝔸.vertexGroup u) :
    F.vertexHom v (MulEquiv.cast (M := 𝔸.vertexGroup) h a) =
      MulEquiv.cast (M := 𝔹.vertexGroup) h (F.vertexHom u a) := by
  subst h
  rfl

/-- Edge homomorphisms of a twisted morphism commute with transport along an equality of
geometric edges. -/
theorem edgeHom_cast (F : TwistedHom 𝔸 𝔹) {y z : Γ.GeomEdge} (h : y = z) (c : 𝔸.edgeGroup y) :
    F.edgeHom z (MulEquiv.cast (M := 𝔸.edgeGroup) h c) =
      MulEquiv.cast (M := 𝔹.edgeGroup) h (F.edgeHom y c) := by
  subst h
  rfl

/-- Compatibility of a twisted morphism with $`\alpha_e`, up to conjugation by
$`\gamma_{\operatorname{rev}(e)}` transported along
$`\operatorname{tgt}(\operatorname{rev}(e)) = \operatorname{src}(e)`. -/
theorem vertexHom_α (F : TwistedHom 𝔸 𝔹) (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    F.vertexHom (Γ.src e) (𝔸.α e c) =
      MulEquiv.cast (M := 𝔹.vertexGroup) (Γ.tgt_rev e) (F.twist (Γ.rev e)) *
        𝔹.α e (F.edgeHom (Γ.toGeomEdge e) c) *
        (MulEquiv.cast (M := 𝔹.vertexGroup) (Γ.tgt_rev e) (F.twist (Γ.rev e)))⁻¹ := by
  have h := F.vertexHom_ω (Γ.rev e)
    (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c)
  rw [𝔸.ω_rev_apply, F.vertexHom_cast, F.edgeHom_cast, 𝔹.ω_rev_apply] at h
  have h' := congrArg (MulEquiv.cast (M := 𝔹.vertexGroup) (Γ.tgt_rev e)) h
  simpa only [map_mul, map_inv, MulEquiv.cast_apply, cast_cast, cast_eq] using h'

variable (𝔸) in
/-- The identity twisted morphism, with trivial twisting elements. -/
protected def id : TwistedHom 𝔸 𝔸 where
  vertexHom _ := MonoidHom.id _
  edgeHom _ := MonoidHom.id _
  twist _ := 1
  vertexHom_ω _ _ := by simp

/-- Composition of twisted morphisms: the composite of $`(\varphi, \gamma)` and $`(\psi, \gamma')`
has twisting elements $`\psi_{\operatorname{tgt}(e)}(\gamma_e) \cdot \gamma'_e`. -/
def comp (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹) : TwistedHom 𝔸 ℂ where
  vertexHom v := (G.vertexHom v).comp (F.vertexHom v)
  edgeHom y := (G.edgeHom y).comp (F.edgeHom y)
  twist e := G.vertexHom (Γ.tgt e) (F.twist e) * G.twist e
  vertexHom_ω e c := by
    simp only [MonoidHom.comp_apply, F.vertexHom_ω, map_mul, map_inv, G.vertexHom_ω,
      mul_inv_rev, mul_assoc]

@[simp] theorem id_vertexHom (v : Γ.V) : (TwistedHom.id 𝔸).vertexHom v = MonoidHom.id _ := (rfl)

@[simp] theorem id_edgeHom (y : Γ.GeomEdge) : (TwistedHom.id 𝔸).edgeHom y = MonoidHom.id _ := (rfl)

@[simp] theorem id_twist (e : Γ.E) : (TwistedHom.id 𝔸).twist e = 1 := (rfl)

@[simp] theorem comp_vertexHom (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹) (v : Γ.V) :
    (G.comp F).vertexHom v = (G.vertexHom v).comp (F.vertexHom v) := (rfl)

@[simp] theorem comp_edgeHom (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹) (y : Γ.GeomEdge) :
    (G.comp F).edgeHom y = (G.edgeHom y).comp (F.edgeHom y) := (rfl)

@[simp] theorem comp_twist (G : TwistedHom 𝔹 ℂ) (F : TwistedHom 𝔸 𝔹) (e : Γ.E) :
    (G.comp F).twist e = G.vertexHom (Γ.tgt e) (F.twist e) * G.twist e := (rfl)

@[simp] theorem id_comp (F : TwistedHom 𝔸 𝔹) : (TwistedHom.id 𝔹).comp F = F := by
  ext <;> simp

@[simp] theorem comp_id (F : TwistedHom 𝔸 𝔹) : F.comp (TwistedHom.id 𝔸) = F := by
  ext <;> simp

theorem comp_assoc {𝔻 : PreGraphOfGroups Γ} (H : TwistedHom ℂ 𝔻) (G : TwistedHom 𝔹 ℂ)
    (F : TwistedHom 𝔸 𝔹) : (H.comp G).comp F = H.comp (G.comp F) := by
  ext <;> simp [mul_assoc]

end TwistedHom

/-- View a strict morphism as a twisted morphism with trivial twisting elements. -/
def Hom.toTwistedHom {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Hom 𝔸 𝔹) : TwistedHom 𝔸 𝔹 where
  vertexHom := F.vertexHom
  edgeHom := F.edgeHom
  twist _ := 1
  vertexHom_ω e c := by simp [F.vertexHom_ω]

@[simp] theorem Hom.toTwistedHom_vertexHom {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Hom 𝔸 𝔹) (v : Γ.V) :
    F.toTwistedHom.vertexHom v = F.vertexHom v := (rfl)

@[simp] theorem Hom.toTwistedHom_edgeHom {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Hom 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.toTwistedHom.edgeHom y = F.edgeHom y := (rfl)

@[simp] theorem Hom.toTwistedHom_twist {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Hom 𝔸 𝔹) (e : Γ.E) :
    F.toTwistedHom.twist e = 1 := (rfl)

@[simp] theorem Hom.toTwistedHom_id :
    (Hom.id 𝔸).toTwistedHom = TwistedHom.id 𝔸 := by
  ext <;> rfl

@[simp] theorem Hom.toTwistedHom_comp {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}
    (G : Hom 𝔹 ℂ) (F : Hom 𝔸 𝔹) :
    (G.comp F).toTwistedHom = G.toTwistedHom.comp F.toTwistedHom := by
  ext <;> simp

/-- A morphism of pre-graphs of groups also commutes with the boundary maps $`\alpha_e`. -/
theorem Hom.vertexHom_α {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Hom 𝔸 𝔹) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    F.vertexHom (Γ.src e) (𝔸.α e c) = 𝔹.α e (F.edgeHom (Γ.toGeomEdge e) c) := by
  simpa [map_one] using F.toTwistedHom.vertexHom_α e c

/-- An isomorphism of pre-graphs of groups commutes with $`\alpha_e`. -/
theorem Iso.vertexEquiv_α {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    F.vertexEquiv (Γ.src e) (𝔸.α e c) = 𝔹.α e (F.edgeEquiv (Γ.toGeomEdge e) c) :=
  F.toHom.vertexHom_α e c

/-- A twisted isomorphism of pre-graphs of groups over the identity of {lean}`Γ`: componentwise
{name}`MulEquiv`s together with twisting elements $`\gamma_e \in B_{\operatorname{tgt}(e)}`. -/
@[ext] structure TwistedIso (𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ)
    (𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ) where
  /-- The isomorphisms of vertex groups from $`A_v` to $`B_v`. -/
  vertexEquiv : ∀ v, 𝔸.vertexGroup v ≃* 𝔹.vertexGroup v
  /-- The isomorphisms of edge groups from $`A_y` to $`B_y`. -/
  edgeEquiv : ∀ y, 𝔸.edgeGroup y ≃* 𝔹.edgeGroup y
  /-- The twisting element $`\gamma_e \in B_{\operatorname{tgt}(e)}` of a dart {lean}`e`. -/
  twist : ∀ e : Γ.E, 𝔹.vertexGroup (Γ.tgt e)
  /-- Compatibility with $`\omega_e` up to conjugation by $`\gamma_e`. -/
  vertexEquiv_ω : ∀ e c, vertexEquiv (Γ.tgt e) (𝔸.ω e c) =
    twist e * 𝔹.ω e (edgeEquiv (Γ.toGeomEdge e) c) * (twist e)⁻¹

namespace TwistedIso

variable {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ} {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ}
  {ℂ : PreGraphOfGroups.{u, v, w₃, x₃} Γ}

/-- Forget the inverses of a twisted isomorphism to obtain a twisted morphism. -/
def toTwistedHom (F : TwistedIso 𝔸 𝔹) : TwistedHom 𝔸 𝔹 where
  vertexHom v := (F.vertexEquiv v).toMonoidHom
  edgeHom y := (F.edgeEquiv y).toMonoidHom
  twist := F.twist
  vertexHom_ω := F.vertexEquiv_ω

@[simp] theorem toTwistedHom_vertexHom (F : TwistedIso 𝔸 𝔹) (v : Γ.V) :
    F.toTwistedHom.vertexHom v = (F.vertexEquiv v).toMonoidHom := (rfl)

@[simp] theorem toTwistedHom_edgeHom (F : TwistedIso 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.toTwistedHom.edgeHom y = (F.edgeEquiv y).toMonoidHom := (rfl)

@[simp] theorem toTwistedHom_twist (F : TwistedIso 𝔸 𝔹) (e : Γ.E) :
    F.toTwistedHom.twist e = F.twist e := (rfl)

/-- Compatibility of a twisted isomorphism with $`\alpha_e`. -/
theorem vertexEquiv_α (F : TwistedIso 𝔸 𝔹) (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    F.vertexEquiv (Γ.src e) (𝔸.α e c) =
      MulEquiv.cast (M := 𝔹.vertexGroup) (Γ.tgt_rev e) (F.twist (Γ.rev e)) *
        𝔹.α e (F.edgeEquiv (Γ.toGeomEdge e) c) *
        (MulEquiv.cast (M := 𝔹.vertexGroup) (Γ.tgt_rev e) (F.twist (Γ.rev e)))⁻¹ :=
  F.toTwistedHom.vertexHom_α e c

variable (𝔸) in
/-- The identity twisted isomorphism of a pre-graph of groups. -/
protected def refl : TwistedIso 𝔸 𝔸 where
  vertexEquiv _ := MulEquiv.refl _
  edgeEquiv _ := MulEquiv.refl _
  twist _ := 1
  vertexEquiv_ω _ _ := by simp

/-- The inverse of a twisted isomorphism: its twisting elements are
$`\varphi_{\operatorname{tgt}(e)}^{-1}(\gamma_e)^{-1}`. -/
def symm (F : TwistedIso 𝔸 𝔹) : TwistedIso 𝔹 𝔸 where
  vertexEquiv v := (F.vertexEquiv v).symm
  edgeEquiv y := (F.edgeEquiv y).symm
  twist e := ((F.vertexEquiv (Γ.tgt e)).symm (F.twist e))⁻¹
  vertexEquiv_ω e c := by
    apply (F.vertexEquiv (Γ.tgt e)).injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, F.vertexEquiv_ω, inv_inv,
      mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Composition of twisted isomorphisms. -/
def trans (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ) : TwistedIso 𝔸 ℂ where
  vertexEquiv v := (F.vertexEquiv v).trans (G.vertexEquiv v)
  edgeEquiv y := (F.edgeEquiv y).trans (G.edgeEquiv y)
  twist e := G.vertexEquiv (Γ.tgt e) (F.twist e) * G.twist e
  vertexEquiv_ω e c := by
    simp only [MulEquiv.trans_apply, F.vertexEquiv_ω, map_mul, map_inv, G.vertexEquiv_ω,
      mul_inv_rev, mul_assoc]

@[simp] theorem refl_vertexEquiv (v : Γ.V) :
    (TwistedIso.refl 𝔸).vertexEquiv v = MulEquiv.refl _ := (rfl)

@[simp] theorem refl_edgeEquiv (y : Γ.GeomEdge) :
    (TwistedIso.refl 𝔸).edgeEquiv y = MulEquiv.refl _ := (rfl)

@[simp] theorem refl_twist (e : Γ.E) : (TwistedIso.refl 𝔸).twist e = 1 := (rfl)

@[simp] theorem symm_vertexEquiv (F : TwistedIso 𝔸 𝔹) (v : Γ.V) :
    F.symm.vertexEquiv v = (F.vertexEquiv v).symm := (rfl)

@[simp] theorem symm_edgeEquiv (F : TwistedIso 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.symm.edgeEquiv y = (F.edgeEquiv y).symm := (rfl)

@[simp] theorem symm_twist (F : TwistedIso 𝔸 𝔹) (e : Γ.E) :
    F.symm.twist e = ((F.vertexEquiv (Γ.tgt e)).symm (F.twist e))⁻¹ := (rfl)

@[simp] theorem trans_vertexEquiv (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ) (v : Γ.V) :
    (F.trans G).vertexEquiv v = (F.vertexEquiv v).trans (G.vertexEquiv v) := (rfl)

@[simp] theorem trans_edgeEquiv (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ) (y : Γ.GeomEdge) :
    (F.trans G).edgeEquiv y = (F.edgeEquiv y).trans (G.edgeEquiv y) := (rfl)

@[simp] theorem trans_twist (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ) (e : Γ.E) :
    (F.trans G).twist e = G.vertexEquiv (Γ.tgt e) (F.twist e) * G.twist e := (rfl)

@[simp] theorem toTwistedHom_refl : (TwistedIso.refl 𝔸).toTwistedHom = TwistedHom.id 𝔸 := by
  ext <;> rfl

@[simp] theorem toTwistedHom_trans (F : TwistedIso 𝔸 𝔹) (G : TwistedIso 𝔹 ℂ) :
    (F.trans G).toTwistedHom = G.toTwistedHom.comp F.toTwistedHom := by
  ext <;> rfl

@[simp] theorem symm_symm (F : TwistedIso 𝔸 𝔹) : F.symm.symm = F := by
  ext <;> simp

@[simp] theorem symm_comp_toTwistedHom (F : TwistedIso 𝔸 𝔹) :
    F.symm.toTwistedHom.comp F.toTwistedHom = TwistedHom.id 𝔸 := by
  ext <;> simp

@[simp] theorem toTwistedHom_comp_symm (F : TwistedIso 𝔸 𝔹) :
    F.toTwistedHom.comp F.symm.toTwistedHom = TwistedHom.id 𝔹 := by
  ext <;> simp

end TwistedIso

/-- View a strict isomorphism as a twisted isomorphism with trivial twisting elements. -/
def Iso.toTwistedIso {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) : TwistedIso 𝔸 𝔹 where
  vertexEquiv := F.vertexEquiv
  edgeEquiv := F.edgeEquiv
  twist _ := 1
  vertexEquiv_ω e c := by simp [F.vertexEquiv_ω]

@[simp] theorem Iso.toTwistedIso_vertexEquiv {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) (v : Γ.V) :
    F.toTwistedIso.vertexEquiv v = F.vertexEquiv v := (rfl)

@[simp] theorem Iso.toTwistedIso_edgeEquiv {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) (y : Γ.GeomEdge) :
    F.toTwistedIso.edgeEquiv y = F.edgeEquiv y := (rfl)

@[simp] theorem Iso.toTwistedIso_twist {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) (e : Γ.E) :
    F.toTwistedIso.twist e = 1 := (rfl)

@[simp] theorem Iso.toTwistedHom_toTwistedIso {𝔸 : PreGraphOfGroups.{u, v, w₁, x₁} Γ}
    {𝔹 : PreGraphOfGroups.{u, v, w₂, x₂} Γ} (F : Iso 𝔸 𝔹) :
    F.toTwistedIso.toTwistedHom = F.toHom.toTwistedHom := by
  ext <;> rfl

/-! ### One-edge pre-graphs of groups: segment and loop -/

/-- The segment pre-graph of groups for arbitrary homomorphisms {lean}`f : C →* A` and
{lean}`g : C →* B`: vertex group {lean}`A` at {name}`false` and {lean}`B` at {name}`true`, edge
group {lean}`C`, and $`\omega(\mathrm{false}) = g`, $`\omega(\mathrm{true}) = f`, so the dart
{name}`false` has $`\alpha = f` and $`\omega = g`. -/
@[expose] def segment {A B : Type w} {C : Type x} [instA : Group A] [instB : Group B] [Group C]
    (f : C →* A) (g : C →* B) : PreGraphOfGroups.{0, 0, w, x} SerreGraph.segment where
  vertexGroup b := cond b B A
  instGroupVertexGroup b := Bool.rec (motive := fun b => Group (cond b B A)) instA instB b
  edgeGroup _ := C
  ω
    | false => g
    | true => f

section segment

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C] (f : C →* A) (g : C →* B)

@[simp] theorem segment_ω_false : (segment f g).ω false = g := (rfl)

@[simp] theorem segment_ω_true : (segment f g).ω true = f := (rfl)

@[simp] theorem segment_α_false : (segment f g).α false = f := by
  ext c
  -- `SerreGraph.segment.rev true = false` and `MulEquiv.cast rfl c = c` hold definitionally.
  exact (segment f g).α_rev_apply true c

@[simp] theorem segment_α_true : (segment f g).α true = g := by
  ext c
  -- `SerreGraph.segment.rev false = true` and `MulEquiv.cast rfl c = c` hold definitionally.
  exact (segment f g).α_rev_apply false c

@[simp] theorem ofGraphOfGroups_segment (hf : Function.Injective f) (hg : Function.Injective g) :
    ofGraphOfGroups (GraphOfGroups.segment f g hf hg) = segment f g :=
  rfl

instance [Subsingleton C] (y : SerreGraph.segment.GeomEdge) :
    Subsingleton ((segment f g).edgeGroup y) :=
  inferInstanceAs (Subsingleton C)

end segment

/-- The loop pre-graph of groups for arbitrary homomorphisms {lean}`f : C →* G` and
{lean}`g : C →* G`: one vertex with group {lean}`G`, one loop with edge group {lean}`C`, and
$`\omega((), \mathrm{true}) = g`, $`\omega((), \mathrm{false}) = f`, so the dart {lean}`((), true)`
has $`\alpha = f` and $`\omega = g`. -/
@[expose] def loop {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G) :
    PreGraphOfGroups.{0, 0, w, x} (SerreGraph.rose Unit) where
  vertexGroup _ := G
  edgeGroup _ := C
  ω
    | (_, true) => g
    | (_, false) => f

section loop

variable {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G)

@[simp] theorem loop_ω_true : (loop f g).ω ((), true) = g := (rfl)

@[simp] theorem loop_ω_false : (loop f g).ω ((), false) = f := (rfl)

@[simp] theorem loop_α_true : (loop f g).α ((), true) = f := by
  ext c
  -- `(SerreGraph.rose Unit).rev ((), false) = ((), true)` and `MulEquiv.cast rfl c = c` hold
  -- definitionally.
  exact (loop f g).α_rev_apply ((), false) c

@[simp] theorem loop_α_false : (loop f g).α ((), false) = g := by
  ext c
  -- `(SerreGraph.rose Unit).rev ((), true) = ((), false)` and `MulEquiv.cast rfl c = c` hold
  -- definitionally.
  exact (loop f g).α_rev_apply ((), true) c

@[simp] theorem ofGraphOfGroups_loop (hf : Function.Injective f) (hg : Function.Injective g) :
    ofGraphOfGroups (GraphOfGroups.loop f g hf hg) = loop f g :=
  rfl

instance [Subsingleton C] (y : (SerreGraph.rose Unit).GeomEdge) :
    Subsingleton ((loop f g).edgeGroup y) :=
  inferInstanceAs (Subsingleton C)

end loop

end PreGraphOfGroups

end TauCeti
