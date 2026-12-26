/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Homotopy.TopCat.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Path
public import TauCeti.Topology.Category.TopCat.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullbacks in {name}`TopCat`

A commutative square of topological spaces whose top horizontal map is an embedding and whose
bottom horizontal map is injective is a pullback when the range of the top map is the preimage of
the range of the bottom one. This range criterion is useful for geometric constructions presented
as embedded open subspaces.

The base change {forward_lean}`TopCat.pullbackFst g p` of a morphism $`p : E \longrightarrow B`
along $`g : B' \longrightarrow B` has the same fibres as $`p`: its fibre over $`b'` is the fibre of
$`p` over $`g(b')` ({forward}`TopCat.Hom.fiberPullbackFstIso`, identified with the square's induced
fibre map by {forward}`CategoryTheory.CommSq.fiberMap_pullbackSnd`). A map $`f` over $`B` induces a
map of base changes ({forward}`TopCat.pullbackMapOfCompEq`), which is $`f` on these fibres
({forward}`TopCat.Hom.fiberPullbackFstIso_hom_naturality`). The square underlying the pullback
commutes as a square of continuous maps ({forward}`TopCat.comp_pullbackSnd_eq_comp_pullbackFst`) and
is a pullback square ({forward}`TopCat.isPullback_pullbackSnd_pullbackFst`). The inclusion
$`e \mapsto (k, e)` of a fibre of $`p` into the base change along $`g` at a point $`k` over it is
{forward}`TopCat.Hom.pullbackFiberι`; along a path in $`K` on which $`g` is constant, the fibre
inclusions at its end points are homotopic ({forward}`TopCat.Hom.pullbackFiberιHomotopy`). A map of
fibrations over a map of bases, with a compatible map of parameter spaces, induces a map of base
changes ({forward}`CategoryTheory.CommSq.pullbackMapOfCompEq`), which is the map of fibres on these
fibre inclusions ({forward}`CategoryTheory.CommSq.pullbackFiberι_comp_pullbackMapOfCompEq`); for the
identity of the parameter space and of the base it is {forward}`TopCat.pullbackMapOfCompEq`
({forward}`CategoryTheory.CommSq.pullbackMapOfCompEq_id_eq_topCatPullbackMapOfCompEq`).

The maps of a diagram of spaces $`F` are maps over the apex of any cocone $`c` over it. So for a map
$`p \colon E \to \operatorname{pt}(c)` the base changes
$`F(j) \times_{\operatorname{pt}(c)} E` of $`p` along the legs form a diagram
({forward}`CategoryTheory.Limits.Cocone.pullbackFunctor`), and their projections to $`E` form
a cocone with apex $`E` ({forward}`CategoryTheory.Limits.Cocone.pullback`), the base change of
$`c` along $`p`. For a sequence of spaces $`F` with base points $`b(n)` carried to each other by its
maps, the parts of these base changes over the path components of the base points form a sequence as
well ({forward}`CategoryTheory.Limits.Cocone.pullbackPathComponentFunctor`), with the cocone of
their projections to $`E` ({forward}`CategoryTheory.Limits.Cocone.pullbackPathComponent`).
-/

public section

open CategoryTheory CategoryTheory.Limits Set Topology

namespace TauCeti.TopCat

universe u

/-- A commutative square whose top horizontal map is an embedding and whose bottom horizontal map
is injective is a pullback when the range of the top map is the preimage of the range of the bottom
map. -/
theorem isPullback_of_isEmbedding_of_range_eq_preimage
    {P X Y Z : TopCat.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hfst : IsEmbedding fst) (hg : Function.Injective g) (hcomm : fst ≫ f = snd ≫ g)
    (hrange : range fst = f ⁻¹' range g) : IsPullback fst snd f g := by
  have mem_range_fst (s : PullbackCone f g) (x : s.pt) : s.fst x ∈ range fst := by
    rw [hrange]
    exact ⟨s.snd x, (CategoryTheory.congr_fun s.condition x).symm⟩
  let lift (s : PullbackCone f g) : s.pt ⟶ P := TopCat.ofHom
    { toFun := fun x ↦ Classical.choose (mem_range_fst s x)
      continuous_toFun := hfst.isInducing.continuous_iff.mpr (by
        convert s.fst.hom.continuous using 1
        funext x
        exact Classical.choose_spec (mem_range_fst s x)) }
  have lift_fst (s : PullbackCone f g) : lift s ≫ fst = s.fst := by
    ext x
    exact Classical.choose_spec (mem_range_fst s x)
  have lift_snd (s : PullbackCone f g) : lift s ≫ snd = s.snd := by
    ext x
    apply hg
    have h : lift s ≫ snd ≫ g = s.snd ≫ g := by
      rw [← hcomm, ← Category.assoc, lift_fst, s.condition]
    exact CategoryTheory.congr_fun h x
  refine IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm lift lift_fst lift_snd ?_)
  intro s m hm _
  ext x
  apply hfst.injective
  exact CategoryTheory.congr_fun (hm.trans (lift_fst s).symm) x

end TauCeti.TopCat

namespace TopCat

universe u

variable {E E' B B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

/-- The square of continuous maps underlying the concrete pullback $`X \times_Z Y` of {lean}`f` and
{lean}`g` commutes: $`g \circ \operatorname{snd} = f \circ \operatorname{fst}`. -/
lemma comp_pullbackSnd_eq_comp_pullbackFst {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    g.hom.comp (pullbackSnd f g).hom = f.hom.comp (pullbackFst f g).hom :=
  congrArg Hom.hom (pullbackCone f g).condition.symm

/-- The base change $`\operatorname{pullbackFst}(g, p) : B' \times_B E \longrightarrow B'` of
$`p : E \longrightarrow B` along $`g : B' \longrightarrow B` is a pullback of {lean}`p` along
{lean}`g`, with top map the projection {lean}`TopCat.pullbackSnd g p` to {lean}`E`. -/
lemma isPullback_pullbackSnd_pullbackFst (g : B' ⟶ B) (p : E ⟶ B) :
    IsPullback (pullbackSnd g p) (pullbackFst g p) p g :=
  (IsPullback.of_isLimit (pullbackConeIsLimit g p)).flip

/-- The map $`B' \times_B E \longrightarrow B' \times_B E'` of the base changes along
$`g : B' \longrightarrow B` induced by a map {lean}`f` over {lean}`B`, that is with $`f \gg p' = p`.
-/
def pullbackMapOfCompEq (g : B' ⟶ B) (hf : f ≫ p' = p) :
    TopCat.of { x : B' × E // g x.1 = p x.2 } ⟶ TopCat.of { x : B' × E' // g x.1 = p' x.2 } :=
  TopCat.ofHom ⟨fun x ↦ ⟨(x.val.1, f x.val.2), x.property.trans (ConcreteCategory.congr_hom hf
      x.val.2).symm⟩,
    (by fun_prop : Continuous fun x : { x : B' × E // g x.1 = p x.2 } ↦ (x.val.1, f x.val.2)
      ).subtype_mk _⟩

@[simp]
lemma coe_pullbackMapOfCompEq_apply (g : B' ⟶ B) (hf : f ≫ p' = p)
    (x : TopCat.of { x : B' × E // g x.1 = p x.2 }) :
    (pullbackMapOfCompEq g hf x : B' × E') = (x.val.1, f x.val.2) :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackFst (g : B' ⟶ B) (hf : f ≫ p' = p) :
    pullbackMapOfCompEq g hf ≫ pullbackFst g p' = pullbackFst g p :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackSnd (g : B' ⟶ B) (hf : f ≫ p' = p) :
    pullbackMapOfCompEq g hf ≫ pullbackSnd g p' = pullbackSnd g p ≫ f :=
  (rfl)

@[simp]
lemma pullbackMapOfCompEq_id (g : B' ⟶ B) (hf : 𝟙 E ≫ p = p) :
    pullbackMapOfCompEq (f := 𝟙 E) g hf = 𝟙 _ :=
  (rfl)

/-- The maps of base changes induced by maps over {lean}`B` compose. It is stated in this direction
so that {tactic}`simp` can use it: the middle map {lean}`p'` cannot be recovered from the composite.
-/
@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackMapOfCompEq {E'' : TopCat.{u}} {p'' : E'' ⟶ B}
    {f' : E' ⟶ E''} (g : B' ⟶ B) (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') :
    pullbackMapOfCompEq g hf ≫ pullbackMapOfCompEq g hf' =
      pullbackMapOfCompEq (f := f ≫ f') g (by rw [Category.assoc, hf', hf]) :=
  (rfl)

end TopCat

namespace TopCat.Hom

universe u

variable {E B B' : TopCat.{u}}

/-- The fibre of the base change of {lean}`p` along $`g : B' \longrightarrow B` over {lean}`b'` is
the fibre of {lean}`p` over {lean}`g b'`. -/
def fiberPullbackFstIso (p : E ⟶ B) (g : B' ⟶ B) (b' : B') :
    (TopCat.pullbackFst g p).fiber b' ≅ p.fiber (g b') :=
  TopCat.isoOfHomeo
    { toFun x := ⟨x.val.val.2, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, ← x.val.property]
        exact congrArg g x.property⟩
      invFun e := ⟨⟨(b', e.val), e.property.symm⟩, rfl⟩
      left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

@[reassoc (attr := simp)]
lemma fiberPullbackFstIso_hom_comp_fiberι (p : E ⟶ B) (g : B' ⟶ B) (b' : B') :
    (p.fiberPullbackFstIso g b').hom ≫ p.fiberι (g b') =
      (TopCat.pullbackFst g p).fiberι b' ≫ TopCat.pullbackSnd g p := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fiberι_apply, fiberι_apply]
  rfl

-- Not `@[simp]`: the reducible `TopCat.pullbackFst` in the fibre's type is unfolded when
-- indexing, so `simp` never matches the left-hand sides of these two lemmas; use `rw` instead.
lemma fiberPullbackFstIso_hom_apply_coe (p : E ⟶ B) (g : B' ⟶ B) (b' : B')
    (x : (TopCat.pullbackFst g p).fiber b') :
    ((p.fiberPullbackFstIso g b').hom x : E) = x.val.val.2 := (rfl)

lemma fiberPullbackFstIso_inv_apply_coe (p : E ⟶ B) (g : B' ⟶ B) (b' : B') (x : p.fiber (g b')) :
    ((p.fiberPullbackFstIso g b').inv x : ↑(TopCat.of { q : B' × E // g q.1 = p q.2 })) =
      ⟨(b', x.val), x.property.symm⟩ := (rfl)

/-- The inclusion $`e \mapsto (k, e)` of the fibre of {lean}`p` over {lean}`b` into the base change
{lean}`{(k, e) | g k = p e}` of {lean}`p` along $`g : K \longrightarrow B`, at a point {lean}`k` of
{lean}`K` over {lean}`b`. For {lean}`b = g k` it is the inclusion of the fibre of the base change
over {lean}`k`, read through {name}`TopCat.Hom.fiberPullbackFstIso`; the equation {lean}`g k = b`
lets the fibre be named by its point of {lean}`B`, as for the end points of a path. -/
def pullbackFiberι {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.fiber b ⟶ TopCat.of {x : K × E // g x.1 = p x.2} :=
  TopCat.ofHom ⟨fun e ↦ ⟨(k, e.val), h.trans (e.property : p e.val = b).symm⟩, by fun_prop⟩

/-- The inclusion of a fibre into a base change sends {lean}`e` to $`(k, e)`. -/
@[simp]
lemma coe_pullbackFiberι_apply {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) (e : p.fiber b) : (p.pullbackFiberι g h e : K × E) = (k, e.val) :=
  (rfl)

/-- The inclusion of a fibre into a base change at {lean}`k`, followed by the projection to the
parameter space, is constant at {lean}`k`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberι_comp_pullbackFst {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.pullbackFiberι g h ≫ TopCat.pullbackFst g p = TopCat.const k :=
  (rfl)

/-- The inclusion of a fibre into a base change, followed by the projection to the total space, is
the inclusion of the fibre. -/
@[reassoc (attr := simp)]
lemma pullbackFiberι_comp_pullbackSnd {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.pullbackFiberι g h ≫ TopCat.pullbackSnd g p = p.fiberι b := by
  ext e
  rw [ConcreteCategory.comp_apply, fiberι_apply, TopCat.pullbackSnd_apply,
    coe_pullbackFiberι_apply]

/-- If {lean}`γ` is a path from {lean}`k₀` to {lean}`k₁` in {lean}`K` which {lean}`g` maps to the
point {lean}`b`, the inclusions of the fibre over {lean}`b` into the base change of {lean}`p` along
{lean}`g`, at {lean}`k₀` and at {lean}`k₁`, are homotopic through the fibre inclusions at the points
of {lean}`γ`. -/
def pullbackFiberιHomotopy {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k₀ k₁ : K} {b : B}
    (γ : Path k₀ k₁) (hγ : ∀ t, g (γ t) = b) (h₀ : g k₀ = b) (h₁ : g k₁ = b) :
    TopCat.Homotopy (p.pullbackFiberι g h₀) (p.pullbackFiberι g h₁) where
  toFun x := ⟨(γ x.1, x.2.val), (hγ _).trans (x.2.property : p x.2.val = b).symm⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (by rw [coe_pullbackFiberι_apply]; simp)
  map_one_left x := Subtype.ext (by rw [coe_pullbackFiberι_apply]; simp)

/-- The inclusion of the fibre of {lean}`p` over {lean}`g k` into the base change of {lean}`p` along
{lean}`g`, at {lean}`k`, is the inclusion of the fibre of the base change over {lean}`k`, read
through {name}`TopCat.Hom.fiberPullbackFstIso`. -/
lemma pullbackFiberι_eq_fiberPullbackFstIso_inv_comp_fiberι {K : TopCat.{u}} (p : E ⟶ B)
    (g : K ⟶ B) (k : K) :
    p.pullbackFiberι g (rfl : g k = g k) =
      (p.fiberPullbackFstIso g k).inv ≫ (TopCat.pullbackFst g p).fiberι k := by
  ext e <;>
  · rw [ConcreteCategory.comp_apply, fiberι_apply, fiberPullbackFstIso_inv_apply_coe]
    rfl

/-- The identifications {name}`TopCat.Hom.fiberPullbackFstIso` of the fibres of base changes are
natural in maps over the base: on fibres, the map of base changes induced by {lean}`f` is the map of
fibres induced by {lean}`f`. -/
@[reassoc]
lemma fiberPullbackFstIso_hom_naturality {E' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
    {f : E ⟶ E'} (g : B' ⟶ B) (sq : CommSq f p p' (𝟙 B))
    (sq' : CommSq (TopCat.pullbackMapOfCompEq g (sq.w.trans (Category.comp_id p)))
      (TopCat.pullbackFst g p) (TopCat.pullbackFst g p') (𝟙 B')) (b' : B') :
    sq'.fiberMap b' ≫ (p'.fiberPullbackFstIso g b').hom =
      (p.fiberPullbackFstIso g b').hom ≫ sq.fiberMap (g b') := by
  -- `rw` cannot see through the base point `(𝟙 B') b'` of the fibre map, so compare the points of
  -- `E'` directly: both sides send `x` to `f x.1.1.2`.
  ext x
  exact (congrArg (fun y : TopCat.of { x : B' × E' // g x.1 = p' x.2 } ↦ y.val.2)
    (sq'.fiberMap_apply_coe b' x)).trans
    (sq.fiberMap_apply_coe (g b') ((p.fiberPullbackFstIso g b').hom x)).symm

/-- The identifications {name}`TopCat.Hom.fiberPullbackFstIso` of the fibres of base changes are
natural in maps over the base, in the form of restrictions to preimages: on the fibre over
{lean}`b'`, the map of base changes induced by {lean}`f` is the restriction of {lean}`f` to the
fibre over {lean}`g b'`. -/
@[reassoc]
lemma preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom {E' : TopCat.{u}}
    {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (g : B' ⟶ B) (hf : f ≫ p' = p) (b' : B') :
    (TopCat.pullbackMapOfCompEq g hf).preimageMap
        (TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) {b'} ≫
        (p'.fiberPullbackFstIso g b').hom =
      (p.fiberPullbackFstIso g b').hom ≫ f.preimageMap hf {g b'} := by
  -- Both sides send `x` to `f x.1.1.2`.
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fiberPullbackFstIso_hom_apply_coe,
    coe_preimageMap_apply, coe_preimageMap_apply, fiberPullbackFstIso_hom_apply_coe]
  exact congrArg Prod.snd (TopCat.coe_pullbackMapOfCompEq_apply g hf _)

/-- On the fibre over {lean}`b'`, the map of base changes induced by a map {lean}`f` over the base
is the restriction of {lean}`f` to the fibre over {lean}`g b'`, conjugated by the identifications
{name}`TopCat.Hom.fiberPullbackFstIso`. -/
lemma preimageMap_pullbackMapOfCompEq {E' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
    {f : E ⟶ E'} (g : B' ⟶ B) (hf : f ≫ p' = p) (b' : B') :
    (TopCat.pullbackMapOfCompEq g hf).preimageMap
        (TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) {b'} =
      (p.fiberPullbackFstIso g b').hom ≫ f.preimageMap hf {g b'} ≫
        (p'.fiberPullbackFstIso g b').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv,
    preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom]

end TopCat.Hom

namespace CategoryTheory.CommSq

universe u

variable {E E' B B' K K' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}

/-- The map $`(k, e) \mapsto (\varphi k, f e)` from the base change of {lean}`p` along
$`h : K \longrightarrow B` to the base change of {lean}`p'` along $`h' : K' \longrightarrow B'`,
induced by a map of fibrations, that is, a commutative square from {lean}`p` to {lean}`p'` over
{lean}`g`, and a map $`\varphi : K \longrightarrow K'` of parameter spaces compatible with
{lean}`g`. For $`\varphi = 𝟙` and $`g = 𝟙` it is {name}`TopCat.pullbackMapOfCompEq`. -/
def pullbackMapOfCompEq (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'} (φ : K ⟶ K')
    (hφ : φ ≫ h' = h ≫ g) :
    TopCat.of {x : K × E // h x.1 = p x.2} ⟶ TopCat.of {x : K' × E' // h' x.1 = p' x.2} :=
  TopCat.ofHom ⟨fun x ↦ ⟨(φ x.val.1, f x.val.2), (ConcreteCategory.congr_hom hφ x.val.1).trans
      ((congrArg g x.property).trans (ConcreteCategory.congr_hom sq.w x.val.2).symm)⟩,
    (by fun_prop : Continuous fun x : {x : K × E // h x.1 = p x.2} ↦ (φ x.val.1, f x.val.2)
      ).subtype_mk _⟩

@[simp]
lemma coe_pullbackMapOfCompEq_apply (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) (x : TopCat.of {x : K × E // h x.1 = p x.2}) :
    (sq.pullbackMapOfCompEq φ hφ x : K' × E') = (φ x.val.1, f x.val.2) :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackFst (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) :
    sq.pullbackMapOfCompEq φ hφ ≫ TopCat.pullbackFst h' p' = TopCat.pullbackFst h p ≫ φ :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackSnd (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) :
    sq.pullbackMapOfCompEq φ hφ ≫ TopCat.pullbackSnd h' p' = TopCat.pullbackSnd h p ≫ f :=
  (rfl)

/-- For a map {lean}`f` over {lean}`B` and the identity of the parameter space, the map of base
changes is {name}`TopCat.pullbackMapOfCompEq`. -/
@[simp]
lemma pullbackMapOfCompEq_id_eq_topCatPullbackMapOfCompEq {p' : E' ⟶ B}
    (sq : CommSq f p p' (𝟙 B)) (h : K ⟶ B) (hφ : 𝟙 K ≫ h = h ≫ 𝟙 B) :
    sq.pullbackMapOfCompEq (𝟙 K) hφ =
      TopCat.pullbackMapOfCompEq h (sq.w.trans (Category.comp_id p)) :=
  (rfl)

/-- The maps of base changes induced by maps of fibrations compose along horizontal composites of
squares. It is stated in this direction so that {tactic}`simp` can use it: the middle square and
parameter space cannot be recovered from the composite. -/
@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackMapOfCompEq {E'' B'' K'' : TopCat.{u}} {f' : E' ⟶ E''}
    {p'' : E'' ⟶ B''} {g' : B' ⟶ B''} (sq : CommSq f p p' g) (sq' : CommSq f' p' p'' g')
    {h : K ⟶ B} {h' : K' ⟶ B'} {h'' : K'' ⟶ B''} (φ : K ⟶ K') (φ' : K' ⟶ K'')
    (hφ : φ ≫ h' = h ≫ g) (hφ' : φ' ≫ h'' = h' ≫ g') :
    sq.pullbackMapOfCompEq φ hφ ≫ sq'.pullbackMapOfCompEq φ' hφ' =
      (sq.horiz_comp sq').pullbackMapOfCompEq (φ ≫ φ')
        (by rw [Category.assoc, hφ', reassoc_of% hφ]) :=
  (rfl)

/-- On fibres, the map of base changes induced by a map of fibrations is the map of fibres: the
inclusion of the fibre over {lean}`b` at {lean}`k`, followed by the map of base changes, is the map
of fibres followed by the inclusion of the fibre over {lean}`g b` at {lean}`φ k`. -/
@[reassoc]
lemma pullbackFiberι_comp_pullbackMapOfCompEq (sq : CommSq f p p' g) {h : K ⟶ B}
    {h' : K' ⟶ B'} (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) {k : K} {b : B} (hk : h k = b)
    (hk' : h' (φ k) = g b) :
    p.pullbackFiberι h hk ≫ sq.pullbackMapOfCompEq φ hφ =
      sq.fiberMap b ≫ p'.pullbackFiberι h' hk' := by
  ext x
  · rfl
  · exact (sq.fiberMap_apply_coe b x).symm

/-- The map on fibres over {lean}`b'` induced by the canonical pullback square of
$`p : E \longrightarrow B` along $`g : B' \longrightarrow B` is the canonical isomorphism
{lean}`p.fiberPullbackFstIso g b'`. -/
lemma fiberMap_pullbackSnd {E B B' : TopCat.{u}} {p : E ⟶ B} {g : B' ⟶ B}
    (sq : CommSq (TopCat.pullbackSnd g p) (TopCat.pullbackFst g p) p g) (b' : B') :
    sq.fiberMap b' = (p.fiberPullbackFstIso g b').hom := by
  ext x
  exact (sq.fiberMap_apply_coe b' x).trans
    ((TopCat.pullbackSnd_apply g p x.val).trans (p.fiberPullbackFstIso_hom_apply_coe g b' x).symm)

end CategoryTheory.CommSq

namespace CategoryTheory.Limits.Cocone

universe u

section PullbackFunctor

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{u}} (c : Cocone F) {E : TopCat.{u}}
  (p : E ⟶ c.pt)

/-- *The base change of a diagram of spaces along a map to the apex of a cocone.* For a cocone
{lean}`c` over {lean}`F` and a map {lean}`p : E ⟶ c.pt`, the base change
$`F(j) \times_{\operatorname{pt}(c)} E` of {lean}`p` along each leg {lean}`c.ι.app` at $`j`, with
the maps $`(x, e) \mapsto (F(f)(x), e)`, which are maps over {lean}`E`. For the inclusion of a
subset $`S` of the apex this is the part of the diagram over $`S`
({name}`CategoryTheory.Limits.Cocone.preimageFunctor`), up to the identification of each base change
with a preimage. -/
@[expose, simps obj]
def pullbackFunctor : J ⥤ TopCat.{u} where
  obj j := TopCat.of {x : F.obj j × E // c.ι.app j x.1 = p x.2}
  map {j j'} f := (⟨by simp⟩ : CommSq (𝟙 E) p p (𝟙 c.pt)).pullbackMapOfCompEq
    (h := c.ι.app j) (h' := c.ι.app j') (F.map f) (by simp)
  map_id j := by
    ext x
    · simp
    · rfl
  map_comp f g := by
    ext x
    · simp
    · rfl

@[simp]
lemma coe_pullbackFunctor_map_apply {j j' : J} (f : j ⟶ j')
    (x : {x : F.obj j × E // c.ι.app j x.1 = p x.2}) :
    ((c.pullbackFunctor p).map f x).val = (F.map f x.val.1, x.val.2) :=
  (rfl)

/-- *The base change of a cocone of spaces along a map to its apex.* The second projections
$`F(j) \times_{\operatorname{pt}(c)} E \to E` of the base changes of {lean}`p : E ⟶ c.pt` along the
legs of {lean}`c` form a cocone with apex {lean}`E` over the base change of the diagram
({name}`CategoryTheory.Limits.Cocone.pullbackFunctor`). For a fibration {lean}`p` over the free loop
space and the closed broken geodesics $`\operatorname{geo}^n : \mathcal{L}^n M \to \mathcal{L} M`,
its legs are the restrictions of the fibration to the broken geodesics. -/
@[expose, simps pt]
def pullback : Cocone (c.pullbackFunctor p) where
  pt := E
  ι :=
    { app j := TopCat.pullbackSnd (c.ι.app j) p
      naturality _ _ _ := CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _ }

@[simp]
lemma pullback_ι_app (j : J) : (c.pullback p).ι.app j = TopCat.pullbackSnd (c.ι.app j) p :=
  (rfl)

end PullbackFunctor

section PathComponent

variable {F : ℕ ⥤ TopCat.{u}} (c : Cocone F) {E : TopCat.{u}} (p : E ⟶ c.pt) {b : ∀ n, F.obj n}
  (hb : ∀ n, F.map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1))

/-- The map $`(y, e) \mapsto (F(y), e)` of base changes
$`F(n) \times_{\operatorname{pt}(c)} E \to F(n + 1) \times_{\operatorname{pt}(c)} E` of
{lean}`p : E ⟶ c.pt` along the legs of a cocone {lean}`c` over a sequence of spaces, restricted to
the parts over the path components of the base points {lean}`b n` and {lean}`b (n + 1)`, which the
map of the sequence matches. -/
def pullbackPathComponentMap (n : ℕ) :
    TopCat.of (TopCat.pullbackFst (c.ι.app n) p ⁻¹' pathComponent (b n)) ⟶
      TopCat.of (TopCat.pullbackFst (c.ι.app (n + 1)) p ⁻¹' pathComponent (b (n + 1))) :=
  have h : MapsTo ((c.pullbackFunctor p).map (homOfLE (n.le_add_right 1)))
      (TopCat.pullbackFst (c.ι.app n) p ⁻¹' pathComponent (b n))
      (TopCat.pullbackFst (c.ι.app (n + 1)) p ⁻¹' pathComponent (b (n + 1))) := fun _ hy ↦
    hb n ▸ (mem_pathComponent_iff.1 hy).map (F.map (homOfLE (n.le_add_right 1))).hom.continuous
  TopCat.ofHom ⟨h.restrict _ _ _,
    ((c.pullbackFunctor p).map (homOfLE (n.le_add_right 1))).hom.continuous.restrict h⟩

/-- On points, {name}`CategoryTheory.Limits.Cocone.pullbackPathComponentMap` is the map of base
changes. Not {attr}`@[simp]`: {tactic}`simp` unfolds the abbreviation {name}`TopCat.pullbackFst` in
the type of its left-hand side. -/
lemma coe_pullbackPathComponentMap_apply (n : ℕ)
    (y : TopCat.pullbackFst (c.ι.app n) p ⁻¹' pathComponent (b n)) :
    (c.pullbackPathComponentMap p hb n y).val = (c.pullbackFunctor p).map
      (homOfLE (n.le_add_right 1)) y.val :=
  (rfl)

/-- The restricted map of base changes followed by the inclusion of the part over the path component
of {lean}`b (n + 1)` is the inclusion of the part over the path component of {lean}`b n` followed by
the map of base changes. -/
@[reassoc]
lemma pullbackPathComponentMap_comp_subtypeVal (n : ℕ) :
    c.pullbackPathComponentMap p hb n ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ =
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ ≫
        (c.pullbackFunctor p).map (homOfLE (n.le_add_right 1)) :=
  (rfl)

/-- *The parts of the base changes over the path components of the base points.* For a cocone
{lean}`c` over a sequence of spaces {lean}`F`, points $`b(n)` of the stages with
$`F(b(n)) = b(n + 1)`, and a map {lean}`p : E ⟶ c.pt`, the subspaces of the base changes
$`F(n) \times_{\operatorname{pt}(c)} E` lying over the path components of the $`b(n)`, along the
restrictions of the maps of base changes
({name}`CategoryTheory.Limits.Cocone.pullbackPathComponentMap`). Its objects and successor maps are
read off definitionally, as for {name}`CategoryTheory.Functor.ofSequence`. -/
@[expose] def pullbackPathComponentFunctor : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (c.pullbackPathComponentMap p hb)

/-- The objects of {name}`CategoryTheory.Limits.Cocone.pullbackPathComponentFunctor` are the parts
of the base changes over the path components of the base points. -/
@[simp]
lemma pullbackPathComponentFunctor_obj (n : ℕ) :
    (c.pullbackPathComponentFunctor p hb).obj n =
      TopCat.of (TopCat.pullbackFst (c.ι.app n) p ⁻¹' pathComponent (b n)) :=
  (rfl)

/-- The successor maps of {name}`CategoryTheory.Limits.Cocone.pullbackPathComponentFunctor` are the
restrictions of the maps of base changes. -/
@[simp]
lemma pullbackPathComponentFunctor_map_homOfLE_succ (n : ℕ) :
    (c.pullbackPathComponentFunctor p hb).map (homOfLE (n.le_add_right 1)) =
      c.pullbackPathComponentMap p hb n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- *The restriction of a base change to the path components of the base points.* The projections
$`(y, e) \mapsto e` to {lean}`E` of the parts of the base changes
$`F(n) \times_{\operatorname{pt}(c)} E` over the path components of the $`b(n)` form a cocone with
apex {lean}`E` over {name}`CategoryTheory.Limits.Cocone.pullbackPathComponentFunctor`. -/
@[expose, simps pt]
def pullbackPathComponent : Cocone (c.pullbackPathComponentFunctor p hb) where
  pt := E
  ι := NatTrans.ofSequence
    (fun n ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ ≫ TopCat.pullbackSnd (c.ι.app n) p)
    fun _ ↦ by
      rw [pullbackPathComponentFunctor_map_homOfLE_succ]
      -- Both sides are `(y, e) ↦ e` by definition: the maps of base changes keep the point of `E`.
      rfl

/-- The legs of {name}`CategoryTheory.Limits.Cocone.pullbackPathComponent` are the inclusions of the
parts into the base changes followed by their projections to {lean}`E`. -/
@[simp]
lemma pullbackPathComponent_ι_app (n : ℕ) :
    (c.pullbackPathComponent p hb).ι.app n =
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ ≫ TopCat.pullbackSnd (c.ι.app n) p :=
  (rfl)

end PathComponent

end CategoryTheory.Limits.Cocone
