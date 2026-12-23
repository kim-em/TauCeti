/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Singular.Fibration.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology
public import TauCeti.Geometry.Manifold.PontryaginThom.NormalCoordinate
import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Local homology of a Serre fibration along the preimage of a framed submanifold

A closed subset $`Z \subseteq B` with a *normal coordinate* $`\nu : W \to K` (a Serre fibration on
an open neighbourhood $`W` of $`Z`, onto a convex neighbourhood $`K` of $`0` in a real normed space
$`V` of finite dimension $`r`, whose zero set is $`Z`) gives every Serre fibration $`p : E \to B`
the shriek map $`H_{n+r}(E) \to H_{n+r}(E, E \setminus p^{-1}(Z)) \cong H_n(p^{-1}(Z))` of the
inclusion of $`Z` ({name}`TauCeti.TopCat.singularHomologyComplPreimageIso`). For a point and a chart
it is the shriek map of {name}`TauCeti.TopCat.singularHomologyComplFiberIso`. This file applies it
to framed submanifolds.

A framed tube $`\tau : S \times V \to B` around $`f : S \to B` ({name}`TauCeti.IsFramedTube`) gives
the core $`Z = f(S)` the normal coordinate $`\tau(x, v) \mapsto v` on the part $`\tau(S \times D)`
of the tube over a ball $`D` about $`0` ({name}`TauCeti.IsFramedTube.tubeBall`,
{name}`TauCeti.IsFramedTube.normalCoordinate`), so
$`H_{n+r}(E, E \setminus p^{-1}(f(S))) \cong H_n(p^{-1}(f(S)))`
({forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso`). It is natural for a map
$`s : B' \to B` carrying a second framed tube $`\tau'` to $`\tau` fibrewise,
$`s(\tau'(x, v)) = \tau(\varphi(x), v)`, and pulling the core of $`\tau` back into the core of
$`\tau'`
({forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality_of_apply_eq`): for
instance the Thom collapse onto the Thom space of the trivial bundle. For the identity of $`B` this
is the Thom isomorphism $`H_{n+r}(B, B \setminus f(S)) \cong H_n(S)` of the framed submanifold
({forward}`TauCeti.TopCat.singularHomologyComplRangeIso`), the trivial-bundle case of the
identification of a shriek map with the Thom isomorphism of a tube.

Let $`s : B' \to B` meet the core in a single point $`b'`, $`s^{-1}(f(S)) = \{b'\}`, and suppose
that near $`b'` the normal coordinate of $`s` is a chart $`e` of $`B'`: $`s` maps the ball of radius
$`\varepsilon` about $`b'` in the chart into the tube, with $`s x = \tau(y, e x - e b')` for some
$`y`. For a smooth map $`s` transverse to the core this is the inverse function theorem in the
normal coordinate. Then for a map $`g : E' \to E` of Serre fibrations over $`s`, the shriek maps
commute:

$`j_{f(S)!} \circ g_* = (g|)_* \circ j_{b'!}`,

where $`j_{b'!} : H_{n+r}(E') \to H_n(p'^{-1}(b'))` is the shriek map of the point $`b'` for the
chart $`e` and $`g| : p'^{-1}(b') \to p^{-1}(f(S))` is the restriction of $`g`
({forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality`). This is the
commutative square in the proof of Lemma 7.7 of Barraud, Damian, Humilière and Oancea, which they
deduce from the fibration theorem and the relation $`j_{Y!} s_* = j^{(Y)}_* j_!` for the transverse
square of $`s` and the inclusion of $`Y = f(S)`. In particular, when $`g|` is injective on $`H_n` a
class of infinite order of the fibre $`p'^{-1}(b')` stays of infinite order along the core
({forward}`TauCeti.TopCat.not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso`). The
injectivity holds in degrees $`n < N` when the core is $`N`-connected at $`s(b')` and $`g` is
injective on the homology of the fibres, since the fibre $`p^{-1}(s b')` then carries the homology
of $`p^{-1}(f(S))` in low degrees
({forward (full := TauCeti.TopCat.not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso_of_subsingleton_homotopyGroup)}`not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso_of_subsingleton_homotopyGroup`).
In Barraud–Damian–Humilière–Oancea, $`p` is the evaluation fibration
$`\operatorname{Map}(S^2, Q) \to Q` and $`s` is an embedded sphere meeting a highly connected framed
submanifold of $`Q` once.

If $`p` is moreover trivial over the part of the tube over a ball, with $`S` and the fibre $`T_1`
spaces, the shriek map of the core sends fundamental classes of $`E` to fundamental classes of
$`p^{-1}(f(S))`
({forward}`TauCeti.IsFundamentalClass.singularHomologyComplPreimageCoreIso_hom_singularHomologyπ`).
For $`p` the identity of a closed manifold $`B`, trivial with a one-point fibre, and a framed closed
submanifold $`f(S)`, this says that the fundamental class of $`B`, localized along $`f(S)`, is a
fundamental class of $`f(S)`; for a fibre bundle trivial over the tube it is the identity
$`j_![E] = [E|_{f(S)}]` of Barraud, Damian, Humilière and Oancea (Remark 2.10), up to the
orientation conventions which {name}`TauCeti.IsFundamentalClass` leaves free. The trivialization
over the tube is read as a product with the ball through
{name}`TauCeti.IsFramedTube.tubeBallTrivialization`.

## Main definitions and results

* {forward}`TauCeti.IsFramedTube.coreHom`, {forward}`TauCeti.IsFramedTube.coreHomeomorph`: the core
  $`S \to f(S)` as a morphism of topological spaces and as a homeomorphism.
* {forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso`: the local homology along the core
  of a framed tube.
* {forward}`TauCeti.TopCat.isZero_singularHomology_complRange`,
  {forward}`TauCeti.TopCat.singularHomologyComplRangeIso`: the Thom isomorphism of a framed
  submanifold, and the vanishing below the codimension.
* {forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality_of_apply_eq`:
  naturality of the shriek map of the core for maps of framed tubes.
* {forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality`,
  {forward}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_singularHomologyπ_homologyMap`: the
  shriek map of the core and the shriek map of a transverse point commute.
* {forward}`TauCeti.TopCat.not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso`,
  {forward (full := TauCeti.TopCat.not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso_of_subsingleton_homotopyGroup)}`not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso_of_subsingleton_homotopyGroup`:
  classes of infinite order along the core.
* {forward}`TauCeti.IsFundamentalClass.singularHomologyComplPreimageCoreIso_hom_singularHomologyπ`:
  the shriek map of the core sends fundamental classes to fundamental classes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Remark 2.10) and §7, Lemma 7.7.
* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  Chapter II.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §11 (the Thom isomorphism of a tubular neighbourhood).
-/

public section

noncomputable section

open CategoryTheory Limits Module Metric Set Topology

universe u

namespace TauCeti

/-! ### The core of a framed tube as a morphism -/

namespace IsFramedTube

section Core

variable {S : Type u} {V : Type*} [TopologicalSpace S] [TopologicalSpace V] [Zero V]
  {B : _root_.TopCat.{u}} {f : S → B} {τ : S × V → B} (hτ : IsFramedTube f τ)

/-- The core $`f : S \to f(S)` of a framed tube, as a morphism to the preimage of $`f(S)` under the
identity of {lean}`B`, the form in which the local homology along the core is stated. -/
def coreHom : _root_.TopCat.of S ⟶ _root_.TopCat.of ↥((𝟙 B) ⁻¹' range f) :=
  _root_.TopCat.ofHom ⟨fun x ↦ ⟨f x, mem_range_self x⟩, hτ.continuous.subtype_mk _⟩

-- Not `@[simp]`: `simp` rewrites the preimage under the identity in the type of the codomain, so
-- the left-hand side is not in simp normal form.
lemma coe_coreHom_apply (x : S) : (hτ.coreHom x : B) = f x :=
  (rfl)

end Core

section CoreHomeomorph

variable {S V : Type*} [TopologicalSpace S] [TopologicalSpace V] [Zero V] {B : _root_.TopCat.{u}}
  {f : S → B} {τ : S × V → B} (hτ : IsFramedTube f τ)

/-- The core of a framed tube is a homeomorphism of {lean}`S` onto the preimage of $`f(S)` under the
identity of {lean}`B`. -/
def coreHomeomorph : S ≃ₜ ↥((𝟙 B) ⁻¹' range f) :=
  hτ.isEmbedding.toHomeomorph.trans
    (.setCongr (by ext; rw [mem_preimage, ConcreteCategory.id_apply]))

-- Not `@[simp]`, for the same reason as `TauCeti.IsFramedTube.coe_coreHom_apply`.
lemma coe_coreHomeomorph_apply (x : S) : (hτ.coreHomeomorph x : B) = f x := by
  rw [coreHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe]

end CoreHomeomorph

/-- The homeomorphism of {lean}`S` with the core is the core {name}`TauCeti.IsFramedTube.coreHom`.
-/
lemma isoOfHomeo_coreHomeomorph_hom {S : Type u} {V : Type*} [TopologicalSpace S]
    [TopologicalSpace V] [Zero V] {B : _root_.TopCat.{u}} {f : S → B} {τ : S × V → B}
    (hτ : IsFramedTube f τ) :
    (_root_.TopCat.isoOfHomeo hτ.coreHomeomorph).hom = hτ.coreHom := by
  -- `ext` also applies `Subtype.ext`, so the goal is about the points of `B`.
  ext x
  rw [coe_coreHom_apply]
  -- The morphism `(TopCat.isoOfHomeo h).hom` applies `h` itself.
  exact hτ.coe_coreHomeomorph_apply x

end IsFramedTube

namespace TopCat

/-! ### The local homology along the core of a framed tube -/

section Core

variable {V : Type u} [NormedAddCommGroup V] {B : _root_.TopCat.{u}} {S : Type*}
  [TopologicalSpace S] {f : S → B} {τ : S × V → B}

/-- The normal coordinate of a framed tube is a Serre fibration. -/
lemma mem_serreFibrations_normalCoordinate (hτ : IsFramedTube f τ) (ε : ℝ) :
    serreFibrations (_root_.TopCat.ofHom (hτ.normalCoordinate ε) :
      _root_.TopCat.of (IsFramedTube.tubeBall τ ε) ⟶ _root_.TopCat.of (ball (0 : V) ε)) :=
  mem_serreFibrations_of_hasHomotopyLiftingProperty fun A _ ↦
    hτ.hasHomotopyLiftingProperty_normalCoordinate ε A

variable [NormedSpace ℝ V] {E : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R]

/-- *The local homology of a Serre fibration along the core of a framed tube vanishes below the
codimension.* Let $`\tau : S \times V \to B` be a framed tube around $`f : S \to B` with closed core
$`f(S)`, where {lean}`V` is a real normed space of dimension $`r`, and let
$`p : E \longrightarrow B` be a Serre fibration. Then $`H_m(E, E \setminus p^{-1}(f(S)); M) = 0` for
every $`m < r`. -/
theorem isZero_singularHomology_complPreimage_range (hτ : IsFramedTube f τ) (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) (hp : serreFibrations p) {m : ℕ} (hm : m < finrank ℝ V) :
    IsZero ((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomology M m) :=
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos ((Nat.zero_le m).trans_lt hm)
  isZero_singularHomology_complPreimage (ν := _root_.TopCat.ofHom (hτ.normalCoordinate 1))
    hτ.normalCoordinate_eq_zero_iff M (hτ.isOpen_tubeBall 1) hfc (hτ.range_subset_tubeBall one_pos)
    hp (mem_serreFibrations_normalCoordinate hτ 1) (convex_ball 0 1) (ball_mem_nhds 0 one_pos) hm

/-- *The local homology of a Serre fibration along the core of a framed tube.* Let
$`\tau : S \times V \to B` be a framed tube around $`f : S \to B` with closed core $`f(S)`, where
{lean}`V` is a real normed space of finite dimension $`r`, and let $`p : E \longrightarrow B` be a
Serre fibration. Then $`H_m(E, E \setminus p^{-1}(f(S)); M) \cong H_n(p^{-1}(f(S)); M)` for
$`m = n + r`.

This is {name}`TauCeti.TopCat.singularHomologyComplPreimageIso` for the normal coordinate
$`\tau(x, v) \mapsto v` on the part of the tube over the ball of radius {lean}`ε` about $`0`
({name}`TauCeti.IsFramedTube.normalCoordinate`). Composed with the map
$`H_m(E) \to H_m(E, E \setminus p^{-1}(f(S)))`, it is the shriek map $`H_m(E) \to H_n(p^{-1}(f(S)))`
of the inclusion of the framed submanifold $`f(S)`, with coefficients in the fibration. -/
def singularHomologyComplPreimageCoreIso [FiniteDimensional ℝ V] (hτ : IsFramedTube f τ)
    (M : ModuleCat.{u} R) (hfc : IsClosed (range f)) {ε : ℝ} (hε₀ : 0 < ε) (hp : serreFibrations p)
    (n m : ℕ) (h : n + finrank ℝ V = m) :
    (TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomology M m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        M).obj (_root_.TopCat.of (p ⁻¹' range f)) :=
  singularHomologyComplPreimageIso (ν := _root_.TopCat.ofHom (hτ.normalCoordinate ε))
    hτ.normalCoordinate_eq_zero_iff M (hτ.isOpen_tubeBall ε) hfc (hτ.range_subset_tubeBall hε₀)
    hp (mem_serreFibrations_normalCoordinate hτ ε) (convex_ball 0 ε) (ball_mem_nhds 0 hε₀) n m h

end Core

/-! ### Maps of framed tubes -/

section TubeMap

variable {V : Type u} [NormedAddCommGroup V] {E B E' B' : _root_.TopCat.{u}} {p : E ⟶ B}
  {p' : E' ⟶ B'} {S S' : Type*} {τ : S × V → B} {τ' : S' × V → B'} {s : B' ⟶ B} {g : E' ⟶ E}
  {φ : S' → S}

private lemma mapsTo_tubeBall_tubeBall (hg : g ≫ p = p' ≫ s)
    (hs : ∀ x v, s (τ' (x, v)) = τ (φ x, v)) {ε : ℝ} :
    MapsTo g (p' ⁻¹' IsFramedTube.tubeBall τ' ε) (p ⁻¹' IsFramedTube.tubeBall τ ε) :=
  g.mapsTo_preimage_of_comp_eq_comp hg fun x hx ↦ by
    obtain ⟨y, v, hv, rfl⟩ := IsFramedTube.mem_tubeBall.1 hx
    rw [hs]
    exact IsFramedTube.apply_mem_tubeBall (φ y) hv

variable [TopologicalSpace S] [TopologicalSpace S'] {f : S → B} {f' : S' → B'}

private lemma normalCoordinate_apply_comp_of_apply_eq (hτ : IsFramedTube f τ)
    (hτ' : IsFramedTube f' τ') (hg : g ≫ p = p' ≫ s) (hs : ∀ x v, s (τ' (x, v)) = τ (φ x, v))
    {ε : ℝ} (x : E') (hx : p' x ∈ IsFramedTube.tubeBall τ' ε) :
    hτ.normalCoordinate ε ⟨p (g x), mapsTo_tubeBall_tubeBall hg hs hx⟩ =
      hτ'.normalCoordinate ε ⟨p' x, hx⟩ := by
  obtain ⟨y, hy⟩ := hτ'.exists_apply_normalCoordinate ⟨p' x, hx⟩
  apply Subtype.ext
  refine hτ.normalCoordinate_eq_of_eq (x := φ y) ((ConcreteCategory.congr_hom hg x).trans ?_)
  rw [← hs, hy]
  rfl

/-- *Naturality of the shriek map of the core for maps of framed tubes.* Let
$`\tau : S \times V \to B` and $`\tau' : S' \times V \to B'` be framed tubes around {lean}`f` and
{lean}`f'`, with closed cores, and let $`s : B' \to B` carry {lean}`τ'` to {lean}`τ` fibrewise,
$`s(\tau'(x, v)) = \tau(\varphi(x), v)`, and pull the core of {lean}`τ` back into the core of
{lean}`τ'`. For a map $`g : E' \longrightarrow E` of Serre fibrations over {lean}`s`, the shriek map
$`H_{n+r}(E, E \setminus p^{-1}(f(S))) \cong H_n(p^{-1}(f(S)))` of the core
({name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso`) composed with the map induced by
{lean}`g` is the shriek map of the core of {lean}`τ'` composed with the map induced by the
restriction $`p'^{-1}(f'(S')) \to p^{-1}(f(S))` of {lean}`g`. -/
@[reassoc]
theorem singularHomologyComplPreimageCoreIso_hom_naturality_of_apply_eq [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hτ : IsFramedTube f τ) (hτ' : IsFramedTube f' τ')
    (hg : g ≫ p = p' ≫ s) (hs : ∀ x v, s (τ' (x, v)) = τ (φ x, v))
    (hsf : ∀ x, s x ∈ range f → x ∈ range f') {R : Type*} [Ring R] (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) (hfc' : IsClosed (range f')) {ε : ℝ} (hε₀ : 0 < ε)
    (hp : serreFibrations p) (hp' : serreFibrations p') (n m : ℕ) (h : n + finrank ℝ V = m) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap g (g.mapsTo_compl_preimage_of_comp_eq_comp hg hsf)) M m ≫
        (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ hp n m h).hom =
      (singularHomologyComplPreimageCoreIso hτ' M hfc' hε₀ hp' n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (g.preimageMapOver hg (hτ.mapsTo_range_of_apply_eq hτ' hs)) := by
  refine (singularHomologyComplPreimageIso_hom_naturality hτ.normalCoordinate_eq_zero_iff
    hτ'.normalCoordinate_eq_zero_iff (hτ'.range_subset_tubeBall hε₀)
    (mapsTo_tubeBall_tubeBall hg hs) (normalCoordinate_apply_comp_of_apply_eq hτ hτ' hg hs)
    (g.mapsTo_compl_preimage_of_comp_eq_comp hg hsf) M (hτ.isOpen_tubeBall ε) hfc
    (hτ.range_subset_tubeBall hε₀) (hτ'.isOpen_tubeBall ε) hfc' hp hp'
    (mem_serreFibrations_normalCoordinate hτ ε) (mem_serreFibrations_normalCoordinate hτ' ε)
    (convex_ball 0 ε) (ball_mem_nhds 0 hε₀) n m h).trans ?_
  -- Both restrictions of `g` send a point `x` of `p'⁻¹(f'(S'))` to `g x`.
  congr 2
  ext x
  exact (g.coe_preimageMapOver_apply hg _ x).symm

end TubeMap

/-! ### The Thom isomorphism of a framed submanifold -/

section Thom

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : _root_.TopCat.{u}}
  {R : Type*} [Ring R]

/-- *The local homology of a space along a framed submanifold vanishes below the codimension.* Let
$`\tau : S \times V \to B` be a framed tube around $`f : S \to B` with closed core $`f(S)`, where
{lean}`V` is a real normed space of dimension $`r`. Then $`H_m(B, B \setminus f(S); M) = 0` for
every $`m < r`. -/
theorem isZero_singularHomology_complRange {S : Type*} [TopologicalSpace S] {f : S → B}
    {τ : S × V → B} (hτ : IsFramedTube f τ) (M : ModuleCat.{u} R) (hfc : IsClosed (range f))
    {m : ℕ} (hm : m < finrank ℝ V) :
    IsZero ((TopPair.ofSubset (range f)ᶜ).singularHomology M m) :=
  isZero_singularHomology_complPreimage_range hτ M hfc (serreFibrations.id_mem B) hm

variable [FiniteDimensional ℝ V] {S : Type u} [TopologicalSpace S] {f : S → B} {τ : S × V → B}

/-- *The Thom isomorphism of a framed submanifold.* Let $`\tau : S \times V \to B` be a framed tube
around $`f : S \to B` with closed core $`f(S)`, where {lean}`V` is a real normed space of finite
dimension $`r`. Then $`H_m(B, B \setminus f(S); M) \cong H_n(S; M)` for $`m = n + r`. This is
{name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso` for the identity of {lean}`B`, followed
by the inverse of the homeomorphism $`S \simeq_{t} f(S)` of the core
({forward}`TauCeti.TopCat.singularHomologyComplRangeIso_hom_comp_map_coreHom`). -/
def singularHomologyComplRangeIso (hτ : IsFramedTube f τ) (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) {ε : ℝ} (hε₀ : 0 < ε) (n m : ℕ) (h : n + finrank ℝ V = m) :
    (TopPair.ofSubset (range f)ᶜ).singularHomology M m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj
        (_root_.TopCat.of S) :=
  singularHomologyComplPreimageCoreIso hτ M hfc hε₀ (serreFibrations.id_mem B) n m h ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).mapIso
      (_root_.TopCat.isoOfHomeo hτ.coreHomeomorph).symm

/-- The forward morphism of {name}`TauCeti.TopCat.singularHomologyComplRangeIso` is the local
homology along the core for the identity of {lean}`B`, followed by the inverse of the homeomorphism
$`S \simeq_{t} f(S)`. -/
@[reassoc]
lemma singularHomologyComplRangeIso_hom (hτ : IsFramedTube f τ) (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) {ε : ℝ} (hε₀ : 0 < ε) (n m : ℕ) (h : n + finrank ℝ V = m) :
    (singularHomologyComplRangeIso hτ M hfc hε₀ n m h).hom =
      (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ (serreFibrations.id_mem B) n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (_root_.TopCat.isoOfHomeo hτ.coreHomeomorph).inv :=
  (rfl)

/-- The Thom isomorphism of a framed submanifold, followed by the map induced by the core
$`S \to f(S)`, is the local homology along the core for the identity of {lean}`B`. -/
@[reassoc]
lemma singularHomologyComplRangeIso_hom_comp_map_coreHom (hτ : IsFramedTube f τ)
    (M : ModuleCat.{u} R) (hfc : IsClosed (range f)) {ε : ℝ} (hε₀ : 0 < ε) (n m : ℕ)
    (h : n + finrank ℝ V = m) :
    (singularHomologyComplRangeIso hτ M hfc hε₀ n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map hτ.coreHom =
      (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ (serreFibrations.id_mem B) n m h).hom := by
  -- The source of the Thom isomorphism is that of the local homology along the core only up to
  -- unfolding the preimage under the identity, which `rw` does not see through, so the
  -- composite is reassociated as a term.
  refine (Category.assoc _ _ _).trans ?_
  rw [Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp, ← hτ.isoOfHomeo_coreHomeomorph_hom,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end Thom

/-! ### Maps meeting the core of a framed tube once -/

section Transverse

variable {V : Type u} [NormedAddCommGroup V] {E B E' B' : _root_.TopCat.{u}} {p : E ⟶ B}
  {p' : E' ⟶ B'} {S : Type*} {τ : S × V → B} {s : B' ⟶ B} {g : E' ⟶ E} {b' : B'} {ε : ℝ}

private lemma mapsTo_chartBall_tubeBall (hg : g ≫ p = p' ≫ s) (e : OpenPartialHomeomorph B' V)
    (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x) :
    MapsTo g (p' ⁻¹' e.chartBall b' ε) (p ⁻¹' IsFramedTube.tubeBall τ ε) :=
  g.mapsTo_preimage_of_comp_eq_comp hg fun x hx ↦ by
    obtain ⟨y, hy⟩ := hs x hx
    rw [← hy]
    exact IsFramedTube.apply_mem_tubeBall y
      (by simpa [mem_ball, dist_eq_norm] using ((e.mem_chartBall).1 hx).2)

variable [TopologicalSpace S] {f : S → B}

private lemma normalCoordinate_apply_comp (hτ : IsFramedTube f τ) (hg : g ≫ p = p' ≫ s)
    (e : OpenPartialHomeomorph B' V) (hε : ball (e b') ε ⊆ e.target)
    (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x) (x : E')
    (hx : p' x ∈ e.chartBall b' ε) :
    _root_.TopCat.ofHom (hτ.normalCoordinate ε) ⟨p (g x), mapsTo_chartBall_tubeBall hg e hs hx⟩ =
      (_root_.TopCat.isoOfHomeo (X := _root_.TopCat.of (e.chartBall b' ε))
        (Y := _root_.TopCat.of (ball (0 : V) ε)) (e.chartBallHomeomorph hε)).hom ⟨p' x, hx⟩ := by
  obtain ⟨y, hy⟩ := hs _ hx
  apply Subtype.ext
  exact (hτ.normalCoordinate_eq_of_eq (x := y)
    ((ConcreteCategory.congr_hom hg x).trans hy.symm)).trans
    (e.coe_chartBallHomeomorph_apply hε ⟨p' x, hx⟩).symm

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [T1Space B']

/-- *The shriek maps of a framed submanifold and of a transverse point commute*
(Barraud–Damian–Humilière–Oancea, proof of Lemma 7.7). Let $`\tau : S \times V \to B` be a framed
tube around $`f : S \to B` with closed core, let $`s : B' \to B` meet the core only at {lean}`b'`,
and let {lean}`e` be a chart of {lean}`B'` at {lean}`b'` such that every point $`x` of its ball
{lean}`e.chartBall b' ε` is mapped to $`\tau(y, e(x) - e(b'))` for some $`y`: near {lean}`b'`, the
normal coordinate of {lean}`s` is the chart. Let $`g : E' \longrightarrow E` be a map of Serre
fibrations over {lean}`s`. Then the shriek map
$`H_{n+r}(E, E \setminus p^{-1}(f(S))) \cong H_n(p^{-1}(f(S)))` of the core
({name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso`) composed with the map induced by
{lean}`g` is the shriek map $`H_{n+r}(E', E' \setminus p'^{-1}(b')) \cong H_n(p'^{-1}(b'))` of the
point ({name}`TauCeti.TopCat.singularHomologyComplFiberIso`) composed with the map induced by the
restriction $`p'^{-1}(b') \to p^{-1}(f(S))` of {lean}`g`. -/
@[reassoc]
theorem singularHomologyComplPreimageCoreIso_hom_naturality (hτ : IsFramedTube f τ)
    (hg : g ≫ p = p' ≫ s) (e : OpenPartialHomeomorph B' V) (hb : b' ∈ e.source)
    (hε : ball (e b') ε ⊆ e.target) (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x)
    (hsf : ∀ x, s x ∈ range f → x = b') {R : Type*} [Ring R] (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) (hε₀ : 0 < ε) (hp : serreFibrations p) (hp' : serreFibrations p')
    (n m : ℕ) (h : n + finrank ℝ V = m) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap g (g.mapsTo_compl_preimage_of_comp_eq_comp hg hsf)) M m ≫
        (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ hp n m h).hom =
      (singularHomologyComplFiberIso M e hb hε hε₀ hp' n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (g.preimageMapOver hg
            (mapsTo_singleton.2 (hτ.apply_mem_range_of_chartBall e hb hs hε₀))) := by
  rw [singularHomologyComplFiberIso_def]
  refine (singularHomologyComplPreimageIso_hom_naturality hτ.normalCoordinate_eq_zero_iff
    (e.isoOfHomeo_chartBallHomeomorph_hom_eq_zero_iff hε hb)
    (singleton_subset_iff.2 (e.mem_chartBall_self hb hε₀)) (mapsTo_chartBall_tubeBall hg e hs)
    (normalCoordinate_apply_comp hτ hg e hε hs) (g.mapsTo_compl_preimage_of_comp_eq_comp hg hsf) M
    (hτ.isOpen_tubeBall ε) hfc (hτ.range_subset_tubeBall hε₀) (e.isOpen_chartBall b' ε)
    isClosed_singleton hp hp' (mem_serreFibrations_normalCoordinate hτ ε)
    (serreFibrations.of_isIso _) (convex_ball 0 ε) (ball_mem_nhds 0 hε₀) n m h).trans ?_
  -- Both restrictions of `g` send a point `x` of `p'⁻¹(b')` to `g x`.
  congr 2
  ext x
  exact (g.coe_preimageMapOver_apply hg _ x).symm

/-- *The shriek maps of a framed submanifold and of a transverse point commute, on classes*
(Barraud–Damian–Humilière–Oancea, proof of Lemma 7.7). In the setting of
{name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality`, for
$`\alpha \in H_{n+r}(E')` the shriek map of the core sends $`g_* \alpha` to the image under the
restriction $`p'^{-1}(b') \to p^{-1}(f(S))` of {lean}`g` of the shriek map
$`j_! \alpha \in H_n(p'^{-1}(b'))` of the point: $`j_{f(S)!}(g_* \alpha) = (g|)_*(j_! \alpha)`. -/
theorem singularHomologyComplPreimageCoreIso_singularHomologyπ_homologyMap (hτ : IsFramedTube f τ)
    (hg : g ≫ p = p' ≫ s) (e : OpenPartialHomeomorph B' V) (hb : b' ∈ e.source)
    (hε : ball (e b') ε ⊆ e.target) (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x)
    (hsf : ∀ x, s x ∈ range f → x = b') {R : Type*} [Ring R] (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) (hε₀ : 0 < ε) (hp : serreFibrations p) (hp' : serreFibrations p')
    (n m : ℕ) (h : n + finrank ℝ V = m)
    (α : ((_root_.TopCat.toSSet.obj E').homology M m : ModuleCat.{u} R)) :
    (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ hp n m h).hom.hom
        (((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ M m).hom
          ((SSet.homologyMap (_root_.TopCat.toSSet.map g) M m).hom α)) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (g.preimageMapOver hg
            (mapsTo_singleton.2 (hτ.apply_mem_range_of_chartBall e hb hs hε₀)))).hom
        ((singularHomologyComplFiberIso M e hb hε hε₀ hp' n m h).hom.hom
          ((fiberLocalization M p' b' m).hom α)) := by
  have hπ : SSet.homologyMap (_root_.TopCat.toSSet.map g) M m ≫
        (TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ M m =
      fiberLocalization M p' b' m ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap g (g.mapsTo_compl_preimage_of_comp_eq_comp hg hsf)) M m := by
    have hnat := TopPair.singularHomologyπ_naturality
      (TopPair.ofSubsetMap g (g.mapsTo_compl_preimage_of_comp_eq_comp (T := {b'}) hg hsf)) M m
    rw [TopPair.ofSubsetMap_fst] at hnat
    -- `hnat` is stated on the `TopPair.ofSubset` carriers, which are definitionally equal to `E`,
    -- `E'` and `fiberLocalization`.
    exact hnat
  have hcomp : (SSet.homologyMap (_root_.TopCat.toSSet.map g) M m ≫
        (TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ M m) ≫
        (singularHomologyComplPreimageCoreIso hτ M hfc hε₀ hp n m h).hom =
      fiberLocalization M p' b' m ≫
        (singularHomologyComplFiberIso M e hb hε hε₀ hp' n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (g.preimageMapOver hg
            (mapsTo_singleton.2 (hτ.apply_mem_range_of_chartBall e hb hs hε₀))) := by
    rw [hπ, Category.assoc,
      singularHomologyComplPreimageCoreIso_hom_naturality hτ hg e hb hε hs hsf]
  have hval := congrArg (fun φ ↦ φ.hom α) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hval
  -- `simp` does not rewrite the inner `SSet.homologyMap ... ≫ singularHomologyπ` via
  -- `ModuleCat.hom_comp` because `singularHomologyπ` has domain `(TopPair.ofSubset _).right`;
  -- `ModuleCat.comp_apply` unifies the definitional equality.
  exact (congrArg _ (ModuleCat.comp_apply
    (SSet.homologyMap (_root_.TopCat.toSSet.map g) M m)
    ((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ M m) α)).symm.trans hval

/-- *Classes of infinite order along the core of a framed tube* (Barraud–Damian–Humilière–Oancea,
Lemma 7.7). In the setting of
{name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality`, suppose the restriction
$`p'^{-1}(b') \to p^{-1}(f(S))` of {lean}`g` is injective on $`H_n`, as it is for the fibration of
maps $`S^2 \to Q` over a highly connected core. If the shriek map $`j_! \alpha \in H_n(p'^{-1}(b'))`
of the point has infinite order, then so does the shriek map of the core of $`g_* \alpha`. -/
theorem not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso (hτ : IsFramedTube f τ)
    (hg : g ≫ p = p' ≫ s) (e : OpenPartialHomeomorph B' V) (hb : b' ∈ e.source)
    (hε : ball (e b') ε ⊆ e.target) (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x)
    (hsf : ∀ x, s x ∈ range f → x = b') {R : Type*} [Ring R] (M : ModuleCat.{u} R)
    (hfc : IsClosed (range f)) (hε₀ : 0 < ε) (hp : serreFibrations p) (hp' : serreFibrations p')
    (n m : ℕ) (h : n + finrank ℝ V = m)
    (hinj : Function.Injective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (g.preimageMapOver hg
          (mapsTo_singleton.2 (hτ.apply_mem_range_of_chartBall e hb hs hε₀)))).hom)
    {α : ((_root_.TopCat.toSSet.obj E').homology M m : ModuleCat.{u} R)}
    (hα : ¬ IsOfFinAddOrder ((singularHomologyComplFiberIso M e hb hε hε₀ hp' n m h).hom.hom
      ((fiberLocalization M p' b' m).hom α))) :
    ¬ IsOfFinAddOrder ((singularHomologyComplPreimageCoreIso hτ M hfc hε₀ hp n m h).hom.hom
      (((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ M m).hom
        ((SSet.homologyMap (_root_.TopCat.toSSet.map g) M m).hom α))) := by
  rw [singularHomologyComplPreimageCoreIso_singularHomologyπ_homologyMap hτ hg e hb hε hs hsf M
    hfc hε₀ hp hp' n m h]
  exact (Function.Injective.isOfFinAddOrder_iff (f := LinearMap.toAddMonoidHom _) hinj).not.2 hα

/-- *Classes of infinite order along a highly connected core* (Barraud–Damian–Humilière–Oancea,
Lemma 7.7). In the setting of
{name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso_hom_naturality`, with coefficients in a
ring {lean}`R`, suppose that the core $`f(S)` has trivial homotopy groups $`\pi_k` at {lean}`s b'`
for every $`k \le N`, and that {lean}`g` restricted to the fibres $`p'^{-1}(b') \to p^{-1}(s b')` is
injective on $`H_n` for some $`n < N`, for instance because {lean}`g` is the projection of the
pullback of {lean}`p` along {lean}`s`. If the shriek map $`j_! \alpha \in H_n(p'^{-1}(b'))` of the
point has infinite order, then so does the shriek map of the core of $`g_* \alpha`: the inclusion
$`p^{-1}(s b') \to p^{-1}(f(S))` is injective on $`H_n`
({name}`TauCeti.TopCat.isIso_singularHomologyMap_preimageInclusion`). -/
theorem not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso_of_subsingleton_homotopyGroup
    (hτ : IsFramedTube f τ) (hg : g ≫ p = p' ≫ s) (e : OpenPartialHomeomorph B' V)
    (hb : b' ∈ e.source) (hε : ball (e b') ε ⊆ e.target)
    (hs : ∀ x ∈ e.chartBall b' ε, ∃ y, τ (y, e x - e b') = s x)
    (hsf : ∀ x, s x ∈ range f → x = b') (hfc : IsClosed (range f)) {R : Type u} [Ring R]
    (hε₀ : 0 < ε) (hp : serreFibrations p) (hp' : serreFibrations p') {n m N : ℕ}
    (h : n + finrank ℝ V = m) (hn : n < N)
    (hY : ∀ k ≤ N,
      Subsingleton (π_ k (range f) ⟨s b', hτ.apply_mem_range_of_chartBall e hb hs hε₀⟩))
    (hinj : Function.Injective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).map
          (g.preimageMapOver (T := {b'}) hg (mapsTo_singleton.2 (mem_singleton (s b'))))).hom)
    {α : ((_root_.TopCat.toSSet.obj E').homology (ModuleCat.of R R) m : ModuleCat.{u} R)}
    (hα : ¬ IsOfFinAddOrder
      ((singularHomologyComplFiberIso (ModuleCat.of R R) e hb hε hε₀ hp' n m h).hom.hom
        ((fiberLocalization (ModuleCat.of R R) p' b' m).hom α))) :
    ¬ IsOfFinAddOrder
      ((singularHomologyComplPreimageCoreIso hτ (ModuleCat.of R R) hfc hε₀ hp n m h).hom.hom
        (((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ (ModuleCat.of R R) m).hom
          ((SSet.homologyMap (_root_.TopCat.toSSet.map g) (ModuleCat.of R R) m).hom α))) := by
  refine not_isOfFinAddOrder_singularHomologyComplPreimageCoreIso hτ hg e hb hε hs hsf
    (ModuleCat.of R R) hfc hε₀ hp hp' n m h ?_ hα
  have := isIso_singularHomologyMap_preimageInclusion R
    (mem_serreFibrations_restrictPreimage hp (range f))
    (hτ.apply_mem_range_of_chartBall e hb hs hε₀) hY hn
  rw [← g.preimageMapOver_comp_preimageInclusion hg (T := {b'})
      (mapsTo_singleton.2 (mem_singleton (s b'))) (hτ.apply_mem_range_of_chartBall e hb hs hε₀),
    Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).comp hinj

end Transverse

end TopCat

/-! ### Fundamental classes along the core -/

/-- *The shriek map of a framed submanifold sends fundamental classes to fundamental classes.* Let
$`\tau : S \times V \to B` be a framed tube around $`f : S \to B` with closed core $`f(S)`, where
{lean}`V` is a real normed space of finite dimension $`r` and {lean}`S` is a $`T_1` space, and let
$`p : E \longrightarrow B` be a Serre fibration, trivial over the part $`\tau(S \times D)` of the
tube over a ball $`D` about $`0`, with fibre a $`T_1` space. If $`\mu \in H_{n+r}(E; R)` is a
fundamental class of {lean}`E`, then its image under the shriek map
$`j_! : H_{n+r}(E) \to H_{n+r}(E, E \setminus p^{-1}(f(S))) \cong H_n(p^{-1}(f(S)))` of the
inclusion of the core ({name}`TauCeti.TopCat.singularHomologyComplPreimageCoreIso`) is a fundamental
class of $`p^{-1}(f(S))`. For {lean}`p` the identity of a closed manifold {lean}`B`, trivial with a
one-point fibre, this is the identity $`j_![B] = [f(S)]` for a framed closed submanifold, and for a
fibre bundle of closed manifolds trivial over the tube the identity $`j_![E] = [E|_{f(S)}]`, up to
the orientation conventions which {name}`TauCeti.IsFundamentalClass` leaves free. -/
theorem IsFundamentalClass.singularHomologyComplPreimageCoreIso_hom_singularHomologyπ
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E B : _root_.TopCat.{u}} {p : E ⟶ B} {S : Type u} [TopologicalSpace S] [T1Space S]
    {f : S → B} {τ : S × V → B} (hτ : IsFramedTube f τ) (hfc : IsClosed (range f))
    {R : Type u} [Ring R] {ε : ℝ} (hε₀ : 0 < ε) (hp : TopCat.serreFibrations p) {Y : Type u}
    [TopologicalSpace Y] [T1Space Y] (T : Bundle.Trivialization Y p)
    (hT : IsFramedTube.tubeBall τ ε ⊆ T.baseSet) {n m : ℕ} (h : n + finrank ℝ V = m)
    {μ : ((_root_.TopCat.toSSet.obj E).homology (ModuleCat.of R R) m : ModuleCat.{u} R)}
    (hμ : IsFundamentalClass μ) :
    IsFundamentalClass (M := p ⁻¹' range f)
      ((TopCat.singularHomologyComplPreimageCoreIso hτ (ModuleCat.of R R) hfc hε₀ hp n m h).hom.hom
        (((TopPair.ofSubset (p ⁻¹' range f)ᶜ).singularHomologyπ (ModuleCat.of R R) m).hom μ)) :=
  IsFundamentalClass.singularHomologyComplPreimageIso_hom_singularHomologyπ
    hτ.normalCoordinate_eq_zero_iff (hτ.isOpen_tubeBall ε) hfc (hτ.range_subset_tubeBall hε₀)
    (hτ.tubeBallTrivialization T hT)
    (fun z ↦ (hτ.tubeBallTrivialization_apply_fst T hT z).trans
      (TopCat.normalCoordinateProj_apply ..).symm)
    hp (TopCat.mem_serreFibrations_normalCoordinate hτ ε) (convex_ball 0 ε)
    (ball_mem_nhds 0 hε₀) h hμ

end TauCeti
