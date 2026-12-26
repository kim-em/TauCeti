/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.RepresentationTheory.Quiver.ModuleDecomposition` is imported publicly: the path algebra
-- `TauCeti.pathAlgebra` and the three pieces of data it carries on a module — the vertex component
-- `TauCeti.vertexComponent`, the path action `TauCeti.pathMap`, and the restriction
-- `TauCeti.vertexComponentMap` — all occur in the statements below.
public import TauCeti.RepresentationTheory.Quiver.ModuleDecomposition
-- `TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector` is imported publicly:
-- `TauCeti.dimVector` occurs in a statement below, and the module re-exports
-- `TauCeti.RepresentationTheory.Quiver.Representation.Basic`, hence `TauCeti.QuiverRep`, which is
-- the type this file constructs.
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
-- `Mathlib.Algebra.Category.ModuleCat.Algebra` is imported publicly for the two scoped instances
-- `ModuleCat.moduleOfAlgebraModule` and `ModuleCat.isScalarTower_of_algebra_moduleCat`, which give
-- an object of `ModuleCat (pathAlgebra k Q)` the `k`-structure that the declarations below ask of a
-- `kQ`-module; they are needed to state anything about `TauCeti.quiverRepFunctor` on objects.
public import Mathlib.Algebra.Category.ModuleCat.Algebra
-- `Mathlib.CategoryTheory.Linear.FunctorCategory` and `Mathlib.CategoryTheory.Linear.LinearFunctor`
-- supply the `k`-linear structure on `TauCeti.QuiverRep k Q` and the `Functor.Linear` class, in
-- which the linearity of `TauCeti.quiverRepFunctor` is stated.
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# The representation of a quiver carried by a module over its path algebra

{module}`TauCeti.RepresentationTheory.Quiver.ModuleDecomposition` equips a left module $`M` over the
path algebra $`kQ` of a finite quiver with the data of a representation of $`Q`: the $`k`-subspace
$`e_v M`, given by {name}`TauCeti.vertexComponent` applied to $`k`, $`M` and $`v` at each vertex,
the $`k`-linear map {name}`TauCeti.pathMap` along each path, and the restriction
{name}`TauCeti.vertexComponentMap` of a $`kQ`-linear map to those subspaces. This file assembles
that data into an object and a morphism of {name}`TauCeti.QuiverRep` for $`k` and $`Q`, bundles the
assignment as a functor from {name}`ModuleCat` over $`kQ` to {name}`TauCeti.QuiverRep` for $`k`
and $`Q`, and proves that functor *fully faithful*.

## Main definitions

* {forward}`TauCeti.quiverRepOfModule` applied to $`k`, $`Q`, $`M`: the representation
  $`v \mapsto e_v M` of $`Q` carried by a $`kQ`-module.
* {forward}`TauCeti.quiverRepHomOfModule` applied to $`k`, $`Q`, $`f`: the morphism of
  representations carried by a $`kQ`-linear map.
* {forward}`TauCeti.quiverRepHomComponent` applied to $`k`, $`Q`, φ, $`v`: the component at $`v` of
  a morphism between two such representations, retyped as a map $`e_v M \to e_v N` ($`k`-linear).
* {forward}`TauCeti.moduleHomOfQuiverRepHom` applied to $`k`, $`Q`, φ: the $`kQ`-linear map glued
  from those components, inverse to {forward}`TauCeti.quiverRepHomOfModule`.
* {forward}`TauCeti.quiverRepFunctor` applied to $`k`, $`Q`: the two previous assignments bundled
  as a functor from {name}`ModuleCat` over $`kQ` to {name}`TauCeti.QuiverRep` for $`k` and $`Q`, and
  {forward}`TauCeti.quiverRepFunctorFullyFaithful`: its full faithfulness.

## Main results

* {forward}`TauCeti.dimVector_quiverRepOfModule`: the dimension vector of
  {forward (full := TauCeti.quiverRepOfModule)}`quiverRepOfModule` applied to $`k`, $`Q`, $`M` is
  $`v \mapsto \dim_k(e_v M)`, and {forward}`TauCeti.finrank_eq_sum_dimVector_quiverRepOfModule`:
  over a finite-dimensional module its coordinates sum to $`\dim_k M`.
* {forward}`TauCeti.quiverRepHomOfModule_id` and {forward}`TauCeti.quiverRepHomOfModule_comp`: the
  assignment is functorial.
* {forward}`TauCeti.quiverRepHomOfModule_injective` and
  {forward}`TauCeti.quiverRepHomOfModule_moduleHomOfQuiverRepHom`: it is *injective* and
  *surjective* on $`\operatorname{Hom}`-sets, packaged as
  {forward}`TauCeti.quiverRepHomOfModule_bijective` and, on the bundled functor, as
  {forward}`TauCeti.quiverRepFunctorFullyFaithful`. The inverse laws for the explicit inverse are
  that surjectivity statement together with
  {forward}`TauCeti.moduleHomOfQuiverRepHom_quiverRepHomOfModule`.
* The functor is additive and $`k`-linear, so that on $`\operatorname{Hom}`-sets it is an
  isomorphism of $`k`-vector spaces and not merely a bijection; that is what makes a dimension
  computed for representations also one for $`kQ`-modules.

## Implementation notes

Both the module and the resulting representation are described through the _subspaces_ $`e_v M` of
$`M`, not through an abstract direct-sum carrier; that is what makes
{name}`TauCeti.vertexProjection` and the identity $`\sum_v e_v \cdot x = x`
({name}`TauCeti.sum_coe_vertexProjection`), both from
{module}`TauCeti.RepresentationTheory.Quiver.ModuleDecomposition`, available, and those two carry
the whole content of full faithfulness: injectivity is the fact that a $`kQ`-linear map is
determined by its restrictions to the components, and surjectivity glues the components of a
morphism back together, the naturality in the paths being exactly what makes the glued map
$`kQ`-linear.

The vertex set is finite throughout, as it must be: the unit $`1 = \sum_v e_v` of $`kQ` is a finite
sum of vertex idempotents, and without it a module is not the sum of its vertex components at all.
It is carried as {forward_lean}`[Finite Q]`, refined to {forward_lean}`[Fintype Q]` only where a sum
over the vertices is genuinely in a statement; elsewhere {name}`Fintype.ofFinite` supplies the
enumeration a proof or a body needs. The base is a field only because {name}`TauCeti.QuiverRep` is;
the underlying data of {module}`TauCeti.RepresentationTheory.Quiver.ModuleDecomposition` needs no
more than a commutative semiring. The $`k`-linear structure carried on $`M` alongside the
$`kQ`-action is asked for as a {name}`Module` instance of $`k` on $`M` with an {name}`IsScalarTower`
instance for $`k`, the path algebra {name}`TauCeti.pathAlgebra` of $`k` and $`Q`, and $`M`, not
extracted from the algebra, exactly as in that file. The three modules of the morphism section share
one universe, since {name}`ModuleCat` over $`k` — and hence {name}`TauCeti.QuiverRep` for $`k` and
$`Q` — has objects in a single universe. Those two hypotheses are what forces the source category of
{forward}`TauCeti.quiverRepFunctor` to be spelled with the scoped instances
{name}`ModuleCat.moduleOfAlgebraModule` and {name}`ModuleCat.isScalarTower_of_algebra_moduleCat` of
{module}`Mathlib.Algebra.Category.ModuleCat.Algebra`, which restrict the scalars of an object of
{name}`ModuleCat` over $`kQ` along {name}`algebraMap` from $`k` to $`kQ`; a file stating anything
about that functor must {lit}`open scoped ModuleCat` for the same reason.

A representation is a functor out of {forward_lean}`CategoryTheory.Paths Q`, whose objects are the
vertices of $`Q` only after unfolding the semireducible {name}`CategoryTheory.Paths`. Two devices
from the neighbouring files handle that: {tactic}`change Q at v` restates a quantified object as a
vertex, and the functorial equations of
{forward (full := TauCeti.quiverRepOfModule)}`quiverRepOfModule` are proved by first naming the
intended identity with the vertex-indexed {name}`TauCeti.pathMap_nil` and
{name}`TauCeti.pathMap_comp`, whose statements are then matched definitionally. The morphism-level
API is stated on {name}`ModuleCat` homomorphisms rather than on elements for the same reason: an
element of the value under {name}`Prefunctor.obj` of {forward}`TauCeti.quiverRepOfModule` for
$`k`, $`Q`, $`M` at $`v` is an element of $`e_v M` only up to unfolding, so a coercion of it to
$`M` does not elaborate. That is what {forward}`TauCeti.quiverRepHomComponent` is
for: it names the component of a morphism at the vertex-indexed type $`e_v M \to e_v N`
($`k`-linear) once and for all, and everything about the gluing is stated through it.

## References

This is the fully faithful half of the equivalence sending a module $`M` to the representation
$`v \mapsto e_v M`, with an arrow acting by left multiplication. Full faithfulness is proved here;
the essential surjectivity that completes the equivalence — a $`kQ`-module structure on
$`\bigoplus_v M_v` for a given representation — is
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.AsModule`, where the two halves
are assembled into
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`.

The equivalence itself is classical; see Assem--Simson--Skowroński, *Elements of the Representation
Theory of Associative Algebras I*, Ch. III, or Schiffler, _Quiver Representations_, Ch. 5.
-/

public section

namespace TauCeti

open CategoryTheory PathAlgebra

universe u v w t

section Object

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite Q]
variable (M : Type t) [AddCommGroup M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M]

/-- *The representation of {lean}`Q` carried by a module over its path algebra*: the vector space at
a vertex $`v` is the component $`e_v M`, and a path acts by left multiplication, carrying the
component at its source to the component at its target.

{attr}`@[expose]` is load-bearing rather than a leak: the _statements_ of
{forward}`TauCeti.quiverRepOfModule_map` and of {forward}`TauCeti.quiverRepHomOfModule` speak of
maps between the objects the values under {name}`Prefunctor.obj` of
{forward}`TauCeti.quiverRepOfModule` for $`k`, $`Q`, $`M` at $`v`, which only typecheck against
{name}`ModuleCat.of` applied to $`k` and $`e_v M` once this body is unfolded. -/
@[expose]
noncomputable def quiverRepOfModule : QuiverRep k Q where
  obj v := ModuleCat.of k (vertexComponent (Q := Q) k M v)
  map p := ModuleCat.ofHom (pathMap (Q := Q) k M p)
  map_id v := by
    -- the identity of `CategoryTheory.Paths` at a vertex is the trivial path there
    have h : pathMap (Q := Q) k M (𝟙 v) = LinearMap.id := pathMap_nil (Q := Q) k M v
    rw [h]
    rfl
  map_comp p q := by
    -- composition in `CategoryTheory.Paths` is concatenation of paths
    have h : pathMap (Q := Q) k M (p ≫ q)
        = (pathMap (Q := Q) k M q).comp (pathMap (Q := Q) k M p) :=
      pathMap_comp (Q := Q) k M p q
    rw [h, ModuleCat.ofHom_comp]

/-- The vector space of {lean}`quiverRepOfModule k Q M` at a vertex is the component of {lean}`M`
there. -/
@[simp]
theorem quiverRepOfModule_obj (v : Q) :
    (quiverRepOfModule k Q M).obj v = ModuleCat.of k (vertexComponent k M v) := (rfl)

/-- A path acts on {lean}`quiverRepOfModule k Q M` by left multiplication. -/
@[simp]
theorem quiverRepOfModule_map {a b : Q} (p : _root_.Quiver.Path a b) :
    (quiverRepOfModule k Q M).map p = ModuleCat.ofHom (pathMap k M p) := (rfl)

-- Not `@[simp]`: `TauCeti.dimVector_apply` already rewrites the left-hand side into a
-- `Module.finrank` of a vertex space, so tagging this would be a simp-normal-form violation
-- (`simpNF`). It is stated because that rewrite leaves the vertex indexed by `Paths.of`, a form no
-- lemma about `TauCeti.vertexComponent` matches.
/-- *The dimension vector of the representation carried by a module* is the vertexwise dimension
of its components. -/
theorem dimVector_quiverRepOfModule (v : Q) :
    dimVector (quiverRepOfModule k Q M) v = Module.finrank k (vertexComponent k M v) :=
  dimVector_apply _ v

/-- *The dimension vector of a finite-dimensional module sums to its dimension*: this is
{name}`TauCeti.finrank_eq_sum_finrank_vertexComponent` read on the associated representation. -/
theorem finrank_eq_sum_dimVector_quiverRepOfModule [Fintype Q] [Module.Finite k M] :
    Module.finrank k M = ∑ v : Q, dimVector (quiverRepOfModule k Q M) v := by
  simp only [dimVector_quiverRepOfModule]
  exact finrank_eq_sum_finrank_vertexComponent k M

end Object

section Morphism

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite Q]
variable {M N P : Type t} [AddCommGroup M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M] [AddCommGroup N] [Module k N]
  [Module (pathAlgebra k Q) N] [IsScalarTower k (pathAlgebra k Q) N] [AddCommGroup P]
  [Module k P] [Module (pathAlgebra k Q) P] [IsScalarTower k (pathAlgebra k Q) P]

/-- *The morphism of representations carried by a $`kQ`-linear map*: at each vertex it is the
restriction of the map to the components there, natural in the path by
{name}`TauCeti.vertexComponentMap_comp_pathMap`. -/
noncomputable def quiverRepHomOfModule (f : M →ₗ[pathAlgebra k Q] N) :
    quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N where
  app v := ModuleCat.ofHom (vertexComponentMap (Q := Q) k f v)
  -- both sides are `ModuleCat.ofHom` of the two composites, so this is the naturality of the
  -- restriction maps in the path, transported along `ModuleCat.ofHom`
  naturality {a b} p :=
    congrArg ModuleCat.ofHom (vertexComponentMap_comp_pathMap (a := a) (b := b) k f p)

@[simp]
theorem quiverRepHomOfModule_app (f : M →ₗ[pathAlgebra k Q] N) (v : Q) :
    (quiverRepHomOfModule k Q f).app v = ModuleCat.ofHom (vertexComponentMap k f v) :=
  (rfl)

/-- *The assignment is functorial*: the identity map goes to the identity morphism. -/
@[simp]
theorem quiverRepHomOfModule_id :
    quiverRepHomOfModule k Q (LinearMap.id : M →ₗ[pathAlgebra k Q] M)
      = 𝟙 (quiverRepOfModule k Q M) := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [quiverRepHomOfModule_app, vertexComponentMap_id]
  exact ModuleCat.ofHom_id

/-- *The assignment is functorial*: a composite goes to the composite. -/
@[simp]
theorem quiverRepHomOfModule_comp (f : M →ₗ[pathAlgebra k Q] N) (g : N →ₗ[pathAlgebra k Q] P) :
    quiverRepHomOfModule k Q (g.comp f)
      = quiverRepHomOfModule k Q f ≫ quiverRepHomOfModule k Q g := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [quiverRepHomOfModule_app, vertexComponentMap_comp]
  exact ModuleCat.ofHom_comp (vertexComponentMap k f v) (vertexComponentMap k g v)

/-- *Faithfulness*: a $`kQ`-linear map is determined by the morphism of representations it
carries, a module being the sum of its vertex components. -/
theorem quiverRepHomOfModule_injective :
    Function.Injective (quiverRepHomOfModule (k := k) (Q := Q) (M := M) (N := N)) := by
  intro f g hfg
  have hcomp : ∀ v : Q, vertexComponentMap (Q := Q) k f v = vertexComponentMap (Q := Q) k g v := by
    intro v
    have h := congrArg (fun φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N ↦ φ.app v) hfg
    rw [quiverRepHomOfModule_app, quiverRepHomOfModule_app] at h
    simpa using congrArg ModuleCat.Hom.hom h
  refine LinearMap.ext fun x ↦ ?_
  have key : ∀ v : Q, f ((vertexProjection k M v x : M)) = g ((vertexProjection k M v x : M)) := by
    intro v
    have h := congrArg
      (fun ψ : vertexComponent k M v →ₗ[k] vertexComponent k N v ↦
        (ψ (vertexProjection k M v x) : N))
      (hcomp v)
    simpa only [coe_vertexComponentMap_apply] using h
  let := Fintype.ofFinite Q
  calc f x = ∑ v : Q, f ((vertexProjection k M v x : M)) := by
        rw [← map_sum, sum_coe_vertexProjection]
    _ = ∑ v : Q, g ((vertexProjection k M v x : M)) := Finset.sum_congr rfl fun v _ ↦ key v
    _ = g x := by rw [← map_sum, sum_coe_vertexProjection]

/-- *The component at a vertex of a morphism between representations carried by modules*, named at
the vertex-indexed type $`e_v M \to e_v N` ($`k`-linear). It is the component of {lean}`φ` as a
{name}`ModuleCat` homomorphism, retyped: that is what lets its values be spoken of as elements of
$`e_v N`, which the object type of {name}`TauCeti.quiverRepOfModule` otherwise hides. -/
noncomputable def quiverRepHomComponent
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) (v : Q) :
    vertexComponent k M v →ₗ[k] vertexComponent k N v :=
  (φ.app v).hom

/-- *The components of a morphism commute with the action of a path.* This is the naturality of
{lean}`φ`, read at the vertex-indexed types. -/
theorem quiverRepHomComponent_comp_pathMap
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) {a b : Q}
    (p : _root_.Quiver.Path a b) :
    (quiverRepHomComponent k Q φ b).comp (pathMap (Q := Q) k M p)
      = (pathMap (Q := Q) k N p).comp (quiverRepHomComponent k Q φ a) :=
  congrArg ModuleCat.Hom.hom (φ.naturality p)

/-- The {lean}`k`-linear map underlying {forward}`TauCeti.moduleHomOfQuiverRepHom`: glue the
components of {lean}`φ` along the decomposition $`M = \bigoplus_v e_v M`. Private: only its
$`kQ`-linear upgrade is public. -/
private noncomputable def moduleHomAux [Fintype Q]
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) : M →ₗ[k] N where
  toFun x := ∑ v : Q, ((quiverRepHomComponent k Q φ v) (vertexProjection k M v x) : N)
  map_add' x y := by
    simp only [map_add, Submodule.coe_add]
    exact Finset.sum_add_distrib
  map_smul' r x := by
    simp only [map_smul, SetLike.val_smul, RingHom.id_apply, ← Finset.smul_sum]

private theorem moduleHomAux_apply [Fintype Q]
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) (x : M) :
    moduleHomAux k Q φ x
      = ∑ v : Q, ((quiverRepHomComponent k Q φ v) (vertexProjection k M v x) : N) :=
  (rfl)

/-- On the component at {lean}`v` the glued map is the component of {lean}`φ` there: the other
summands vanish, the projections at the other vertices killing $`e_v M`. -/
private theorem moduleHomAux_apply_of_mem [Fintype Q]
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) {v : Q} (x : vertexComponent k M v) :
    moduleHomAux k Q φ (x : M) = ((quiverRepHomComponent k Q φ v) x : N) := by
  -- the projection lemmas are stated on the ambient values in `M`, so `Subtype.ext` lifts them to
  -- the equalities in `eᵥ M` that the summands are built from
  have hfix : vertexProjection k M v (x : M) = x :=
    Subtype.ext (coe_vertexProjection_apply_of_mem x.property)
  have hkill : ∀ u : Q, u ≠ v → vertexProjection k M u (x : M) = 0 := fun u hu ↦
    Subtype.ext (coe_vertexProjection_apply_eq_zero_of_ne hu x.property)
  rw [moduleHomAux_apply, Finset.sum_eq_single v]
  · rw [hfix]
  · intro u _ hu
    rw [hkill u hu, map_zero, ZeroMemClass.coe_zero]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- *The glued map commutes with the action of a basis path.* This is
{name}`TauCeti.quiverRepHomComponent_comp_pathMap` once the two sums have been cut down: on the left
because a path lands in the component of its target, on the right because it annihilates every
component but that of its source. -/
private theorem moduleHomAux_ofPath_smul [Fintype Q]
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) {a b : Q}
    (p : _root_.Quiver.Path a b) (x : M) :
    moduleHomAux k Q φ ((ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • x)
      = (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • moduleHomAux k Q φ x := by
  have hmem : (ofPath (⟨a, b, p⟩ : Quiver.TotalPath Q) : pathAlgebra k Q) • x
      ∈ vertexComponent k M b := ofPath_smul_mem_vertexComponent p x
  have hleft : moduleHomAux k Q φ ((ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • x)
      = ((quiverRepHomComponent k Q φ b) ⟨_, hmem⟩ : N) := moduleHomAux_apply_of_mem k Q φ ⟨_, hmem⟩
  have hstep : (⟨_, hmem⟩ : vertexComponent k M b)
      = pathMap (Q := Q) k M p (vertexProjection k M a x) :=
    Subtype.ext (by
      rw [coe_pathMap_apply, coe_vertexProjection_apply, smul_smul, ofPath_mul_vertexIdempotent])
  have hnat := congrArg (fun ψ : vertexComponent k M a →ₗ[k] vertexComponent k N b ↦
    (ψ (vertexProjection k M a x) : N)) (quiverRepHomComponent_comp_pathMap k Q φ p)
  rw [hleft, hstep]
  refine .trans (by simpa using hnat) ?_
  -- the closing `rfl` of the rewrite is `TauCeti.coe_pathMap_apply`
  rw [moduleHomAux_apply, Finset.smul_sum, Finset.sum_eq_single a]
  · intro u _ hu
    exact ofPath_smul_eq_zero_of_ne_of_mem_vertexComponent p hu
      ((quiverRepHomComponent k Q φ u) (vertexProjection k M u x)).property
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The component of the morphism carried by a $`kQ`-linear map is the restriction of that map. -/
@[simp]
theorem quiverRepHomComponent_quiverRepHomOfModule (f : M →ₗ[pathAlgebra k Q] N) (v : Q) :
    quiverRepHomComponent k Q (quiverRepHomOfModule k Q f) v = vertexComponentMap k f v :=
  (rfl)

/-- *The $`kQ`-linear map recovered from a morphism of the associated representations.* It glues the
components of {lean}`φ` along the decomposition $`M = \bigoplus_v e_v M`; the naturality of
{lean}`φ` in the paths is exactly what makes the glued map commute with the action of the path
algebra.

Only {lean}`[Finite Q]` is asked for: the gluing needs an enumeration of the vertices, but no sum
over them occurs in the type, so {name}`Fintype.ofFinite` supplies one in the body. -/
noncomputable def moduleHomOfQuiverRepHom
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) : M →ₗ[pathAlgebra k Q] N :=
  let _ := Fintype.ofFinite Q
  { toFun := moduleHomAux k Q φ
    map_add' := map_add _
    map_smul' a x := by
      induction a using PathAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [add_smul, map_add, hf, hg]
      | single y c =>
        obtain ⟨b, c', p⟩ := y
        -- the induction hands the basis element in the `single` form, while
        -- `TauCeti.moduleHomAux_ofPath_smul` is stated on `TauCeti.ofPath`; the two differ by the
        -- scalar `c`, which `TauCeti.PathAlgebra.single_eq_smul_ofPath` extracts
        rw [single_eq_smul_ofPath, smul_assoc, map_smul, moduleHomAux_ofPath_smul,
          RingHom.id_apply, smul_assoc] }

/-- The recovered map, spelled out: glue the components of {lean}`φ` along the vertex projections.
-/
theorem moduleHomOfQuiverRepHom_apply [Fintype Q]
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) (x : M) :
    moduleHomOfQuiverRepHom k Q φ x
      = ∑ v : Q, ((quiverRepHomComponent k Q φ v) (vertexProjection k M v x) : N) := by
  -- the enumeration `Fintype.ofFinite Q` chosen in the body and the ambient one index the same
  -- sum, `Fintype Q` being a subsingleton
  obtain rfl : ‹Fintype Q› = Fintype.ofFinite Q := Subsingleton.elim _ _
  rfl

/-- *On a vertex component the recovered map is the component of {lean}`φ` there.* -/
theorem moduleHomOfQuiverRepHom_apply_of_mem
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) {v : Q}
    (x : vertexComponent k M v) :
    moduleHomOfQuiverRepHom k Q φ (x : M) = ((quiverRepHomComponent k Q φ v) x : N) := by
  let := Fintype.ofFinite Q
  exact moduleHomAux_apply_of_mem k Q φ x

/-- *Fullness*: every morphism of the associated representations is carried by a $`kQ`-linear map,
namely {name}`TauCeti.moduleHomOfQuiverRepHom`. -/
@[simp]
theorem quiverRepHomOfModule_moduleHomOfQuiverRepHom
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) :
    quiverRepHomOfModule k Q (moduleHomOfQuiverRepHom k Q φ) = φ := by
  refine NatTrans.ext (funext fun v ↦ ?_)
  change Q at v
  rw [quiverRepHomOfModule_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simp only [ModuleCat.hom_ofHom, coe_vertexComponentMap_apply]
  exact moduleHomOfQuiverRepHom_apply_of_mem k Q φ x

/-- *Faithfulness*, in inverse form: gluing the components of the morphism carried by a
$`kQ`-linear map returns that map. -/
@[simp]
theorem moduleHomOfQuiverRepHom_quiverRepHomOfModule (f : M →ₗ[pathAlgebra k Q] N) :
    moduleHomOfQuiverRepHom k Q (quiverRepHomOfModule k Q f) = f :=
  quiverRepHomOfModule_injective k Q
    (quiverRepHomOfModule_moduleHomOfQuiverRepHom k Q (quiverRepHomOfModule k Q f))

/-- *Fullness*, in existential form. -/
theorem exists_quiverRepHomOfModule_eq
    (φ : quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N) :
    ∃ f : M →ₗ[pathAlgebra k Q] N, quiverRepHomOfModule k Q f = φ :=
  ⟨moduleHomOfQuiverRepHom k Q φ, quiverRepHomOfModule_moduleHomOfQuiverRepHom k Q φ⟩

/-- *Full faithfulness on a $`\operatorname{Hom}`-set*: the $`kQ`-linear maps $`M \to N` are exactly
the morphisms {lean}`quiverRepOfModule k Q M ⟶ quiverRepOfModule k Q N`. With
{name}`TauCeti.quiverRepHomOfModule_id` and {name}`TauCeti.quiverRepHomOfModule_comp` this is one
half of
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`;
the other half is essential surjectivity. -/
theorem quiverRepHomOfModule_bijective :
    Function.Bijective (quiverRepHomOfModule (k := k) (Q := Q) (M := M) (N := N)) :=
  ⟨quiverRepHomOfModule_injective k Q, exists_quiverRepHomOfModule_eq k Q⟩

end Morphism

section Functor

-- the two instances of `Mathlib.Algebra.Category.ModuleCat.Algebra` that give the underlying type
-- of an object of `ModuleCat (pathAlgebra k Q)` its `k`-structure are scoped
open scoped ModuleCat

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite Q]

/-- *The functor from $`kQ`-modules to representations of {lean}`Q`*: it carries a module to
{name}`TauCeti.quiverRepOfModule` and a $`kQ`-linear map to {name}`TauCeti.quiverRepHomOfModule`,
the functoriality being {name}`TauCeti.quiverRepHomOfModule_id` and
{name}`TauCeti.quiverRepHomOfModule_comp`. This is the module-to-representation half of
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`,
and {forward}`TauCeti.quiverRepFunctorFullyFaithful` is its full faithfulness.

{attr}`@[expose]` here is load-bearing for the same reason as on {name}`TauCeti.quiverRepOfModule`:
the _statement_ of {forward}`TauCeti.quiverRepFunctor_map` speaks of a morphism between the objects
the values under {name}`Prefunctor.obj` of {forward}`TauCeti.quiverRepFunctor` for $`k` and $`Q` at
$`M`, which only typechecks against a morphism of {name}`TauCeti.quiverRepOfModule` once this body
is unfolded. -/
@[expose]
noncomputable def quiverRepFunctor : ModuleCat.{t} (pathAlgebra k Q) ⥤ QuiverRep k Q where
  obj M := quiverRepOfModule k Q M
  map f := quiverRepHomOfModule k Q f.hom
  map_id M := by rw [ModuleCat.hom_id]; exact quiverRepHomOfModule_id k Q
  map_comp f g := by rw [ModuleCat.hom_comp]; exact quiverRepHomOfModule_comp k Q f.hom g.hom

/-- The functor carries a module to the representation it carries. -/
@[simp]
theorem quiverRepFunctor_obj (M : ModuleCat.{t} (pathAlgebra k Q)) :
    (quiverRepFunctor k Q).obj M = quiverRepOfModule k Q M := (rfl)

/-- The functor carries a $`kQ`-linear map to the morphism of representations it carries. -/
@[simp]
theorem quiverRepFunctor_map {M N : ModuleCat.{t} (pathAlgebra k Q)} (f : M ⟶ N) :
    (quiverRepFunctor k Q).map f = quiverRepHomOfModule k Q f.hom := (rfl)

/-- *The functor from $`kQ`-modules to representations of {lean}`Q` is fully faithful*: this is
{name}`TauCeti.quiverRepHomOfModule_bijective`, with {name}`TauCeti.moduleHomOfQuiverRepHom` as the
explicit preimage. It is one half of
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`;
the other half is essential surjectivity, proved in
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.AsModule`. -/
noncomputable def quiverRepFunctorFullyFaithful :
    (quiverRepFunctor.{u, v, w, t} k Q).FullyFaithful where
  preimage {_ _} φ := ModuleCat.ofHom (moduleHomOfQuiverRepHom k Q φ)
  map_preimage φ := quiverRepHomOfModule_moduleHomOfQuiverRepHom k Q φ
  preimage_map f := by
    rw [quiverRepFunctor_map, moduleHomOfQuiverRepHom_quiverRepHomOfModule, ModuleCat.ofHom_hom]

instance : (quiverRepFunctor.{u, v, w, t} k Q).Full :=
  (quiverRepFunctorFullyFaithful k Q).full

instance : (quiverRepFunctor.{u, v, w, t} k Q).Faithful :=
  (quiverRepFunctorFullyFaithful k Q).faithful

/-- *The functor is additive*: a $`kQ`-linear map restricts to the vertex components
additively. -/
instance : (quiverRepFunctor.{u, v, w, t} k Q).Additive where
  map_add {M N f g} := by
    have key : ∀ x : Q, vertexComponentMap k (ModuleCat.Hom.hom f + ModuleCat.Hom.hom g) x
        = vertexComponentMap k (ModuleCat.Hom.hom f) x
          + vertexComponentMap k (ModuleCat.Hom.hom g) x :=
      fun x ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp)
    refine NatTrans.ext (funext fun x ↦ ?_)
    -- the rewrite by `NatTrans.app_add` is done before `change Q at x`, since it needs `x` as an
    -- object of `CategoryTheory.Paths Q`, while `quiverRepHomOfModule_app` needs it as a vertex
    rw [NatTrans.app_add]
    change Q at x
    rw [quiverRepFunctor_map, quiverRepFunctor_map, quiverRepFunctor_map,
      quiverRepHomOfModule_app, quiverRepHomOfModule_app, quiverRepHomOfModule_app,
      ModuleCat.hom_add, key x]
    -- the sum of morphisms of `ModuleCat k` left in the goal is the one of the preadditive
    -- structure on that category, which `ModuleCat.ofHom_add` is not stated for; the two are the
    -- same operation, but only `exact` identifies them, not the syntactic matching of `rw`
    exact ModuleCat.ofHom_add _ _

/-- *The functor is {lean}`k`-linear*: the vertex components of a $`kQ`-module are
{lean}`k`-subspaces, and restricting a $`kQ`-linear map to them is {lean}`k`-linear in the map. This
is what makes the functor compare {lean}`k`-dimensions of morphism spaces. -/
instance : (quiverRepFunctor.{u, v, w, t} k Q).Linear k where
  map_smul {M N} f r := by
    have key : ∀ x : Q, vertexComponentMap k (r • ModuleCat.Hom.hom f) x
        = r • vertexComponentMap k (ModuleCat.Hom.hom f) x :=
      fun x ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp)
    refine NatTrans.ext (funext fun x ↦ ?_)
    rw [NatTrans.app_smul]
    change Q at x
    rw [quiverRepFunctor_map, quiverRepFunctor_map, quiverRepHomOfModule_app,
      quiverRepHomOfModule_app, ModuleCat.hom_smul, key x]
    -- as for additivity, `ModuleCat.hom_smul` is the operation lemma for the scalar action left in
    -- the goal, and is supplied its argument explicitly because `rw` does not match it
    exact ModuleCat.hom_ext
      (ModuleCat.hom_smul (S := k) r
        (ModuleCat.ofHom (vertexComponentMap k (ModuleCat.Hom.hom f) x))).symm

end Functor

end TauCeti
