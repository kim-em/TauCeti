/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer
public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth centre as an inverse limit of centres of Hecke algebras

Let $`G` be a topological group and $`A` a commutative ring. An element $`z` of the smooth centre
$`Z(G, A)` ({name}`TauCeti.SmoothCenter`) acts on the permutation representation $`A[G / K]` of each
open subgroup $`K` by an intertwining map commuting with all intertwining endomorphisms, so by a
central element of the Hecke algebra $`\operatorname{End}_G(A[G / K])`, which is $`H(G, K; A)`
through
{name (scope := "TauCeti.RepresentationTheory.OfMulAction.Hecke.Basic")}`TauCeti.PermutationHecke.toIntertwiningMapAlgEquiv`.
This is the $`A`-algebra homomorphism {forward}`TauCeti.SmoothCenter.levelCenter` at level K. For
$`K' \le K` its components are compatible with the projection $`p : A[G / K'] \to A[G / K]`, and
when $`[K : K']` is finite and invertible in $`A` this says that the component at $`K` is the
transition $`p \circ (\cdot) \circ [K : K']^{-1} tr` of the component at $`K'`
({name}`Representation.cosetCenterCompress`), where $`\operatorname{tr}` is the transfer.

Fix a family $`\mathcal{K}` of compact open subgroups of invertible pro-order in $`A`
({name}`TauCeti.HasUnitProOrder`) such that every open subgroup contains a member of $`\mathcal{K}`:
for instance all of them when $`G` has cofinal invertible pro-order
({name}`TauCeti.HasCofinalUnitProOrder`), or the open pro-$`p` subgroups of a locally pro-$`p` group
when $`p` is invertible in $`A`. The compatible families $`(c_K)_{K \in \mathcal{K}}` of central
elements form the subalgebra {forward}`TauCeti.SmoothCenter.levelCenterLimit` of $`\mathcal{K}`
of the product, the inverse limit of the centres of the Hecke algebras along the transitions
({forward}`TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`). The main result is
that the components of $`z` identify the smooth centre with this limit
({forward}`TauCeti.SmoothCenter.levelCenterEquiv`),

$`Z(G, A) \simeq \lim_{K \in \mathcal{K}} Z(H(G, K; A))`.

Injectivity is detection of the centre on the generators $`A[G / K]`
({name}`TauCeti.SmoothCenter.ext_of_ofMulAction_quotient_of_exists_le_stabilizer`). For surjectivity
a compatible family $`c` acts on a vector $`v` of a smooth representation $`V` fixed by
$`K \in \mathcal{K}` through the intertwining map $`\varphi_v : A[G / K] \to V`, $`g K \mapsto g v`,
as $`\varphi_v (c_K [K])`. Since the transition along a retraction intertwines every map between
levels and not only the projection ({name}`Representation.cosetCenterCompress_comp`), the family
satisfies $`c_K \circ \chi = \chi \circ c_{K'}` for every intertwining map
$`\chi : A[G / K'] \to A[G / K]` with $`K' \le K` in $`\mathcal{K}`
({forward}`TauCeti.SmoothCenter.comp_eq_comp_of_mem_levelCenterLimit`), which makes this action
independent of $`K`, linear, $`G`-equivariant and natural in $`V`.

## Main definitions

* {forward}`TauCeti.SmoothCenter.levelCenter` at level K: the component
  $`Z(G, A) \to Z(\operatorname{End}_G(A[G / K]))`.
* {forward}`TauCeti.SmoothCenter.levelCenterLimit` of $`\mathcal{K}`: the compatible families of
  central elements of the Hecke algebras of the levels in $`\mathcal{K}`.
* {forward}`TauCeti.SmoothCenter.toLevelCenterLimit` of $`\mathcal{K}`: the family of components of
  an element of $`Z(G, A)`.
* {forward}`TauCeti.SmoothCenter.levelCenterEquiv`: the isomorphism
  $`Z(G, A) \simeq \lim_{K \in \mathcal{K}} Z(H(G, K; A))`.

## Main results

* {forward}`TauCeti.SmoothCenter.cosetCenterCompress_levelCenter`: the components are compatible
  with the transitions.
* {forward}`TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`: the limit is taken
  along the transitions.
* {forward}`TauCeti.SmoothCenter.toLevelCenterLimit_injective`,
  {forward}`TauCeti.SmoothCenter.toLevelCenterLimit_surjective`: the family of components is
  injective and surjective onto the limit.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 and §4.2, p. 19.
* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459, Definition I.9.2(i), p. 34.
-/

public section
noncomputable section

open CategoryTheory Representation

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-! ### The component at a level -/

/-- The action of {lean}`z` on $`A[G / K]` is central in $`\operatorname{End}_G(A[G / K])`, by
naturality of {lean}`z`. -/
private theorem app_mem_center (z : SmoothCenter.{max u v} A G) (K : OpenSubgroup G) :
    (z.app (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))).hom.hom ∈
      Subalgebra.center A (IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G)))
        (ofMulAction A G (G ⧸ (K : Subgroup G)))) :=
  Subalgebra.mem_center_iff.2 fun b ↦ IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    have := congr($(z.naturality (X := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (Y := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (ObjectProperty.homMk (Rep.ofHom b))).hom.hom x)
    simpa using this.symm

/-- *The component of the smooth centre at a level.* For an open subgroup {lean}`K`, an element $`z`
of $`Z(G, A)` acts on $`A[G / K]` by a central element of the Hecke algebra
$`\operatorname{End}_G(A[G / K])`; this is an {lean}`A`-algebra homomorphism. -/
def levelCenter (K : OpenSubgroup G) :
    SmoothCenter.{max u v} A G →ₐ[A]
      Subalgebra.center A (IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G)))
        (ofMulAction A G (G ⧸ (K : Subgroup G)))) where
  toFun z := ⟨_, app_mem_center z K⟩
  map_one' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
  map_mul' z z' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr(($(CatCenter.mul_app' z z'
      (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G)))))).hom.hom x)
  map_zero' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
  map_add' z z' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simp [← ObjectProperty.ι_map, Functor.map_add, Rep.add_hom]
  commutes' a := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using algebraMap_app_hom_hom_apply a
      (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G)))) x

/-- The component of {lean}`z` at {lean}`K` is its action on $`A[G / K]`. -/
@[simp]
theorem coe_levelCenter (K : OpenSubgroup G) (z : SmoothCenter.{max u v} A G) :
    (levelCenter K z : IntertwiningMap _ _) =
      (z.app (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))).hom.hom :=
  (rfl)

/-- *The component at {lean}`K` determines the action on vectors fixed by {lean}`K`*: for every
intertwining map $`\psi : A[G / K] \to V` into a smooth representation,
$`z_V \circ \psi = \psi \circ z_K`. -/
theorem comp_levelCenter (K : OpenSubgroup G) (z : SmoothCenter.{max u v} A G)
    (V : SmoothRep.{max u v} A G)
    (ψ : IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G))) V.obj.ρ) :
    ψ.comp (levelCenter K z : IntertwiningMap _ _) = (z.app V).hom.hom.comp ψ :=
  IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr($(z.naturality (X := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (Y := V) (ObjectProperty.homMk (Rep.ofHom ψ))).hom.hom x).symm

/-- *The components are compatible with the transitions*: for $`K' \le K` with $`[K : K']` finite
and invertible in {lean}`A`, the transition of the component at {lean}`K'` is the component at
{lean}`K`. -/
@[simp]
theorem cosetCenterCompress_levelCenter {K' K : OpenSubgroup G}
    [Finite ((K : Subgroup G) ⧸ (K' : Subgroup G).subgroupOf K)] (h : (K' : Subgroup G) ≤ K)
    (hu : IsUnit ((K' : Subgroup G).relIndex K : A)) (z : SmoothCenter.{max u v} A G) :
    cosetCenterCompress h hu (levelCenter K' z) = levelCenter K z :=
  (cosetCenterCompress_eq_iff h hu).2
    (comp_levelCenter K' z (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (cosetProjection A h)).symm

/-! ### The inverse limit of the centres -/

omit [SeparatelyContinuousMul G] in
variable (A) in
/-- *The inverse limit of the centres of the Hecke algebras* of the levels in a family {lean}`𝒦` of
open subgroups: the families $`(c_K)_{K \in \mathcal{K}}` of central elements of
$`\operatorname{End}_G(A[G / K])` compatible with the projections, $`c_K \circ p = p \circ c_{K'}`
for $`K' \le K` and $`p : A[G / K'] \to A[G / K]`. When {lean}`𝒦` consists of compact open subgroups
of invertible pro-order, these are the families compatible with the transitions
({forward}`TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`). -/
def levelCenterLimit (𝒦 : Set (OpenSubgroup G)) :
    Subalgebra A ((K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))) where
  carrier := {c | ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K),
    (c K : IntertwiningMap _ _).comp (cosetProjection A h) =
      (cosetProjection A h).comp (c K' : IntertwiningMap _ _)}
  mul_mem' {c d} hc hd K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    have hd' := congr($(hd K K' h) x)
    have hc' := congr($(hc K K' h) ((d K').val x))
    simp only [IntertwiningMap.comp_apply] at hd' hc'
    simp [hd', hc']
  add_mem' {c d} hc hd K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr($(hc K K' h) x + $(hd K K' h) x)
  algebraMap_mem' a K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by simp

omit [SeparatelyContinuousMul G] in
/-- Defining characterization of {name}`levelCenterLimit`. -/
theorem mem_levelCenterLimit_iff {𝒦 : Set (OpenSubgroup G)}
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))} :
    c ∈ levelCenterLimit A 𝒦 ↔ ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K),
      (c K : IntertwiningMap _ _).comp (cosetProjection A h) =
        (cosetProjection A h).comp (c K' : IntertwiningMap _ _) :=
  Iff.rfl

/-- For $`K' \le K` in a family {lean}`𝒦` of compact open subgroups of invertible pro-order,
$`[K : K']` is finite and invertible in {lean}`A`. -/
private theorem isFiniteRelIndex_and_isUnit_relIndex {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K) (K K' : 𝒦) :
    ((K' : OpenSubgroup G) : Subgroup G).IsFiniteRelIndex K ∧
      IsUnit (((K' : OpenSubgroup G) : Subgroup G).relIndex K : A) :=
  ⟨Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (K' : OpenSubgroup G).isOpen
    (h𝒦 K K.property).left,
    (h𝒦 K K.property).right.isUnit_relIndex_openSubgroup (h𝒦 K K.property).left K'⟩

/-- *The limit is taken along the transitions*: when {lean}`𝒦` consists of compact open subgroups of
invertible pro-order, a family lies in {lean}`levelCenterLimit A 𝒦` if and only if its component at
$`K` is the transition of its component at $`K'` for all $`K' \le K` in {lean}`𝒦`. -/
theorem mem_levelCenterLimit_iff_cosetCenterCompress {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))} :
    c ∈ levelCenterLimit A 𝒦 ↔ ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K)
      (hu : IsUnit (((K' : OpenSubgroup G) : Subgroup G).relIndex K : A))
      [Finite (((K : OpenSubgroup G) : Subgroup G) ⧸
        ((K' : OpenSubgroup G) : Subgroup G).subgroupOf K)],
      cosetCenterCompress h hu (c K') = c K := by
  refine ⟨fun hc K K' h hu _ ↦ (cosetCenterCompress_eq_iff h hu).2 (hc K K' h), fun hc K K' h ↦ ?_⟩
  obtain ⟨_, hu⟩ := isFiniteRelIndex_and_isUnit_relIndex h𝒦 K K'
  exact (cosetCenterCompress_eq_iff h _).1 (hc K K' h hu)

/-- *A compatible family is intertwined by every map between levels*: for $`K' \le K` in a family
{lean}`𝒦` of compact open subgroups of invertible pro-order, $`c_K \circ \chi = \chi \circ c_{K'}`
for every intertwining map $`\chi : A[G / K'] \to A[G / K]`, not only the projection. -/
theorem comp_eq_comp_of_mem_levelCenterLimit {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))}
    (hc : c ∈ levelCenterLimit A 𝒦) {K K' : 𝒦} (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K)
    (χ : IntertwiningMap (ofMulAction A G (G ⧸ ((K' : OpenSubgroup G) : Subgroup G)))
      (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))) :
    (c K : IntertwiningMap _ _).comp χ = χ.comp (c K' : IntertwiningMap _ _) := by
  obtain ⟨_, hu⟩ := isFiniteRelIndex_and_isUnit_relIndex h𝒦 K K'
  rw [← (mem_levelCenterLimit_iff_cosetCenterCompress h𝒦).1 hc K K' h hu]
  exact cosetCenterCompress_comp h hu (c K') χ

variable (A) in
/-- The family of components of an element of the smooth centre at the levels in {lean}`𝒦`, a
compatible family. -/
def toLevelCenterLimit (𝒦 : Set (OpenSubgroup G)) :
    SmoothCenter.{max u v} A G →ₐ[A] levelCenterLimit A 𝒦 :=
  (AlgHom.pi fun K : 𝒦 ↦ levelCenter (K : OpenSubgroup G)).codRestrict _ fun z K _ h ↦
    (comp_levelCenter _ z (SmoothRep.of (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))
      (cosetProjection A h)).symm

/-- The component at {lean}`K` of the family of components of {lean}`z` is the component of
{lean}`z` at {lean}`K`. -/
@[simp]
theorem coe_toLevelCenterLimit_apply (𝒦 : Set (OpenSubgroup G)) (z : SmoothCenter.{max u v} A G)
    (K : 𝒦) :
    (toLevelCenterLimit A 𝒦 z).val K = levelCenter (K : OpenSubgroup G) z :=
  (rfl)

variable {𝒦 : Set (OpenSubgroup G)} (hcof : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U)
include hcof

/-- *The components at the levels in {lean}`𝒦` determine an element of the smooth centre*, when
every open subgroup contains a member of {lean}`𝒦`. -/
theorem toLevelCenterLimit_injective :
    Function.Injective (toLevelCenterLimit.{u, v} A 𝒦) := fun z z' hzz' ↦
  ext_of_ofMulAction_quotient_of_exists_le_stabilizer (· ∈ 𝒦)
    (fun V v ↦ (hcof ⟨_, IsSmooth.isOpen_stabilizer v⟩).imp fun _ hK ↦ hK)
    fun K hK ↦ ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
      simpa using congr_arg (fun c : levelCenterLimit A 𝒦 ↦ (c.val ⟨K, hK⟩).val) hzz'

/-! ### Surjectivity: the action of a compatible family -/

omit [SeparatelyContinuousMul G] in
/-- Every vector of a smooth representation is fixed by a level in {lean}`𝒦`. -/
private theorem exists_mem_le_stabilizer (V : SmoothRep.{max u v} A G) (v : V.obj) :
    ∃ K ∈ 𝒦, (K : Subgroup G) ≤ V.obj.ρ.stabilizer v :=
  hcof ⟨_, IsSmooth.isOpen_stabilizer v⟩

/-- The action of a compatible family {lean}`c` on a vector {lean}`v` fixed by a chosen level
$`K \in \mathcal{K}`: $`\varphi_v (c_K [K])`, for the intertwining map
$`\varphi_v : A[G / K] \to V`, $`g K \mapsto g v`. -/
private def limitFun (c : levelCenterLimit A 𝒦) (V : SmoothRep.{max u v} A G) (v : V.obj) :
    V.obj :=
  V.obj.ρ.cosetLift _ v (exists_mem_le_stabilizer hcof V v).choose_spec.right
    ((c.val ⟨_, (exists_mem_le_stabilizer hcof V v).choose_spec.left⟩).val
      (MonoidAlgebra.single ((1 : G) : G ⧸
        ((exists_mem_le_stabilizer hcof V v).choose : Subgroup G)) 1))

variable (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
include h𝒦

/-- *The action of a compatible family on a translate of a vector fixed by a level*: for
$`K \in \mathcal{K}` and an intertwining map $`\psi : A[G / K] \to V`, the action of {lean}`c` on
$`\psi(gK)` is $`\psi(c_K(gK))`. Every other property of the action follows from this. -/
private theorem limitFun_apply (c : levelCenterLimit A 𝒦) (V : SmoothRep.{max u v} A G) {K : 𝒦}
    (ψ : IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))) V.obj.ρ)
    (g : G) :
    limitFun hcof c V (ψ (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1)) =
      ψ ((c.val K).val
        (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1)) := by
  set w := ψ (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1)
  obtain ⟨hK₀, h₀⟩ := (exists_mem_le_stabilizer hcof V w).choose_spec
  set K₀ : 𝒦 := ⟨_, hK₀⟩
  -- A level `K₁ ∈ 𝒦` below `K₀`, `K` and the stabilizer of the coset `g K`.
  obtain ⟨K₁, hK₁, h₁⟩ := hcof ((K₀ : OpenSubgroup G) ⊓ (K : OpenSubgroup G) ⊓
    ⟨(ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))).stabilizer
      (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1),
      IsSmooth.isOpen_stabilizer _⟩)
  have h₁₀ : (K₁ : Subgroup G) ≤ (K₀ : OpenSubgroup G) := fun x hx ↦ (h₁ hx).left.left
  have h₁K : (K₁ : Subgroup G) ≤ (K : OpenSubgroup G) := fun x hx ↦ (h₁ hx).left.right
  have h₁g : (K₁ : Subgroup G) ≤
      (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))).stabilizer
        (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1) :=
    fun x hx ↦ (h₁ hx).right
  set χ := (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))).cosetLift _ _ h₁g
  -- The two factorizations of the intertwining map `A[G ⧸ K₁] → V` sending `K₁` to `w`.
  have hφ : (V.obj.ρ.cosetLift _ w h₀).comp (cosetProjection A h₁₀) = ψ.comp χ := by
    ext1
    simp [χ, w]
  have hp := congr($(comp_eq_comp_of_mem_levelCenterLimit h𝒦 c.property (K := K₀) (K' := ⟨K₁, hK₁⟩)
    h₁₀ (cosetProjection A h₁₀)) (MonoidAlgebra.single ((1 : G) : G ⧸ (K₁ : Subgroup G)) 1))
  have hχ := congr($(comp_eq_comp_of_mem_levelCenterLimit h𝒦 c.property (K := K) (K' := ⟨K₁, hK₁⟩)
    h₁K χ) (MonoidAlgebra.single ((1 : G) : G ⧸ (K₁ : Subgroup G)) 1))
  simp only [IntertwiningMap.comp_apply, cosetProjection_single] at hp hχ
  calc limitFun hcof c V w
      = V.obj.ρ.cosetLift _ w h₀ ((c.val K₀).val
          (MonoidAlgebra.single ((1 : G) : G ⧸ ((K₀ : OpenSubgroup G) : Subgroup G)) 1)) := rfl
    _ = ψ (χ ((c.val ⟨K₁, hK₁⟩).val
          (MonoidAlgebra.single ((1 : G) : G ⧸ (K₁ : Subgroup G)) 1))) := by
      rw [hp]
      exact congr($hφ _)
    _ = ψ ((c.val K).val
          (MonoidAlgebra.single (g : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1)) := by
      rw [← hχ]
      simp [χ]

/-- The action of a compatible family on a vector {lean}`v` fixed by any level $`K \in \mathcal{K}`
is $`\varphi_v (c_K [K])`. -/
private theorem limitFun_eq (c : levelCenterLimit A 𝒦) (V : SmoothRep.{max u v} A G) {K : 𝒦}
    {v : V.obj} (hv : ((K : OpenSubgroup G) : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    limitFun hcof c V v = V.obj.ρ.cosetLift _ v hv ((c.val K).val
      (MonoidAlgebra.single ((1 : G) : G ⧸ ((K : OpenSubgroup G) : Subgroup G)) 1)) := by
  simpa using limitFun_apply hcof h𝒦 c V (V.obj.ρ.cosetLift _ v hv) 1

/-- The action of a compatible family on a smooth representation, an intertwining endomorphism. -/
private def limitHom (c : levelCenterLimit A 𝒦) (V : SmoothRep.{max u v} A G) :
    IntertwiningMap V.obj.ρ V.obj.ρ where
  toFun := limitFun hcof c V
  map_add' v w := by
    obtain ⟨K, hK, hKvw⟩ := hcof (⟨_, IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) v⟩ ⊓
      ⟨_, IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) w⟩)
    have hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v := fun x hx ↦ (hKvw hx).left
    have hw : (K : Subgroup G) ≤ V.obj.ρ.stabilizer w := fun x hx ↦ (hKvw hx).right
    simpa [limitFun_eq hcof h𝒦 c V (K := ⟨K, hK⟩) hv, limitFun_eq hcof h𝒦 c V (K := ⟨K, hK⟩) hw]
      using limitFun_apply hcof h𝒦 c V (K := ⟨K, hK⟩)
        (V.obj.ρ.cosetLift _ v hv + V.obj.ρ.cosetLift _ w hw) 1
  map_smul' a v := by
    obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
    simpa [limitFun_eq hcof h𝒦 c V (K := ⟨K, hK⟩) hv]
      using limitFun_apply hcof h𝒦 c V (K := ⟨K, hK⟩) (a • V.obj.ρ.cosetLift _ v hv) 1
  isIntertwining' g := LinearMap.ext fun v ↦ by
    obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
    have := limitFun_apply hcof h𝒦 c V (K := ⟨K, hK⟩) (V.obj.ρ.cosetLift _ v hv) g
    -- The coset `g K` is the translate by `g` of the coset `K`.
    have hg : MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) (1 : A) =
        ofMulAction A G (G ⧸ (K : Subgroup G)) g
          (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1) := by
      simp [ofMulAction_single]
    simp only [hg, IntertwiningMap.isIntertwining] at this
    simpa [limitFun_eq hcof h𝒦 c V (K := ⟨K, hK⟩) hv] using this

/-- A compatible family, acting on every smooth representation, as an element of the smooth
centre. -/
private def ofLimit (c : levelCenterLimit A 𝒦) : SmoothCenter.{max u v} A G :=
  .of
    { app V := ObjectProperty.homMk (Rep.ofHom (limitHom hcof h𝒦 c V))
      naturality V W f := by
        ext v
        obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
        have := limitFun_apply hcof h𝒦 c W (K := ⟨K, hK⟩)
          (f.hom.hom.comp (V.obj.ρ.cosetLift _ v hv)) 1
        simpa [limitHom, limitFun_eq hcof h𝒦 c V (K := ⟨K, hK⟩) hv] using this }

/-- The element of the smooth centre given by {lean}`c` acts on {lean}`v` as {lean}`c` does. -/
private theorem ofLimit_app_hom_hom_apply (c : levelCenterLimit A 𝒦) (V : SmoothRep.{max u v} A G)
    (v : V.obj) : ((ofLimit hcof h𝒦 c).app V).hom.hom v = limitFun hcof c V v :=
  (rfl)

/-- The component at $`K \in \mathcal{K}` of the element of the smooth centre given by a compatible
family {lean}`c` is $`c_K`. -/
private theorem levelCenter_ofLimit (c : levelCenterLimit A 𝒦) (K : 𝒦) :
    levelCenter (K : OpenSubgroup G) (ofLimit hcof h𝒦 c) = c.val K :=
  Subtype.ext <| by
    ext1
    rw [coe_levelCenter, ofLimit_app_hom_hom_apply]
    simpa using limitFun_apply hcof h𝒦 c
      (SmoothRep.of (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))
      (IntertwiningMap.id _) 1

/-- *Every compatible family comes from the smooth centre*, when {lean}`𝒦` consists of compact open
subgroups of invertible pro-order and every open subgroup contains a member of {lean}`𝒦`. -/
theorem toLevelCenterLimit_surjective :
    Function.Surjective (toLevelCenterLimit.{u, v} A 𝒦) := fun c ↦
  ⟨ofLimit hcof h𝒦 c, Subtype.ext <| funext fun K ↦ levelCenter_ofLimit hcof h𝒦 c K⟩

/-- *The smooth centre is the inverse limit of the centres of the Hecke algebras.* Let {lean}`𝒦` be
a family of compact open subgroups of invertible pro-order in {lean}`A` such that every open
subgroup contains a member of {lean}`𝒦`. Taking components at the levels in {lean}`𝒦` identifies
$`Z(G, A)` with the compatible families of central elements of the Hecke algebras
$`\operatorname{End}_G(A[G / K])`, $`K \in \mathcal{K}`:
$`Z(G, A) \simeq \lim_{K \in \mathcal{K}} Z(H(G, K; A))`. -/
def levelCenterEquiv : SmoothCenter.{max u v} A G ≃ₐ[A] levelCenterLimit A 𝒦 :=
  AlgEquiv.ofBijective (toLevelCenterLimit A 𝒦)
    ⟨toLevelCenterLimit_injective hcof, toLevelCenterLimit_surjective hcof h𝒦⟩

/-- {name}`levelCenterEquiv` sends {lean}`z` to its family of components. -/
@[simp]
theorem levelCenterEquiv_apply (z : SmoothCenter.{max u v} A G) :
    levelCenterEquiv hcof h𝒦 z = toLevelCenterLimit A 𝒦 z :=
  (rfl)

/-- The element of the smooth centre corresponding to a compatible family {lean}`c` acts on
$`A[G / K]`, for $`K \in \mathcal{K}`, by $`c_K`. -/
@[simp]
theorem levelCenter_levelCenterEquiv_symm (c : levelCenterLimit A 𝒦) (K : 𝒦) :
    levelCenter (K : OpenSubgroup G) ((levelCenterEquiv hcof h𝒦).symm c) = c.val K := by
  have := congr_arg (fun d : levelCenterLimit A 𝒦 ↦ d.val K)
    ((levelCenterEquiv hcof h𝒦).apply_symm_apply c)
  rwa [levelCenterEquiv_apply, coe_toLevelCenterLimit_apply] at this

end TauCeti.SmoothCenter
