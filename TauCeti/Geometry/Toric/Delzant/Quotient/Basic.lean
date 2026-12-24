/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Toric.Delzant.Level
public import TauCeti.Topology.Algebra.ProperAction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Delzant quotient

Let $`i`, an additive group homomorphism from $`N` to $`V`, be an integral lattice and let $`(u, c)`
be a facet presentation of a polytope
$`\Delta = \{y \in V^* \mid c_j \le \langle y, u_j \rangle \text{ for every } j\}`. The torus
$`T = (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts on $`\mathbb{C}^{\iota}` by
$`z_j \mapsto \exp(-i \theta_j) z_j` ({name}`TauCeti.torusRotation`), with moment map
$`\langle \mu(z), t \rangle = \Sigma_j t_j (\tfrac{1}{2} |z_j|^2 + c_j)`
({name}`TauCeti.Toric.delzantMomentMap`). The kernel torus
$`N_{\Delta} = \ker (T \to V / 2\pi i(N))` of {name}`TauCeti.Toric.facetTorusHom` preserves the zero
level $`Z` of its moment map ({name}`TauCeti.Toric.delzantLevel`), and Delzant's construction
realizes $`\Delta` as the moment polytope of the quotient

$`M_{\Delta} = Z / N_{\Delta}` ({forward}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u`, $`c`).

This file constructs $`M_{\Delta}` as a topological space, the orbit space of the action of
$`N_{\Delta}` on $`Z`, together with the action of the residual torus and its moment map, and proves
the topological and orbit-theoretic properties of the reduced space:

* *Topology.* The projection $`Z \to M_{\Delta}` is an open quotient map. For a bounded polytope,
  such as a Delzant polytope, $`M_{\Delta}` is compact
  ({forward}`TauCeti.Toric.compactSpace_delzantQuotient`), since $`Z` is. For an integral lattice
  $`i`, the kernel torus is a closed, hence compact, subgroup of $`T`, so it acts properly on $`Z`
  and $`M_{\Delta}` is Hausdorff
  ({forward}`TauCeti.Toric.IsIntegralLattice.t2Space_delzantQuotient`).
* *The residual torus.* The kernel torus is normal in the commutative group $`T`, so the residual
  torus $`T / N_{\Delta}` acts continuously on $`M_{\Delta}` by the action of a quotient group on
  the orbits of its kernel ({name}`AddAction.orbitRel.Quotient.instAddActionQuotientAddGroup`). For
  a Delzant polytope and an integral lattice,
  {name (full := TauCeti.Toric.facetTorusHom)}`facetTorusHom` is surjective with kernel
  $`N_{\Delta}`, so $`T / N_{\Delta}` is the torus $`V / 2\pi i(N)`. Through it, $`T` itself acts
  continuously on $`M_{\Delta}` ({forward}`TauCeti.Toric.DelzantQuotient.vadd_mk`).
* *Stabilizers.* The class of $`\theta \in T` fixes the class of a point $`z \in Z` exactly when
  $`\theta` agrees with an element of $`N_{\Delta}` on the coordinates $`j` with $`z_j \ne 0`
  ({forward}`TauCeti.Toric.DelzantQuotient.coe_vadd_mk_eq_mk_iff`). In terms of the moment value
  $`y \in \Delta`, the coordinates with $`z_j = 0` are the facets active at $`y`
  ({forward}`TauCeti.Toric.DelzantQuotient.coe_vadd_eq_self_iff`): the isotropy of a point over a
  face of $`\Delta` is the image of the coordinate subtorus of the facets containing that face. In
  particular $`T / N_{\Delta}` acts freely over the interior of $`\Delta`
  ({forward}`TauCeti.Toric.DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty`), and for a
  Delzant polytope, which has interior points, it acts effectively
  ({forward}`TauCeti.Toric.IsDelzant.faithfulVAdd_delzantQuotient`).
* *The reduced moment map.* When the real normals $`i(u_j)` span $`V`, as they do for a Delzant
  polytope, a point $`z \in Z` determines a unique $`y \in V^*` with
  $`\tfrac{1}{2} |z_j|^2 + c_j = \langle y, u_j \rangle` for every $`j`, that is
  $`\mu(z) = \beta_{\mathbb{R}}^* y` for $`\beta_{\mathbb{R}} t = \Sigma_j t_j i(u_j)`. This $`y` is
  invariant under $`N_{\Delta}`, and defines the moment map $`\mu_{\Delta} : M_{\Delta} \to V^*` of
  the residual torus ({forward}`TauCeti.Toric.DelzantQuotient.reducedMomentMap`). It is continuous
  and invariant under the residual torus, its image is the polytope $`\Delta`
  ({forward}`TauCeti.Toric.DelzantQuotient.range_reducedMomentMap`), and its fibres are exactly the
  orbits of the residual torus
  ({forward}`TauCeti.Toric.DelzantQuotient.reducedMomentMap_eq_reducedMomentMap_iff`). When moreover
  $`\Delta` is bounded, $`M_{\Delta}` is compact, so $`\mu_{\Delta}` induces a homeomorphism from
  the orbit space of the residual torus onto $`\Delta`
  ({forward}`TauCeti.Toric.DelzantQuotient.orbitRelQuotientHomeomorph`).

The smooth structure on $`M_{\Delta}` and its reduced symplectic form are not constructed here.

## Main definitions

* {forward}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u`, $`c`: the orbit space $`Z / N_{\Delta}`,
  with the action of the residual torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota} / N_{\Delta}`.
* {forward}`TauCeti.Toric.DelzantQuotient.reducedMomentMap`: the moment map $`M_{\Delta} \to V^*` of
  the residual torus.
* {forward}`TauCeti.Toric.DelzantQuotient.lift`: the descent to $`M_{\Delta}` of a function on the
  level invariant under the kernel torus.
* {forward}`TauCeti.Toric.DelzantQuotient.orbitRelQuotientHomeomorph`: the homeomorphism from the
  orbit space of the residual torus onto $`\Delta`.

## Main results

* {forward}`TauCeti.Toric.compactSpace_delzantQuotient`,
  {forward}`TauCeti.Toric.IsIntegralLattice.t2Space_delzantQuotient`: $`M_{\Delta}` is compact and
  Hausdorff.
* {forward}`TauCeti.Toric.DelzantQuotient.coe_vadd_eq_self_iff`: the stabilizer of a point over
  $`y \in \Delta` is the image of the coordinate subtorus of the facets active at $`y`.
* {forward}`TauCeti.Toric.DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty`: the residual
  torus acts freely over the interior of $`\Delta`.
* {forward}`TauCeti.Toric.IsDelzant.faithfulVAdd_delzantQuotient`: the residual torus acts
  effectively.
* {forward}`TauCeti.Toric.DelzantQuotient.delzantMomentMap_eq_comp_reducedMomentMap`:
  $`\mu = \beta_{\mathbb{R}}^* \mu_{\Delta}`.
* {forward}`TauCeti.Toric.DelzantQuotient.range_reducedMomentMap`: the image of $`\mu_{\Delta}` is
  $`\Delta`.
* {forward}`TauCeti.Toric.DelzantQuotient.reducedMomentMap_eq_reducedMomentMap_iff`: the fibres of
  $`\mu_{\Delta}` are the orbits of the residual torus.
* {forward}`TauCeti.Toric.DelzantQuotient.coe_orbitRelQuotientHomeomorph_mk`: the orbit space
  homeomorphism sends the orbit of $`q` to $`\mu_{\Delta}(q)`.

## References

* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29.
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Set Real

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The quotient by the kernel torus -/

variable (i u c) in
/-- The Delzant quotient $`M_{\Delta} = Z / N_{\Delta}`: the orbit space of the action of the kernel
torus $`N_{\Delta} = \ker(\operatorname{facetTorusHom}(i, u, 2\pi))` on the zero level $`Z` of its
moment map. -/
def DelzantQuotient : Type _ :=
  AddAction.orbitRel.Quotient (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)

namespace DelzantQuotient

/-- The quotient topology on the Delzant quotient. -/
instance instTopologicalSpace : TopologicalSpace (DelzantQuotient i u c) :=
  inferInstanceAs (TopologicalSpace
    (AddAction.orbitRel.Quotient (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)))

/-- The projection from the level $`Z` onto the Delzant quotient. -/
def mk : delzantLevel i u c → DelzantQuotient i u c :=
  Quotient.mk _

theorem mk_surjective : Function.Surjective (mk (i := i) (u := u) (c := c)) :=
  Quotient.mk_surjective

/-- To prove a property of every point of the Delzant quotient, it suffices to prove it on the
class of every point of the level. -/
@[elab_as_elim]
protected theorem inductionOn {motive : DelzantQuotient i u c → Prop} (q : DelzantQuotient i u c)
    (h : ∀ x, motive (mk x)) : motive q :=
  Quotient.inductionOn q h

/-- Two points of the level have the same class exactly when they differ by an element of the
kernel torus. -/
theorem mk_eq_mk_iff {x y : delzantLevel i u c} :
    mk x = mk y ↔ ∃ θ ∈ (facetTorusHom i u (2 * π)).ker, θ +ᵥ y = x := by
  unfold mk DelzantQuotient
  rw [Quotient.eq, AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  exact ⟨fun ⟨θ, h⟩ ↦ ⟨θ, θ.property, h⟩, fun ⟨θ, hθ, h⟩ ↦ ⟨⟨θ, hθ⟩, h⟩⟩

/-- Elements of the kernel torus do not change the class of a point. -/
@[simp]
theorem mk_vadd_of_mem_ker {θ : ι → AddCircle (2 * π)} (hθ : θ ∈ (facetTorusHom i u (2 * π)).ker)
    (x : delzantLevel i u c) : mk (θ +ᵥ x) = mk x :=
  mk_eq_mk_iff.2 ⟨θ, hθ, rfl⟩

/-- A function on the level that is invariant under the kernel torus descends to the Delzant
quotient. -/
def lift {β : Type*} (f : delzantLevel i u c → β)
    (hf : ∀ θ ∈ (facetTorusHom i u (2 * π)).ker, ∀ x, f (θ +ᵥ x) = f x) :
    DelzantQuotient i u c → β :=
  AddAction.orbitRelQuotientLift f fun θ x ↦ hf θ θ.property x

@[simp]
theorem lift_mk {β : Type*} (f : delzantLevel i u c → β)
    (hf : ∀ θ ∈ (facetTorusHom i u (2 * π)).ker, ∀ x, f (θ +ᵥ x) = f x) (x : delzantLevel i u c) :
    lift f hf (mk x) = f x :=
  AddAction.orbitRelQuotientLift_mk x

/-- The projection from the level onto the Delzant quotient is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (i := i) (u := u) (c := c)) :=
  AddAction.isOpenQuotientMap_quotientMk

@[fun_prop]
theorem continuous_mk : Continuous (mk (i := i) (u := u) (c := c)) :=
  isOpenQuotientMap_mk.continuous

theorem continuous_lift {β : Type*} [TopologicalSpace β] {f : delzantLevel i u c → β}
    (hf : ∀ θ ∈ (facetTorusHom i u (2 * π)).ker, ∀ x, f (θ +ᵥ x) = f x) (hc : Continuous f) :
    Continuous (lift f hf) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (by
    simpa only [Function.comp_def, lift_mk] using hc)

/-! ### The residual torus action -/

/-- The action of the residual torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota} / N_{\Delta}` on the
Delzant quotient, descended from the action of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` on the
level. -/
instance : AddAction ((ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
    (DelzantQuotient i u c) :=
  inferInstanceAs (AddAction ((ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
    (AddAction.orbitRel.Quotient (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)))

/-- The residual torus acts on classes through representatives. -/
@[simp]
theorem coe_vadd_mk (θ : ι → AddCircle (2 * π)) (x : delzantLevel i u c) :
    (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ mk x = mk (θ +ᵥ x) :=
  (rfl)

instance : ContinuousVAdd ((ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
    (DelzantQuotient i u c) := by
  refine ⟨((QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    isOpenQuotientMap_mk).continuous_comp_iff).1 ?_⟩
  exact (continuous_mk.comp continuous_vadd).congr fun p ↦ (coe_vadd_mk p.1 p.2).symm

/-- The torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts on the Delzant quotient through the
residual torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota} / N_{\Delta}`. -/
instance : AddAction (ι → AddCircle (2 * π)) (DelzantQuotient i u c) :=
  AddAction.compHom _ (QuotientAddGroup.mk' (facetTorusHom i u (2 * π)).ker)

/-- An angle acts on the Delzant quotient as its class in the residual torus does. -/
theorem coe_vadd (θ : ι → AddCircle (2 * π)) (q : DelzantQuotient i u c) :
    (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ q = θ +ᵥ q :=
  (rfl)

/-- The torus acts on classes through representatives. -/
@[simp]
theorem vadd_mk (θ : ι → AddCircle (2 * π)) (x : delzantLevel i u c) :
    θ +ᵥ mk x = mk (θ +ᵥ x) :=
  coe_vadd_mk θ x

/-- The torus acts continuously on the Delzant quotient. -/
instance : ContinuousVAdd (ι → AddCircle (2 * π)) (DelzantQuotient i u c) :=
  ⟨(continuous_vadd.comp ((QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk
    continuous_snd)).congr fun p ↦ coe_vadd p.1 p.2⟩

/-! ### Topology -/

/-- *The Delzant quotient is Hausdorff.* For an integral lattice, the kernel torus is a closed,
hence compact, subgroup of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`, so its action on the level is
proper. -/
theorem _root_.TauCeti.Toric.IsIntegralLattice.t2Space_delzantQuotient (hi : IsIntegralLattice i) :
    T2Space (DelzantQuotient i u c) := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have : CompactSpace (facetTorusHom i u (2 * π)).ker :=
    isCompact_iff_compactSpace.1 (hi.isClosed_ker_facetTorusHom u (2 * π)).isCompact
  have := properVAdd_of_compactSpace (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)
  exact inferInstanceAs (T2Space
    (AddAction.orbitRel.Quotient (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)))

/-- *The Delzant quotient of a bounded polytope is compact*, as a quotient of the compact level.
This applies to every Delzant polytope. -/
theorem _root_.TauCeti.Toric.compactSpace_delzantQuotient [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) : CompactSpace (DelzantQuotient i u c) := by
  have : CompactSpace (delzantLevel i u c) :=
    isCompact_iff_compactSpace.1 (isCompact_delzantLevel hb)
  exact inferInstanceAs (CompactSpace
    (AddAction.orbitRel.Quotient (facetTorusHom i u (2 * π)).ker (delzantLevel i u c)))

/-! ### Stabilizers of the residual torus -/

/-- *Stabilizers of the residual torus.* The class of
$`\theta \in (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` in the residual torus fixes the class of
$`z \in Z` exactly when {lean}`θ` agrees with an element of the kernel torus on every coordinate
$`j` with $`z_j \ne 0`. -/
theorem coe_vadd_mk_eq_mk_iff {θ : ι → AddCircle (2 * π)} {x : delzantLevel i u c} :
    (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ mk x = mk x ↔
      ∃ n ∈ (facetTorusHom i u (2 * π)).ker,
        ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ≠ 0 ∨
          (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ≠ 0) → θ j = n j := by
  rw [coe_vadd_mk, mk_eq_mk_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  -- `n • x = θ • x` exactly when `θ - n` fixes `x`.
  rw [show θ +ᵥ x = n +ᵥ ((θ - n) +ᵥ x) by rw [vadd_vadd, add_sub_cancel], vadd_left_cancel_iff,
    eq_comm, ← Subtype.coe_inj, coe_vadd_delzantLevel, torusRotation_apply_eq_self_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-! ### The reduced moment map -/

section ReducedMomentMap

variable [FiniteDimensional ℝ V]
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
include hβ

omit [FiniteDimensional ℝ V] in
/-- When the real normals span {lean}`V`, a covector is determined by its values on the normals. -/
private theorem eq_of_forall_apply_eq {y y' : StrongDual ℝ V}
    (h : ∀ j, y (i (u j)) = y' (i (u j))) : y = y' := by
  ext v
  obtain ⟨t, rfl⟩ := hβ v
  simp [Fintype.linearCombination_apply, h]

/-- The moment map $`\mu_{\Delta} : M_{\Delta} \to V^*` of the residual torus. When the real normals
$`i(u_j)` span {lean}`V`, the class of $`z \in Z` is sent to the unique $`y \in V^*` with
$`\tfrac{1}{2} |z_j|^2 + c_j = \langle y, u_j \rangle` for every $`j`
({forward}`TauCeti.Toric.DelzantQuotient.reducedMomentMap_mk_eq_iff`), that is with
$`\mu(z) = \beta_{\mathbb{R}}^* y`
({forward}`TauCeti.Toric.DelzantQuotient.delzantMomentMap_eq_comp_reducedMomentMap`). -/
def reducedMomentMap : DelzantQuotient i u c → StrongDual ℝ V :=
  Quotient.lift (fun x : delzantLevel i u c ↦ (mem_delzantLevel_iff.1 x.property).choose) fun x y h
      ↦ by
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.1 h
    refine eq_of_forall_apply_eq hβ fun j ↦ ?_
    rw [← (mem_delzantLevel_iff.1 (n +ᵥ y).property).choose_spec j,
      ← (mem_delzantLevel_iff.1 y.property).choose_spec j, AddSubgroup.vadd_def,
          coe_vadd_delzantLevel,
      torusRotation_apply_normSq]

/-- *The defining property of the reduced moment map*:
$`\langle \mu_{\Delta}[z], u_j \rangle = \tfrac{1}{2} |z_j|^2 + c_j`. -/
@[simp]
theorem reducedMomentMap_mk_apply (x : delzantLevel i u c) (j : ι) :
    reducedMomentMap hβ (mk x) (i (u j)) =
      ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + c j :=
  ((mem_delzantLevel_iff.1 x.property).choose_spec j).symm

/-- The reduced moment map at the class of $`z` is the unique $`y \in V^*` with
$`\tfrac{1}{2} |z_j|^2 + c_j = \langle y, u_j \rangle` for every $`j`. -/
theorem reducedMomentMap_mk_eq_iff {x : delzantLevel i u c} {y : StrongDual ℝ V} :
    reducedMomentMap hβ (mk x) = y ↔
      ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + c j = y (i (u j)) := by
  refine ⟨fun h j ↦ by rw [← h, reducedMomentMap_mk_apply], fun h ↦ ?_⟩
  exact eq_of_forall_apply_eq hβ fun j ↦ by rw [reducedMomentMap_mk_apply, h]

/-- *The reduced moment map is the moment map of the residual torus*: the moment map of the torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` at $`z \in Z` is the pullback
$`\mu(z) = \beta_{\mathbb{R}}^* \mu_{\Delta}[z]` along the map
$`\beta_{\mathbb{R}} : \mathbb{R}^{\iota} \to V`, $`t \mapsto \Sigma_j t_j i(u_j)`, of Lie algebras
of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota} \to V / 2\pi i(N)`. -/
theorem delzantMomentMap_eq_comp_reducedMomentMap (x : delzantLevel i u c) :
    delzantMomentMap c x = (reducedMomentMap hβ (mk x)).comp
      (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun j ↦ i (u j))) := by
  ext t
  simp [Fintype.linearCombination_apply, reducedMomentMap_mk_apply]

/-- The reduced moment map takes values in the polytope $`\Delta`. -/
theorem reducedMomentMap_mem_facetPolyhedron (q : DelzantQuotient i u c) :
    reducedMomentMap hβ q ∈ facetPolyhedron i u c := by
  induction q using DelzantQuotient.inductionOn with
  | h x => exact mem_facetPolyhedron_of_forall_eq c fun j ↦ (reducedMomentMap_mk_apply hβ x j).symm

/-- *The image of the reduced moment map is the polytope $`\Delta`.* -/
theorem range_reducedMomentMap :
    range (reducedMomentMap hβ (c := c)) = facetPolyhedron i u c := by
  refine (range_subset_iff.2 (reducedMomentMap_mem_facetPolyhedron hβ)).antisymm fun y hy ↦ ?_
  rw [← setOf_exists_mem_delzantLevel] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨mk ⟨x, hx⟩, (reducedMomentMap_mk_eq_iff hβ).2 hxy⟩

/-- The reduced moment map is invariant under the residual torus. -/
@[simp]
theorem reducedMomentMap_vadd (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
    (q : DelzantQuotient i u c) : reducedMomentMap hβ (θ +ᵥ q) = reducedMomentMap hβ q := by
  induction θ using QuotientAddGroup.induction_on with | H θ =>
  induction q using DelzantQuotient.inductionOn with | h x =>
  rw [coe_vadd_mk, reducedMomentMap_mk_eq_iff]
  intro j
  rw [coe_vadd_delzantLevel, torusRotation_apply_normSq, reducedMomentMap_mk_apply]

/-- The reduced moment map is invariant under the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`,
which acts through the residual torus. -/
@[simp]
theorem reducedMomentMap_vadd' (θ : ι → AddCircle (2 * π)) (q : DelzantQuotient i u c) :
    reducedMomentMap hβ (θ +ᵥ q) = reducedMomentMap hβ q := by
  rw [← coe_vadd, reducedMomentMap_vadd]

/-- The reduced moment map is continuous. -/
theorem continuous_reducedMomentMap :
    Continuous (reducedMomentMap hβ (i := i) (u := u) (c := c)) := by
  refine isOpenQuotientMap_mk.continuous_comp_iff.1 (continuous_clm_apply.2 fun v ↦ ?_)
  -- On `v = β_ℝ t`, the reduced moment map evaluates to the component `⟨μ, t⟩`.
  obtain ⟨t, rfl⟩ := hβ v
  refine ((ContinuousLinearMap.apply ℝ ℝ t).continuous.comp
    ((continuous_delzantMomentMap c).comp continuous_subtypeVal)).congr fun x ↦ by
      simp [delzantMomentMap_eq_comp_reducedMomentMap hβ x]

/-- *The fibres of the reduced moment map are the orbits of the residual torus.* -/
theorem reducedMomentMap_eq_reducedMomentMap_iff {q q' : DelzantQuotient i u c} :
    reducedMomentMap hβ q = reducedMomentMap hβ q' ↔
      ∃ θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker, θ +ᵥ q' = q := by
  refine ⟨fun h ↦ ?_, fun ⟨θ, hθ⟩ ↦ by rw [← hθ, reducedMomentMap_vadd]⟩
  induction q using DelzantQuotient.inductionOn with | h x =>
  induction q' using DelzantQuotient.inductionOn with | h x' =>
  -- The two points have the same moduli `|z_j|`, so a rotation carries one to the other.
  obtain ⟨t, ht⟩ := (exists_weightRotation_apply_eq_iff (x' : EuclideanSpace ℝ ι × _) x).2
    fun j ↦ by
      have h' := congrArg (fun y : StrongDual ℝ V ↦ y (i (u j))) h
      simp only [reducedMomentMap_mk_apply] at h'
      linarith
  refine ⟨((fun j ↦ ((-t j : ℝ) : AddCircle (2 * π)) : ι → AddCircle (2 * π)) :
    (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker), ?_⟩
  rw [coe_vadd_mk]
  congr 1
  ext1
  rw [coe_vadd_delzantLevel, torusRotation_coe]
  simpa [Pi.neg_def] using ht

/-- *The orbit space of a Delzant quotient is its polytope.* When the real normals span {lean}`V`
and the polytope $`\Delta` is bounded, as for a Delzant polytope, the reduced moment map induces a
homeomorphism from the orbit space of the residual torus action on $`M_{\Delta}` onto $`\Delta`. -/
def orbitRelQuotientHomeomorph (hb : Bornology.IsBounded (facetPolyhedron i u c)) :
    AddAction.orbitRel.Quotient ((ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
      (DelzantQuotient i u c) ≃ₜ facetPolyhedron i u c :=
  haveI := compactSpace_delzantQuotient hb
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift
      (fun q ↦ ⟨reducedMomentMap hβ q, reducedMomentMap_mem_facetPolyhedron hβ q⟩)
      fun q q' h ↦ by
        obtain ⟨θ, rfl⟩ := AddAction.orbitRel_apply.1 h
        exact Subtype.ext (reducedMomentMap_vadd hβ θ q'))
    ⟨fun a b h ↦ by
      induction a using Quotient.inductionOn with | h q =>
      induction b using Quotient.inductionOn with | h q' =>
      obtain ⟨θ, hθ⟩ := (reducedMomentMap_eq_reducedMomentMap_iff hβ).1 (congrArg Subtype.val h)
      exact Quotient.sound ⟨θ, hθ⟩,
    fun ⟨y, hy⟩ ↦ by
      rw [← range_reducedMomentMap hβ] at hy
      obtain ⟨q, rfl⟩ := hy
      exact ⟨Quotient.mk _ q, rfl⟩⟩)
    (continuous_quot_lift _ ((continuous_reducedMomentMap hβ).subtype_mk _))

/-- The homeomorphism {name}`orbitRelQuotientHomeomorph` sends the orbit of {lean}`q` to
$`\mu_{\Delta}(q)`. -/
@[simp]
theorem coe_orbitRelQuotientHomeomorph_mk (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (q : DelzantQuotient i u c) :
    (orbitRelQuotientHomeomorph hβ hb (Quotient.mk _ q) : StrongDual ℝ V) =
      reducedMomentMap hβ q :=
  (rfl)

/-- *Stabilizers over the faces of $`\Delta`.* The class of
$`\theta \in (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` in the residual torus fixes a point {lean}`q` of
the Delzant quotient exactly when {lean}`θ` agrees with an element of the kernel torus on every
facet that is not active at $`\mu_{\Delta}(q)`. So the stabilizer of a point over a face of
$`\Delta` is the image of the coordinate subtorus of the facets containing that face.
-/
theorem coe_vadd_eq_self_iff {θ : ι → AddCircle (2 * π)} {q : DelzantQuotient i u c} :
    (θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker) +ᵥ q = q ↔
      ∃ n ∈ (facetTorusHom i u (2 * π)).ker,
        ∀ j ∉ activeSet (facetPairing i u) c (reducedMomentMap hβ q), θ j = n j := by
  induction q using DelzantQuotient.inductionOn with | h x =>
  rw [coe_vadd_mk_eq_mk_iff,
    activeSet_eq_of_forall_eq fun j ↦ (reducedMomentMap_mk_apply hβ x j).symm]
  simp only [mem_ofPred_eq, not_and_or]

/-- *The residual torus acts freely over the interior of $`\Delta`.* At a point {lean}`q` whose
moment value lies on no facet, only the identity of the residual torus fixes {lean}`q`. -/
theorem vadd_eq_self_iff_of_activeSet_eq_empty {q : DelzantQuotient i u c}
    (hq : activeSet (facetPairing i u) c (reducedMomentMap hβ q) = ∅)
    {θ : (ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker} : θ +ᵥ q = q ↔ θ = 0 := by
  induction θ using QuotientAddGroup.induction_on with | H θ =>
  rw [coe_vadd_eq_self_iff hβ, hq, QuotientAddGroup.eq_zero_iff]
  refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun h ↦ ⟨θ, h, fun _ _ ↦ rfl⟩⟩
  rwa [funext fun j ↦ h j (notMem_empty j)]

end ReducedMomentMap

end DelzantQuotient

/-- *The residual torus acts effectively.* For a Delzant polytope, an element of
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota} / N_{\Delta}` that fixes every point of the Delzant quotient
is trivial; indeed it already acts freely over the interior of $`\Delta`. Equivalently, an element
of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts trivially on $`M_{\Delta}` exactly when it lies in
the kernel torus $`N_{\Delta}`. -/
theorem IsDelzant.faithfulVAdd_delzantQuotient [FiniteDimensional ℝ V] (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) :
    FaithfulVAdd ((ι → AddCircle (2 * π)) ⧸ (facetTorusHom i u (2 * π)).ker)
      (DelzantQuotient i u c) := by
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  -- A point of `M_Δ` over an interior point of `Δ`.
  obtain ⟨y, hy, hy₀⟩ := hΔ.exists_activeSet_eq_empty hi.injective
  rw [← DelzantQuotient.range_reducedMomentMap hβ] at hy
  obtain ⟨q, rfl⟩ := hy
  refine ⟨fun {θ θ'} h ↦ sub_eq_zero.1 ?_⟩
  rw [← DelzantQuotient.vadd_eq_self_iff_of_activeSet_eq_empty hβ hy₀, sub_eq_neg_add, ← vadd_vadd,
    h q, neg_vadd_vadd]

end TauCeti.Toric
