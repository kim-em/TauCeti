/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Topology.Covering.Quotient
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The balanced product of a quotient covering map with a discrete set

Let a group $`G` act on a space $`E` so that $`q : E \to X` presents $`X` as the quotient $`E / G`
in the strong sense of Mathlib's {name}`IsQuotientCoveringMap`: the fibres of $`q` are the orbits,
and every point of $`E` has a neighbourhood whose $`G`-translates are pairwise disjoint. For a
discrete $`G`-set $`A`, the _balanced product_ $`\operatorname{BalancedProduct}(G, E, A)` is the
quotient of $`E \times A` by the diagonal action of $`G`. Since $`q` is invariant along the first
factor it descends to

{forward}`TauCeti.BalancedProduct.proj` $`A : \operatorname{BalancedProduct}(G, E, A) \to X`,

and the theorem of this file is that this projection is a covering map, with fibre $`A`.

Neither space is assumed connected, and no local connectedness of $`X` is needed. Over the base set
$`q '' U` cut out by a set $`U` whose $`G`-translates are pairwise disjoint, the sheets of the
projection are the images of {forward_lean}`U ×ˢ {a}`, one for each $`a : A`, and each defining
property of a sheet comes straight from the disjointness of those translates: two points of $`U`
with the same class differ by a group element carrying $`U` into itself, hence by the identity.

The intended reading is the cover of $`X` attached to a set acted on by the deck group of a
regular cover. For $`E` the universal cover of $`X` and $`G` its fundamental group, this is the
covering space attached to an arbitrary $`\pi_1(X, x_0)`-set; no transitivity, and hence no
connectedness of the resulting cover, is assumed. The transitive case $`A = G / H`, where the
balanced product is $`E / H`, is {name}`IsQuotientCoveringMap.isCoveringMap_of_comp`, proved
there for an abstract presentation of $`E / H` rather than for a fixed model.

## Main declarations

* {forward}`TauCeti.BalancedProduct`: the quotient of $`E \times A` by the diagonal action of $`G`.
* {forward}`TauCeti.BalancedProduct.equivSelf` and
  {forward (full := TauCeti.BalancedProduct.homeomorphSelf)}`homeomorphSelf`: the regular label
  action recovers $`E`, sending $`[\![ e, g ]\!]` to $`g^{-1} \cdot e`.
* The centre of $`G` acts on $`E \times_G A` through the labels
  ({forward}`TauCeti.BalancedProduct.center_smul_mk`). Along a path of labels whose steps are
  carried to central translates by $`l`, the classes of the endpoints differ by a power of $`l`
  ({forward}`TauCeti.BalancedProduct.mk_inv_prod_ofFn_smul`).
* {forward}`TauCeti.BalancedProduct.projContinuousMap`: the projection
  $`[\![ e, a ]\!] \mapsto q(e)` as a continuous map.
* {forward}`TauCeti.BalancedProduct.orbitProj`: the projection $`[\![ e, a ]\!] \mapsto [\![ a ]\!]`
  onto the orbit space of $`A`.
* {forward}`TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint`: an action with locally
  pairwise disjoint translates presents its orbit space as a quotient covering map.
* {forward}`TauCeti.BalancedProduct.isQuotientCoveringMap_mk`: the class map
  $`E \times A \to E \times_G A` is one such.
* {forward}`TauCeti.BalancedProduct.isCoveringMap_proj`: *the balanced product of a quotient
  covering map with a discrete set is a covering map.*
* {forward}`TauCeti.BalancedProduct.fiberEquiv`: its fibre over $`q(e)` is $`A`, through
  $`a \mapsto [\![ (e, a) ]\!]`. This last bijection is purely algebraic: it uses no topology, only
  that the action on $`E` is free and that the fibres of $`q` are its orbits.

## References

The {name}`IsQuotientCoveringMap` interface used here — the predicate itself, its
{name (full := IsQuotientCoveringMap.disjoint)}`disjoint` and
{name (full := IsQuotientCoveringMap.apply_eq_iff_mem_orbit)}`apply_eq_iff_mem_orbit` fields,
{name}`IsQuotientCoveringMap.isOpenQuotientMap`, and {name}`IsOpen.trivializationDiscrete` — is
Junyan Xu's, in {module}`Mathlib.Topology.Covering.Quotient` and
{module}`Mathlib.Topology.Covering.Basic`. The sheet bookkeeping follows the subgroup case in
{module}`TauCeti.Topology.Covering.Quotient`.
-/

public section

namespace TauCeti

open Pointwise Topology

section OrbitQuotient

variable {E : Type*} [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E]

/-- *An action whose translates are locally pairwise disjoint presents its orbit space as a quotient
covering map.* This is the free, not necessarily properly discontinuous, form of Mathlib's
{name}`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`: no local compactness or
separation of {lean}`E` is assumed. -/
theorem isQuotientCoveringMap_quotientMk_of_smul_disjoint [ContinuousConstSMul G E]
    (hdisj : ∀ e : E, ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G where
  __ := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint := hdisj

end OrbitQuotient

variable {E X A : Type*} {G : Type*} [Group G] [MulAction G E] [MulAction G A] {q : E → X}

/-- The *balanced product* $`E \times_G A` of a {lean}`G`-space {lean}`E` and a {lean}`G`-set
{lean}`A`: the quotient of $`E \times A` by the diagonal action of {lean}`G`. -/
abbrev BalancedProduct (G E A : Type*) [Group G] [MulAction G E] [MulAction G A] : Type _ :=
  Quotient (MulAction.orbitRel G (E × A))

namespace BalancedProduct

/-- The class of a pair in the balanced product. -/
abbrev mk (G : Type*) [Group G] [MulAction G E] [MulAction G A] (e : E) (a : A) :
    BalancedProduct G E A :=
  Quotient.mk (MulAction.orbitRel G (E × A)) (e, a)

/-- Moving a point of $`E \times A` by {lean}`g` in the first coordinate is the same as moving it by
$`g^{-1}` in the second. -/
@[simp]
theorem mk_smul_left (g : G) (e : E) (a : A) : mk G (g • e) a = mk G e (g⁻¹ • a) :=
  Quotient.sound ⟨g, by simp⟩

/-- Moving a point of $`E \times A` by {lean}`g` in the second coordinate is the same as moving it
by $`g^{-1}` in the first. Not {attr}`@[simp]`: together with {name}`mk_smul_left` it would loop. -/
theorem mk_smul_right (g : G) (e : E) (a : A) : mk G e (g • a) = mk G (g⁻¹ • e) a := by
  rw [mk_smul_left, inv_inv]

/-- An element fixing {lean}`e` can be dropped from the second coordinate of the class of $`(e, a)`.
-/
theorem mk_smul_right_of_smul_eq {g : G} {e : E} (h : g • e = e) (a : A) :
    mk G e (g • a) = mk G e a := by
  rw [mk_smul_right, inv_smul_eq_iff.2 h.symm]

/-- Every integer power of an element fixing {lean}`e` can be dropped from the second coordinate of
the class of $`(e, a)`. -/
theorem mk_zpow_smul_right_of_smul_eq {g : G} {e : E} (h : g • e = e) (j : ℤ) (a : A) :
    mk G e (g ^ j • a) = mk G e a :=
  mk_smul_right_of_smul_eq (smul_eq_self_of_mem_zpowers (Subgroup.zpow_mem_zpowers g j) h) a

/-- A property of the balanced product holds everywhere once it holds for the class of every
pair. -/
@[elab_as_elim]
theorem ind {motive : BalancedProduct G E A → Prop} (h : ∀ e a, motive (mk G e a))
    (x : BalancedProduct G E A) : motive x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

/-- Two pairs have the same class in the balanced product exactly when one is a translate of the
other under the diagonal action. -/
theorem mk_eq_mk_iff {e e' : E} {a a' : A} :
    mk G e a = mk G e' a' ↔ ∃ g : G, g • e' = e ∧ g • a' = a := by
  simp [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Prod.ext_iff]

/-- Two points of a set {lean}`U` whose {lean}`G`-translates are pairwise disjoint have the same
class in the balanced product only when they, and their labels, agree. -/
private theorem eq_and_eq_of_mk_eq {U : Set E}
    (hdisj : ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) {u u' : E} {a a' : A} (hu : u ∈ U)
    (hu' : u' ∈ U) (hEq : mk G u a = mk G u' a') : u = u' ∧ a = a' := by
  obtain ⟨g, hgu, hga⟩ := mk_eq_mk_iff.mp hEq
  rw [hdisj g ⟨u, ⟨u', hu', hgu⟩, hu⟩, one_smul] at hga hgu
  exact ⟨hgu.symm, hga.symm⟩

/-! ### The regular label action -/

/-- The balanced product with the left regular action of {lean}`G` recovers {lean}`E`.
The class of $`(e, g)` is sent to $`g^{-1} \cdot e`. -/
def equivSelf : BalancedProduct G E G ≃ E where
  toFun := Quotient.lift (fun p : E × G => p.2⁻¹ • p.1) fun _ _ ⟨g, hg⟩ => by
    simp [← hg, mul_smul]
  invFun e := mk G e 1
  left_inv z := Quotient.inductionOn z fun _ => by simp
  right_inv e := by simp

/-- On representatives, the regular-action comparison applies the inverse label to the
first coordinate. -/
@[simp]
theorem equivSelf_mk (e : E) (g : G) :
    equivSelf (mk G e g) = g⁻¹ • e :=
  (rfl)

/-- The inverse regular-action comparison attaches the identity label. -/
@[simp]
theorem equivSelf_symm_apply (e : E) :
    (equivSelf (G := G) (E := E)).symm e = mk G e 1 :=
  (rfl)

/-- The regular-action comparison is a homeomorphism when inversion and the action are
continuous. No freeness or covering hypothesis is needed. -/
def homeomorphSelf [TopologicalSpace E] [TopologicalSpace G] [ContinuousInv G]
    [ContinuousSMul G E] : BalancedProduct G E G ≃ₜ E where
  toEquiv := equivSelf
  continuous_toFun := (continuous_snd.inv.smul continuous_fst).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)

/-- The topological regular-action comparison has underlying equivalence {name}`equivSelf`. -/
@[simp]
theorem homeomorphSelf_toEquiv [TopologicalSpace E] [TopologicalSpace G] [ContinuousInv G]
    [ContinuousSMul G E] :
    (homeomorphSelf (G := G) (E := E)).toEquiv = equivSelf :=
  (rfl)

/-- On representatives, the topological comparison applies the inverse label. -/
@[simp]
theorem homeomorphSelf_mk [TopologicalSpace E] [TopologicalSpace G] [ContinuousInv G]
    [ContinuousSMul G E] (e : E) (g : G) :
    homeomorphSelf (mk G e g) = g⁻¹ • e :=
  (rfl)

/-- The inverse topological comparison attaches the identity label. -/
@[simp]
theorem homeomorphSelf_symm_apply [TopologicalSpace E] [TopologicalSpace G] [ContinuousInv G]
    [ContinuousSMul G E] (e : E) :
    (homeomorphSelf (G := G) (E := E)).symm e = mk G e 1 :=
  (rfl)

section Map

variable {B C : Type*} [MulAction G B] [MulAction G C]

/-- An equivariant map of labels induces a map of balanced products, keeping the first
coordinate fixed. -/
def mapRight (f : A → B) (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    BalancedProduct G E A → BalancedProduct G E B :=
  Quotient.map' (Prod.map id f) fun _ _ ⟨g, hg⟩ =>
    ⟨g, by rw [← hg]; exact Prod.ext rfl (hf g _).symm⟩

@[simp]
theorem mapRight_mk (f : A → B) (hf : ∀ (g : G) a, f (g • a) = g • f a) (e : E) (a : A) :
    mapRight f hf (mk G e a) = mk G e (f a) :=
  (rfl)

@[simp]
theorem mapRight_id : mapRight (G := G) (E := E) (id : A → A) (fun _ _ => rfl) = id :=
  funext fun z => Quotient.inductionOn z fun _ => rfl

@[simp]
theorem mapRight_comp (f : A → B) (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (k : B → C) (hk : ∀ (g : G) b, k (g • b) = g • k b) :
    mapRight (G := G) (E := E) (k ∘ f) (fun g a => by simp only [Function.comp_apply, hf, hk]) =
      mapRight k hk ∘ mapRight f hf :=
  funext fun z => Quotient.inductionOn z fun _ => rfl

/-- The centre of {lean}`G` acts on the balanced product through the labels: multiplication by a
central element is an equivariant map of labels. -/
instance : MulAction (Subgroup.center G) (BalancedProduct G E A) where
  smul c := mapRight ((c : G) • ·) fun g a => by
    rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp c.property g]
  one_smul z := Quotient.inductionOn z fun ⟨e, a⟩ =>
    (mapRight_mk _ _ e a).trans (congrArg (mk G e) (one_smul G a))
  mul_smul c c' z := Quotient.inductionOn z fun ⟨e, a⟩ =>
    ((mapRight_mk _ _ e a).trans (congrArg (mk G e) (mul_smul (c : G) c' a))).trans
      ((mapRight_mk _ _ e _).symm.trans (congrArg (mapRight _ _) (mapRight_mk _ _ e a).symm))

/-- A central element acts on a class through its label. -/
@[simp]
theorem center_smul_mk (c : Subgroup.center G) (e : E) (a : A) :
    c • mk G e a = mk G e ((c : G) • a) :=
  (rfl)

/-- Translating the point by a central element {lean}`c` translates the class by $`c^{-1}`. -/
theorem mk_center_smul_left (c : Subgroup.center G) (e : E) (a : A) :
    mk G ((c : G) • e) a = c⁻¹ • mk G e a := by
  rw [mk_smul_left, center_smul_mk, Subgroup.coe_inv]

/-- Let the stabilizers of {lean}`e` and of {lean}`a` lie in the cyclic subgroups generated by
{lean}`c` and by {lean}`d`. If a central element {lean}`z` carries the class of $`(e, g \cdot a)` to
that of $`(e, g' \cdot a)`, then $`g^{-1} z^{-1} c^m g'` is a power of {lean}`d` for some $`m`. -/
theorem exists_zpow_eq_of_center_smul_mk_eq {e : E} {a : A} {c d : G}
    (he : MulAction.stabilizer G e ≤ Subgroup.zpowers c)
    (ha : MulAction.stabilizer G a ≤ Subgroup.zpowers d) {z : Subgroup.center G} {g g' : G}
    (h : z • mk G e (g • a) = mk G e (g' • a)) :
    ∃ m j : ℤ, d ^ j = g⁻¹ * ((z : G)⁻¹ * (c ^ m * g')) := by
  rw [center_smul_mk, mk_eq_mk_iff] at h
  obtain ⟨x, hx, hxa⟩ := h
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (he hx)
  refine ⟨m, Subgroup.mem_zpowers_iff.1 (ha ?_)⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, hxa, inv_smul_smul,
    inv_smul_smul]

/-- Along a path of labels $`a 0, \ldots, a n` in which the step $`i` is carried by $`g(i)` to a
central translate, $`g i \cdot a (i + 1) = l \cdot a i`, the class of the endpoint, paired with
{lean}`e` translated by the inverse of the product of the $`g(i)`, is $`l^n` times the class of the
starting point. -/
theorem mk_inv_prod_ofFn_smul {n : ℕ} (l : Subgroup.center G) (g : Fin n → G)
    (a : Fin (n + 1) → A) (h : ∀ i, g i • a i.succ = (l : G) • a i.castSucc) (e : E) :
    mk G ((List.ofFn g).prod⁻¹ • e) (a (Fin.last n)) = l ^ n • mk G e (a 0) := by
  rw [mk_smul_left, inv_inv,
    prod_ofFn_smul_eq_pow_smul (fun i ↦ Subgroup.mem_center_iff.mp l.property (g i)) h,
    ← Subgroup.coe_pow, ← center_smul_mk]

/-- The form of {name}`TauCeti.BalancedProduct.mk_inv_prod_ofFn_smul` in which {lean}`e` is first
translated by $`l^n k^{-1}` for a central {lean}`k`: along a path of {lean}`n` steps, the class of
the endpoint is then {lean}`k` times the class of the starting point. -/
theorem mk_inv_prod_ofFn_pow_mul_inv_smul {n : ℕ} (l k : Subgroup.center G) (g : Fin n → G)
    (a : Fin (n + 1) → A) (h : ∀ i, g i • a i.succ = (l : G) • a i.castSucc) (e : E) :
    mk G ((List.ofFn g).prod⁻¹ • (l : G) ^ n • (k : G)⁻¹ • e) (a (Fin.last n)) =
      k • mk G e (a 0) := by
  rw [mk_inv_prod_ofFn_smul l g a h, ← Subgroup.coe_pow, ← Subgroup.coe_inv, mk_center_smul_left,
    mk_center_smul_left, smul_inv_smul, inv_inv]

/-- The map induced by a continuous equivariant label map is continuous. -/
theorem continuous_mapRight [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : ∀ (g : G) a, f (g • a) = g • f a) (hfc : Continuous f) :
    Continuous (mapRight (G := G) (E := E) f hf) :=
  (continuous_id.prodMap hfc).quotient_map' _

/-- An open equivariant label map induces an open map of balanced products. -/
theorem isOpenMap_mapRight [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
    [ContinuousConstSMul G E] [ContinuousConstSMul G B]
    (f : A → B) (hf : ∀ (g : G) a, f (g • a) = g • f a) (hfo : IsOpenMap f) :
    IsOpenMap (mapRight (G := G) (E := E) f hf) := by
  apply IsOpenMap.of_comp continuous_quotient_mk'
    (@Quotient.mk'_surjective _ (MulAction.orbitRel G (E × A)))
  exact isOpenMap_quotient_mk'_mul.comp (IsOpenMap.id.prodMap hfo)

end Map

variable (hq : ∀ (g : G) (e : E), q (g • e) = q e)

variable (A) in
/-- A {lean}`G`-invariant map $`q : E \to X` descends to the balanced product. -/
def proj : BalancedProduct G E A → X :=
  Quotient.lift (fun p => q p.1) fun _ _ ⟨g, hg⟩ => hg ▸ hq g _

variable (A) in
@[simp]
theorem proj_mk (e : E) (a : A) : proj A hq (mk G e a) = q e :=
  (rfl)

/-- A map of labels commutes with the balanced-product projections. -/
@[simp]
theorem proj_mapRight {B : Type*} [MulAction G B] (f : A → B)
    (hf : ∀ (g : G) a, f (g • a) = g • f a) (z : BalancedProduct G E A) :
    proj B hq (mapRight f hf z) = proj A hq z :=
  Quotient.inductionOn z fun _ => rfl

/-! ### The projection onto the orbit space of the labels -/

/-- The projection $`[\![ e, a ]\!] \mapsto [\![ a ]\!]` of the balanced product onto the orbit
space of {lean}`A`. -/
def orbitProj : BalancedProduct G E A → MulAction.orbitRel.Quotient G A :=
  Quotient.map Prod.snd fun _ _ ⟨g, hg⟩ => ⟨g, congrArg Prod.snd hg⟩

@[simp]
theorem orbitProj_mk (e : E) (a : A) :
    orbitProj (mk G e a) = Quotient.mk (MulAction.orbitRel G A) a :=
  (rfl)

theorem orbitProj_surjective [Nonempty E] :
    Function.Surjective (orbitProj : BalancedProduct G E A → _) := by
  intro x
  induction x using Quotient.inductionOn with
  | h a => exact ⟨mk G (Classical.arbitrary E) a, rfl⟩

/-- The class map $`(e, a) \mapsto [\![ e, a ]\!]` onto the balanced product is continuous. -/
theorem continuous_mk [TopologicalSpace E] [TopologicalSpace A] :
    Continuous fun p : E × A ↦ mk G p.1 p.2 :=
  continuous_quotient_mk'

/-- The projection $`[\![ e, a ]\!] \mapsto [\![ a ]\!]` onto the orbit space of the labels is
continuous. -/
theorem continuous_orbitProj [TopologicalSpace E] [TopologicalSpace A] :
    Continuous (orbitProj : BalancedProduct G E A → MulAction.orbitRel.Quotient G A) :=
  continuous_snd.quotient_map' _

section Covering

variable [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]

variable (A) in
/-- The descended projection is continuous when {lean}`q` is. -/
theorem continuous_proj (hqc : Continuous q) : Continuous (proj A hq) :=
  (hqc.comp continuous_fst).quotient_lift _

variable (A) in
/-- The descended projection $`E \times_G A \to X` as a continuous map, when {lean}`q` is
continuous. It is the base map along which bundles over {lean}`X` pull back to the balanced product.
-/
def projContinuousMap (hqc : Continuous q) : C(BalancedProduct G E A, X) :=
  ⟨proj A hq, continuous_proj A hq hqc⟩

variable (A) in
/-- As a function, the continuous projection $`E \times_G A \to X` is
{name}`TauCeti.BalancedProduct.proj`.
-/
theorem coe_projContinuousMap (hqc : Continuous q) : ⇑(projContinuousMap A hq hqc) = proj A hq :=
  (rfl)

/-- The continuous projection $`E \times_G A \to X` sends the class of $`(e, a)` to {lean}`q e`. -/
@[simp]
theorem projContinuousMap_mk (hqc : Continuous q) (e : E) (a : A) :
    projContinuousMap A hq hqc (mk G e a) = q e :=
  (rfl)

variable (A) in
/-- The class map onto the balanced product is a quotient covering map for the diagonal action, as
soon as the action on {lean}`E` is one and the action on {lean}`A` is continuous: a neighbourhood
$`U` of $`e` with pairwise disjoint translates gives the neighbourhood
$`U \times \operatorname{univ}` of $`(e, a)`, whose translates are again pairwise disjoint. -/
theorem isQuotientCoveringMap_mk [ContinuousConstSMul G A]
    (hqc : IsQuotientCoveringMap q G) :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel G (E × A)) : E × A → BalancedProduct G E A) G := by
  have : ContinuousConstSMul G E := hqc.toContinuousConstSMul
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun p => ?_
  obtain ⟨U, hU, hdisj⟩ := hqc.disjoint p.1
  refine ⟨U ×ˢ Set.univ, prod_mem_nhds hU Filter.univ_mem, fun g hg => hdisj g ?_⟩
  obtain ⟨z, ⟨w, hw, hwz⟩, hz⟩ := hg
  exact ⟨z.1, ⟨w.1, hw.1, congrArg Prod.fst hwz⟩, hz.1⟩

variable [DiscreteTopology A]

omit [DiscreteTopology A] in
/-- Openness inside the base set $`q '' U` is detected on any single sheet {lean}`U ×ˢ {a}`. -/
private theorem isOpen_of_isOpen_preimage_inter_sheet (hqc : IsQuotientCoveringMap q G)
    {U : Set E} (hUo : IsOpen U) (a : A) {W : Set X} (hWV : W ⊆ q '' U)
    (hW : IsOpen (proj A hq ⁻¹' W ∩ Quotient.mk (MulAction.orbitRel G (E × A)) '' (U ×ˢ {a}))) :
    IsOpen W := by
  -- The slice at `a` of the preimage of that open set, cut down to `U`, is `q ⁻¹' W ∩ U`.
  have hslice : IsOpen (q ⁻¹' W ∩ U) := by
    have hopen : IsOpen (Quotient.mk (MulAction.orbitRel G (E × A)) ⁻¹'
        (proj A hq ⁻¹' W ∩ Quotient.mk (MulAction.orbitRel G (E × A)) '' (U ×ˢ {a}))) :=
      hW.preimage continuous_quotient_mk'
    have hcont : Continuous fun u : E => (u, a) := continuous_id.prodMk continuous_const
    have heq : q ⁻¹' W ∩ U = ((fun u : E => (u, a)) ⁻¹'
        (Quotient.mk (MulAction.orbitRel G (E × A)) ⁻¹'
          (proj A hq ⁻¹' W ∩ Quotient.mk (MulAction.orbitRel G (E × A)) '' (U ×ˢ {a})))) ∩ U := by
      ext u
      constructor
      · rintro ⟨hqu, hu⟩
        exact ⟨⟨hqu, (u, a), ⟨hu, rfl⟩, rfl⟩, hu⟩
      · rintro ⟨⟨hw, -⟩, hu⟩
        exact ⟨hw, hu⟩
    rw [heq]
    exact (hopen.preimage hcont).inter hUo
  exact hqc.isOpen_of_isOpen_preimage_inter hWV hslice

variable (A) in
/-- The evenly covered neighbourhood of {lean}`q e` cut out by a set {lean}`U` around {lean}`e`
whose {lean}`G`-translates are pairwise disjoint. Its sheets are the classes of
{forward_lean}`U ×ˢ {a}`, indexed by $`a : A`. -/
private theorem isEvenlyCovered_of_smul_disjoint [Nonempty A] (hqc : IsQuotientCoveringMap q G)
    {U : Set E} (hUo : IsOpen U) (hdisj : ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) {e : E}
    (heU : e ∈ U) :
    IsEvenlyCovered (proj A hq) (q e) (proj A hq ⁻¹' {q e}) := by
  let _ : ContinuousConstSMul G A := ⟨fun _ => continuous_of_discreteTopology⟩
  have ht := isQuotientCoveringMap_mk A hqc
  have hrc : Continuous (proj A hq) := continuous_proj A hq hqc.continuous
  have hVo : IsOpen (q '' U) := hqc.isOpenQuotientMap.isOpenMap _ hUo
  set S : A → Set (BalancedProduct G E A) :=
    fun a => Quotient.mk (MulAction.orbitRel G (E × A)) '' (U ×ˢ {a})
  have hSo : ∀ a, IsOpen (S a) := fun a =>
    ht.isOpenQuotientMap.isOpenMap _ (hUo.prod (isOpen_discrete _))
  have hmemS : ∀ (a : A) (z : BalancedProduct G E A), z ∈ S a ↔ ∃ u ∈ U, mk G u a = z :=
    fun a z => by simp only [S, Set.prod_singleton, Set.image_image, Set.mem_image, mk]
  have : Nonempty (X → BalancedProduct G E A) := ⟨fun _ => mk G e (Classical.arbitrary A)⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    (IsEvenlyCovered.of_trivialization (f := proj A hq)
      (t := hVo.trivializationDiscrete S (q '' U) ?_ ?_ ?_ ?_ ?_) ⟨e, heU, rfl⟩)
  · -- Openness inside the base set is detected on any single sheet.
    intro a W hWV
    exact ⟨fun hW => (hW.preimage hrc).inter (hSo a),
      isOpen_of_isOpen_preimage_inter_sheet hq hqc hUo a hWV⟩
  · -- The projection is injective on each sheet.
    intro a z hz z' hz' hzz'
    obtain ⟨u, hu, rfl⟩ := (hmemS a z).mp hz
    obtain ⟨u', hu', rfl⟩ := (hmemS a z').mp hz'
    rw [proj_mk, proj_mk] at hzz'
    obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (hqc.apply_eq_iff_mem_orbit.mp hzz')
    rw [← hm, hdisj m ⟨u, ⟨u', hu', hm⟩, hu⟩, one_smul]
  · -- Each sheet surjects onto the base set.
    rintro a v ⟨u, hu, rfl⟩
    exact ⟨mk G u a, (hmemS a _).mpr ⟨u, hu, rfl⟩, proj_mk A hq u a⟩
  · -- Distinct sheets are disjoint.
    intro a a' hne
    refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
    obtain ⟨u, hu, rfl⟩ := (hmemS a z).mp hz
    obtain ⟨u', hu', hEq⟩ := (hmemS a' _).mp hz'
    exact (eq_and_eq_of_mk_eq hdisj hu' hu hEq).2.symm
  · -- The sheets exhaust the preimage of the base set.
    intro z hz
    obtain ⟨⟨w, b⟩, rfl⟩ := ht.surjective z
    rw [Set.mem_preimage] at hz
    obtain ⟨u, hu, hqu⟩ := hz
    obtain ⟨m, hm⟩ := hqc.apply_eq_iff_mem_orbit.mp hqu.symm
    have hmu : m • u = w := hm
    refine Set.mem_iUnion.mpr ⟨m⁻¹ • b, (hmemS _ _).mpr ⟨u, hu, ?_⟩⟩
    rw [← mk_smul_left m u b, hmu]

variable (A) in
/-- *The balanced product of a quotient covering map with a discrete set is a covering map.*

If $`q : E \to X` presents {lean}`X` as the quotient of {lean}`E` by a group {lean}`G` in the sense
of {name}`IsQuotientCoveringMap`, and {lean}`A` is a discrete {lean}`G`-set, then the descended
projection of the balanced product $`E \times_G A` to {lean}`X` is a covering map. -/
theorem isCoveringMap_proj (hqc : IsQuotientCoveringMap q G) : IsCoveringMap (proj A hq) := by
  let _ : ContinuousConstSMul G A := ⟨fun _ => continuous_of_discreteTopology⟩
  cases isEmpty_or_nonempty A with
  | inl _ =>
    exact IsCoveringMap.of_isEmpty _
  | inr _ =>
    intro x
    obtain ⟨e, rfl⟩ := hqc.surjective x
    obtain ⟨U, hU, hdisj⟩ := hqc.disjoint e
    exact isEvenlyCovered_of_smul_disjoint A hq hqc isOpen_interior
      (fun g hg => hdisj g (hg.mono (by grw [interior_subset])))
      (mem_interior_iff_mem_nhds.mpr hU)

end Covering

section Fiber

variable (A) in
/-- *The fibre of the balanced product over {lean}`x` is {lean}`A`.* The bijection sends $`a` to the
class of $`(e, a)`; it depends on the chosen point {lean}`e` of the fibre of {lean}`q`.

Only two consequences of {lean}`q` being a quotient covering map are used, and neither involves a
topology: the action on {lean}`E` is free, and points of {lean}`E` with the same image lie in one
orbit. -/
noncomputable def fiberEquiv [IsCancelSMul G E]
    (hfiber : ∀ {e₁ e₂ : E}, q e₁ = q e₂ → e₁ ∈ MulAction.orbit G e₂) {x : X} (e : q ⁻¹' {x}) :
    A ≃ proj A hq ⁻¹' {x} := by
  refine Equiv.ofBijective (fun a => ⟨mk G (e : E) a, ?_⟩) ⟨?_, ?_⟩
  · rw [Set.mem_preimage, Set.mem_singleton_iff, proj_mk]
    exact e.property
  · intro a a' hEq
    obtain ⟨g, hg, rfl⟩ := mk_eq_mk_iff.mp (congrArg Subtype.val hEq)
    rw [IsCancelSMul.eq_one_of_smul hg, one_smul]
  · rintro ⟨z, hz⟩
    obtain ⟨⟨w, b⟩, rfl⟩ := Quotient.mk''_surjective z
    rw [Set.mem_preimage, Set.mem_singleton_iff, proj_mk] at hz
    obtain ⟨g, hge⟩ := MulAction.mem_orbit_iff.mp (hfiber (hz.trans e.property.symm))
    exact ⟨g⁻¹ • b, Subtype.ext <| by dsimp only; rw [← mk_smul_left, hge]⟩

variable (A) in
/-- The fibre bijection of the balanced product sends {lean}`a` to the class of $`(e, a)`. -/
@[simp]
theorem fiberEquiv_apply_coe [IsCancelSMul G E]
    (hfiber : ∀ {e₁ e₂ : E}, q e₁ = q e₂ → e₁ ∈ MulAction.orbit G e₂) {x : X} (e : q ⁻¹' {x})
    (a : A) :
    (fiberEquiv A hq hfiber e a : BalancedProduct G E A) = mk G (e : E) a :=
  (rfl)

end Fiber

end BalancedProduct

end TauCeti
