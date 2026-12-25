/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CobordismDegree
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
public import TauCeti.LowDimTopology.Heegaard.Triple.Torus
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Group.AffineSequence
import TauCeti.Data.Int.MulPred
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-one triple of a two-handle

Fix $`p \ge 1`. On the torus $`\mathbb{R}^2 / \mathbb{Z}^2` let $`\alpha` be the line $`y = 0`
oriented by increasing $`x`, $`\beta` the line $`x = -1 / (2p)` oriented by decreasing $`y`, and
$`\gamma` the closed curve $`t \mapsto (t, -p t)` oriented by increasing $`t`. Then $`\alpha` meets
$`\beta` once, at $`x = (-1 / (2p), 0)`, $`\beta` meets $`\gamma` once, at
$`y = (-1 / (2p), 1 / 2)`, and $`\alpha` meets $`\gamma` in the $`p` points $`w_m = (m / p, 0)`. So
$`(\alpha, \beta)` and $`(\beta, \gamma)` are diagrams of $`S^3`, and $`(\alpha, \gamma)` is a
genus-one diagram of a lens space with $`p` generators, one in each of its spin^c structures. The
triple diagram $`(T^2, \alpha, \beta, \gamma)` presents the cobordism obtained by attaching a
two-handle to $`S^3 \times [0, 1]` along an unknot; its four-manifold $`X_{\alpha\beta\gamma}` with
the $`S^3` end $`(\beta, \gamma)` filled in is the two-handle cobordism $`W` from the first $`S^3`
to the lens space. This file computes the triangle domains, the periodic domains, Sarkar's Maslov
indices and the grading shifts of this triple, compares the shifts with the degree
$`(c_1(\mathfrak{s})^2 - 2 \chi(W) - 3 \sigma(W)) / 4` of the cobordism maps
({name}`LinearMap.cobordismDegree`), and computes the domains counted by its triangle maps. This is
the two-handle model from which Ozsváth and Szabó normalize the absolute grading.

*The incidence data.* Along $`\alpha` the points are $`x, w_0, \ldots, w_{p-1}`, and along $`\gamma`
they are $`y, w_0, \ldots, w_{p-1}`. The three curves cut the torus into $`p + 2` discs, labelled
$`0, \ldots, p + 1` so that the $`\alpha`-arc starting at the $`s`-th point of $`\alpha` has the
region $`s` on its left and the region $`s + 1` on its right. The regions $`0` and $`p + 1` are the
small triangles with corners $`x, w_0, y` and $`w_{p-1}, x, y` that $`\beta` cuts off the strips
between consecutive arcs of $`\gamma`, and the regions $`1, \ldots, p` are these strips, the regions
$`1` and $`p` without the triangles. The basepoint lies in the region $`1`.
{forward_lean}`TauCeti.HeegaardTripleRegionSystem.twoHandleTriple p` records this data; for $`p = 1`
the three curves are, up to translation, the three lines of
{name}`TauCeti.HeegaardTripleRegionSystem.torusTriple`, with $`\beta` and $`\gamma` oriented the
other way and the regions labelled differently. The labels are those of the complementary regions of
the three curves on the torus
({module -checked}`TauCeti.LowDimTopology.Heegaard.Triple.TwoHandle.Region`).

*Triangle domains.* A domain $`D \colon \operatorname{Fin}(p + 2) \to \mathbb{Z}` is a triangle
domain with corners $`x`, $`y`, $`w_i` exactly when its second differences
$`D(t) - 2 D(t + 1) + D(t + 2)`, $`t < p`, vanish except for the value $`1` at $`t = i`;
equivalently $`D(t) = D(0) + \sigma t + \max(0, t - i - 1)` with $`\sigma = D(1) - D(0)`
({forward}`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_iff`). So the
triangle classes at $`w_i` are the translates of one of them by the whole torus and by the triply
periodic domain $`P_0(t) = t - 1`, which generates all triply periodic domains
({forward}`TauCeti.HeegaardTripleRegionSystem.triplyPeriodicDomains_twoHandleTriple`);
$`\partial P_0 = \alpha + p \beta - \gamma` caps off to the core of the two-handle. The nonnegative
ones avoiding the basepoint are $`T_i(t) = \max(0, t - i - 1)`, the region $`p + 1` for
$`i = p - 1`, and for $`i = 0` also the region $`0`
({forward}`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_and_nonneg_iff`).

*Maslov index and grading shift.* With all regions discs, Sarkar's Maslov index of a triangle domain
at $`w_i` is $`2 D(0) - p \sigma^2 + (2 i + 2 - p) \sigma`
({forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple`); in particular the
nonnegative triangle domains avoiding the basepoint have Maslov index zero
({forward}`TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple_eq_zero`). The basepoint
multiplicity of $`D` is $`D(1)`, so the grading shift for gradings $`gr` of the three diagrams is
$`gr(w_i) - gr(x) - gr(y) - p \sigma^2 + (2 i - p) \sigma`. Completing the square, with
$`k = 2 p \sigma + p - 2 i`, this is

$`gr(w_i) - gr(x) - gr(y) - (p - (p - 2 i)^2) / (4 p) + (p - k^2) / (4 p)`,

and $`(p - k^2) / (4 p)` is the degree $`(c^2 - 2 \chi - 3 \sigma) / 4` of a cobordism with Euler
characteristic $`1` and intersection form $`\langle-p\rangle`, whose first Chern class takes the
value $`k` on the generator of $`H_2` ({name}`LinearMap.cobordismDegree_neg_mul_smul_one`): the
two-handle cobordism along an unknot of framing $`-p`. The value $`k` is odd exactly when $`p` is,
as the value of a characteristic class must be, and adding $`P_0` changes it by $`2 p` and the shift
by $`-k - p`, as twisting by the core class changes the degree
({name}`LinearMap.cobordismDegree_add_two_smul`). That $`k` is, up to the sign fixed by an
orientation of the core, the value of the first Chern class of the spin^c structure of the triangle
class is the geometric content of this identification and is not formalized here. Hence every
grading shift at $`w_i` is the cobordism degree of its class exactly when
$`gr(w_i) = gr(x) + gr(y) + (p - (p - 2 i)^2) / (4 p)`
({forward}`TauCeti.HeegaardTripleRegionSystem.forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff`).
With the two copies of $`S^3` in degree $`0`, this assigns $`w_i` the degree
$`(p - (p - 2 i)^2) / (4 p)`. These are the correction terms of the lens space bounding the
two-handle of framing $`-p` given by Ozsváth and Szabó's recursion (Proposition 4.8 with $`q = 1`),
and the lattice correction terms $`(p - k_0^2) / (4 p)` of the one-vertex plumbing of weight $`-p`
at $`k_0 = p - 2 i`
({name (scope := "TauCeti.LowDimTopology.Plumbing.OneVertex")}`TauCeti.oneVertexPlumbing_latticeCorrectionTerm`).

*Admissibility.* For $`p \ge 1` none of the three diagrams has a nonzero periodic domain, since
$`\partial P_0` contains all three curves, so the triple has no nonzero sum of doubly periodic
domains and is weakly admissible, and strongly admissible at every triangle domain
({forward}`TauCeti.HeegaardTripleRegionSystem.doublyPeriodicDomains_twoHandleTriple`). But $`P_0`
itself is not such a sum, so the general finiteness theorems for the triangle counts, which assume
that every triply periodic domain is a sum of doubly periodic domains, do not apply. Two triangle
domains at $`w_i` differ by a sum of doubly periodic domains and copies of the whole surface exactly
when they have the same $`\sigma`
({forward (full := TauCeti.HeegaardTripleRegionSystem.sub_mem_doublyPeriodicDomains_sup_zmultiples_one_twoHandleTriple_iff)}`sub_mem_doublyPeriodicDomains_sup_zmultiples_one_twoHandleTriple_iff`),
so the classes of triangle domains, which on the geometric triple are the spin^c structures of $`W`,
are indexed by $`\sigma`, or by $`k`.

*The triangle counts.* Each class contains exactly one triangle domain of Maslov index zero,

$`D_{\sigma}(t) = p \sigma (\sigma + 1) / 2 - \sigma (i + 1) + \sigma t + \max(0, t - i - 1)`

({forward}`TauCeti.HeegaardTripleRegionSystem.twoHandleTriangleDomain`), and it is nonnegative. So
the domains counted by the minus triangle map from $`x` and $`y` to $`w_i` are the $`D_{\sigma}`,
$`\sigma \in \mathbb{Z}`
({forward}`TauCeti.HeegaardTripleRegionSystem.minusTriangleDomains_twoHandleTriple`): infinitely
many, with basepoint multiplicities
$`n_z(D_{\sigma}) = \sigma (p \sigma + p - 2 i) / 2 = (k^2 - (p - 2 i)^2) / (8 p)`, although the
triple is strongly admissible. In each class the minus count from $`x` and $`y` to $`w_i` is the
single term $`U^{n_z(D_{\sigma})} w_i`, whose degree $`gr(w_i) - 2 n_z(D_{\sigma})` is the cobordism
degree $`(p - k^2) / (4 p)` for the gradings above. The count is also finite once the basepoint
multiplicity is fixed: for each Maslov index and each basepoint multiplicity there are only finitely
many triangle domains, since $`\sigma` is then a root of a quadratic polynomial
({forward}`TauCeti.HeegaardTripleRegionSystem.finite_setOf_isTriangleDomain_twoHandleTriple`). The
hat map counts the $`D_{\sigma}` avoiding the basepoint, $`n_z(D_{\sigma}) = 0`: $`D_0 = T_i`, and
for $`i = 0` also $`D_{-1}`, the region $`0`. These two classes have $`k = \pm p` and cancel, so the
hat triangle map sends $`x \otimes y` to $`w_1 + \cdots + w_{p-1}`
({forward}`TauCeti.HeegaardTripleRegionSystem.hatTriangleMap_twoHandleTriple_single_single`). These
are counts of domains; that each counted domain carries exactly one holomorphic triangle is analytic
and is not formalized here.

## Main definitions

In the namespace {name}`TauCeti.HeegaardTripleRegionSystem`:

* {forward_lean (ns := TauCeti.HeegaardTripleRegionSystem)}`twoHandleTriple p`: the incidence data
  of the triple.
* {forward_lean (ns := TauCeti.HeegaardTripleRegionSystem)}`twoHandleGenerator p i`: the generator
  of $`(\alpha, \gamma)` at the point $`w_i`.
* {forward_lean (ns := TauCeti.HeegaardTripleRegionSystem)}`twoHandleTriangleDomain i σ`: the
  triangle domain $`D_{\sigma}` at $`w_i` of Maslov index zero.

## Main results

In the namespace {name}`TauCeti.HeegaardTripleRegionSystem`:

* {forward (full := TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_iff)}`isTriangleDomain_twoHandleTriple_iff`:
  the triangle domains with corners $`x`, $`y`, $`w_i`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.triplyPeriodicDomains_twoHandleTriple)}`triplyPeriodicDomains_twoHandleTriple`:
  the triply periodic domains are the multiples of $`P_0`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_and_nonneg_iff)}`isTriangleDomain_twoHandleTriple_and_nonneg_iff`:
  the nonnegative triangle domains at $`w_i` avoiding the basepoint.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple)}`maslovIndex_twoHandleTriple`:
  Sarkar's Maslov index of the triangle domains, and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple_eq_zero)}`maslovIndex_twoHandleTriple_eq_zero`:
  it vanishes on the nonnegative ones avoiding the basepoint.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.gradingShift_twoHandleTriple)}`gradingShift_twoHandleTriple`:
  the grading shift, and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.gradingShift_twoHandleTriple_eq_cobordismDegree_add)}`gradingShift_twoHandleTriple_eq_cobordismDegree_add`:
  the grading shift as a cobordism degree.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff)}`forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff`:
  the grading of $`w_i` for which all shifts at $`w_i` are cobordism degrees.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.doublyPeriodicDomains_twoHandleTriple)}`doublyPeriodicDomains_twoHandleTriple`,
  {forward (full := TauCeti.HeegaardTripleRegionSystem.weaklyAdmissible_twoHandleTriple)}`weaklyAdmissible_twoHandleTriple`,
  {forward (full := TauCeti.HeegaardTripleRegionSystem.stronglyAdmissible_twoHandleTriple)}`stronglyAdmissible_twoHandleTriple`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.not_triplyPeriodicDomains_le_doublyPeriodicDomains_twoHandleTriple)}`not_triplyPeriodicDomains_le_doublyPeriodicDomains_twoHandleTriple`:
  admissibility.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.sub_mem_doublyPeriodicDomains_sup_zmultiples_one_twoHandleTriple_iff)}`sub_mem_doublyPeriodicDomains_sup_zmultiples_one_twoHandleTriple_iff`:
  the classes of triangle domains are indexed by $`\sigma`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.minusTriangleDomains_twoHandleTriple)}`minusTriangleDomains_twoHandleTriple`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.infinite_minusTriangleDomains_twoHandleTriple)}`infinite_minusTriangleDomains_twoHandleTriple`:
  the domains counted by the minus triangle map are the $`D_{\sigma}`, infinitely many.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.finite_setOf_isTriangleDomain_twoHandleTriple)}`finite_setOf_isTriangleDomain_twoHandleTriple`:
  finiteness at fixed Maslov index and basepoint multiplicity.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.hatTriangleCoefficient_twoHandleTriple)}`hatTriangleCoefficient_twoHandleTriple`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.hatTriangleMap_twoHandleTriple_single_single)}`hatTriangleMap_twoHandleTriple_single_single`:
  the hat triangle map sends $`x \otimes y` to $`w_1 + \cdots + w_{p-1}`.

## References

* P. Ozsváth and Z. Szabó, _Holomorphic triangles and invariants for smooth four-manifolds_,
  Adv. Math. *202* (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §7
  (absolute gradings fixed by the degree of the maps of two-handle cobordisms, Theorem 7.1).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8 (admissibility of triples,
  Definition 8.8, and finiteness of the triangle counts, Lemmas 8.9–8.11).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), Proposition 4.8 (the correction terms
  of lens spaces, computed from the two-handle cobordisms between them).
* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673) (the Maslov index of triangle domains).
-/

public section

open Finset Polynomial

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable (p : ℕ)

/-- The intersection data of two closed curves meeting in {lean}`p` points. -/
private def twoHandleIntersection : HeegaardIntersectionSystem 1 (Fin p) where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0

/-- The points of $`\alpha` (or of $`\gamma`) of the two-handle triple in their order along the
curve: the point of $`\alpha \cap \beta` (or of $`\beta \cap \gamma`) first, then the points
$`w_0, \ldots, w_{p-1}` of $`\alpha \cap \gamma`. -/
private def twoHandlePointEquiv : Fin (p + 1) ≃ Unit ⊕ Fin p where
  toFun := Fin.cases (.inl ()) .inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv s := by cases s using Fin.cases <;> rfl
  right_inv := by rintro (⟨⟩ | m) <;> rfl

/-- The next point along $`\alpha` (or along $`\gamma`). -/
private def twoHandleNext : Equiv.Perm (Unit ⊕ Fin p) :=
  (twoHandlePointEquiv p).permCongr (finRotate (p + 1))

/-- All points of $`\alpha` (or of $`\gamma`) lie in one cycle of the successor map. -/
private theorem sameCycle_twoHandleNext (a b : Unit ⊕ Fin p) :
    (twoHandleNext p).SameCycle a b := by
  obtain ⟨i, hi⟩ : (finRotate (p + 1)).SameCycle ((twoHandlePointEquiv p).symm a)
      ((twoHandlePointEquiv p).symm b) := by
    rcases p with _ | n
    · exact ⟨0, Fin.ext (by omega)⟩
    · exact isCycle_finRotate.sameCycle
        (Equiv.Perm.mem_supportFinset_iff.mp (by simp [supportFinset_finRotate]))
        (Equiv.Perm.mem_supportFinset_iff.mp (by simp [supportFinset_finRotate]))
  refine ⟨i, ?_⟩
  rw [twoHandleNext, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

@[simp]
private theorem twoHandlePointEquiv_zero : twoHandlePointEquiv p 0 = .inl () := by
  rw [twoHandlePointEquiv, Equiv.coe_fn_mk, Fin.cases_zero]

@[simp]
private theorem twoHandlePointEquiv_succ (m : Fin p) : twoHandlePointEquiv p m.succ = .inr m := by
  rw [twoHandlePointEquiv, Equiv.coe_fn_mk, Fin.cases_succ]

@[simp]
private theorem twoHandlePointEquiv_symm_inl :
    (twoHandlePointEquiv p).symm (.inl ()) = 0 :=
  rfl

@[simp]
private theorem twoHandlePointEquiv_symm_inr (m : Fin p) :
    (twoHandlePointEquiv p).symm (.inr m) = m.succ :=
  rfl

@[simp]
private theorem twoHandleNext_symm_inl :
    (twoHandleNext p).symm (.inl ()) = twoHandlePointEquiv p (Fin.last p) := by
  rw [Equiv.symm_apply_eq, twoHandleNext, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    finRotate_last, twoHandlePointEquiv_zero]

@[simp]
private theorem twoHandleNext_symm_inr (m : Fin p) :
    (twoHandleNext p).symm (.inr m) = twoHandlePointEquiv p m.castSucc := by
  have h : finRotate (p + 1) m.castSucc = m.succ :=
    Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last m).ne]; simp)
  rw [Equiv.symm_apply_eq, twoHandleNext, Equiv.permCongr_apply, Equiv.symm_apply_apply, h,
    twoHandlePointEquiv_succ]

/-- The incidence data of the lines $`\alpha : y = 0` and $`\beta : x = -1 / (2p)` and the curve
$`\gamma : t \mapsto (t, -p t)` on the torus, with the regions labelled $`0, \ldots, p + 1` so that
the $`\alpha`-arc starting at the $`s`-th point of $`\alpha` (in the order
$`x, w_0, \ldots, w_{p-1}`) has the region $`s` on its left and the region $`s + 1` on its right,
and the $`\gamma`-arc starting at the $`s`-th point of $`\gamma` (in the order
$`y, w_0, \ldots, w_{p-1}`) has the region $`s + 1` on its left and the region $`s` on its right.
The $`\beta`-arc from $`x` to $`y` separates the regions $`1` and $`p + 1`, the one from $`y` to
$`x` the regions $`0` and {lean}`p`. The basepoint lies in the region $`1`. -/
def twoHandleTriple : HeegaardTripleRegionSystem 1 Unit Unit (Fin p) (Fin (p + 2)) Unit where
  alphaBeta := torusIntersection
  betaGamma := torusIntersection
  alphaGamma := twoHandleIntersection p
  alphaNext := twoHandleNext p
  alphaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (sameCycle_twoHandleNext p) _
  betaNext := Equiv.swap (.inl ()) (.inr ())
  betaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  gammaNext := twoHandleNext p
  gammaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (sameCycle_twoHandleNext p) _
  alphaLeft a := ((twoHandlePointEquiv p).symm a).castSucc
  alphaRight a := ((twoHandlePointEquiv p).symm a).succ
  betaLeft := Sum.elim (fun _ => 1) (fun _ => 0)
  betaRight := Sum.elim (fun _ => Fin.last (p + 1)) (fun _ => (Fin.last p).castSucc)
  gammaLeft a := ((twoHandlePointEquiv p).symm a).succ
  gammaRight a := ((twoHandlePointEquiv p).symm a).castSucc
  crossing_alphaBeta := fun ⟨⟩ => HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inr ⟨by simp, by simp, by simp, by simp⟩
  crossing_betaGamma := fun ⟨⟩ => HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inl ⟨by simp, by simp, by simp, by simp⟩
  crossing_alphaGamma m := HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inr ⟨by simp, by simp only [twoHandleNext_symm_inr, Equiv.symm_apply_apply,
      twoHandlePointEquiv_symm_inr]; exact Fin.succ_castSucc m, by simp, by simp⟩
  basepoint _ := 1

/-- The basepoint of {lean}`twoHandleTriple p` lies in the region $`1`. -/
@[simp]
theorem twoHandleTriple_basepoint (z : Unit) : (twoHandleTriple p).basepoint z = 1 := by
  simp [twoHandleTriple]

/-- The $`\alpha`-arc from $`x` to $`w_0` has the region $`0` on its left. -/
@[simp]
theorem twoHandleTriple_alphaLeft_inl (u : Unit) : (twoHandleTriple p).alphaLeft (.inl u) = 0 := by
  cases u
  simp [twoHandleTriple]

/-- The $`\alpha`-arc starting at $`w_m` has the region $`m + 1` on its left. -/
@[simp]
theorem twoHandleTriple_alphaLeft_inr (m : Fin p) :
    (twoHandleTriple p).alphaLeft (.inr m) = m.succ.castSucc := by
  simp [twoHandleTriple]

/-- The $`\alpha`-arc from $`x` to $`w_0` has the region $`1` on its right. -/
@[simp]
theorem twoHandleTriple_alphaRight_inl (u : Unit) :
    (twoHandleTriple p).alphaRight (.inl u) = 1 := by
  cases u
  simp [twoHandleTriple]

/-- The $`\alpha`-arc starting at $`w_m` has the region $`m + 2` on its right. -/
@[simp]
theorem twoHandleTriple_alphaRight_inr (m : Fin p) :
    (twoHandleTriple p).alphaRight (.inr m) = m.succ.succ := by
  simp [twoHandleTriple]

/-- The $`\beta`-arc from $`x` to $`y` has the region $`1` on its left. -/
@[simp]
theorem twoHandleTriple_betaLeft_inl (u : Unit) : (twoHandleTriple p).betaLeft (.inl u) = 1 :=
  (rfl)

/-- The $`\beta`-arc from $`y` to $`x` has the region $`0` on its left. -/
@[simp]
theorem twoHandleTriple_betaLeft_inr (u : Unit) : (twoHandleTriple p).betaLeft (.inr u) = 0 :=
  (rfl)

/-- The $`\beta`-arc from $`x` to $`y` has the region $`p + 1` on its right. -/
@[simp]
theorem twoHandleTriple_betaRight_inl (u : Unit) :
    (twoHandleTriple p).betaRight (.inl u) = Fin.last (p + 1) :=
  (rfl)

/-- The $`\beta`-arc from $`y` to $`x` has the region {lean}`p` on its right. -/
@[simp]
theorem twoHandleTriple_betaRight_inr (u : Unit) :
    (twoHandleTriple p).betaRight (.inr u) = (Fin.last p).castSucc :=
  (rfl)

/-- The $`\gamma`-arc from $`y` to $`w_0` has the region $`1` on its left. -/
@[simp]
theorem twoHandleTriple_gammaLeft_inl (u : Unit) : (twoHandleTriple p).gammaLeft (.inl u) = 1 := by
  cases u
  simp [twoHandleTriple]

/-- The $`\gamma`-arc starting at $`w_m` has the region $`m + 2` on its left. -/
@[simp]
theorem twoHandleTriple_gammaLeft_inr (m : Fin p) :
    (twoHandleTriple p).gammaLeft (.inr m) = m.succ.succ := by
  simp [twoHandleTriple]

/-- The $`\gamma`-arc from $`y` to $`w_0` has the region $`0` on its right. -/
@[simp]
theorem twoHandleTriple_gammaRight_inl (u : Unit) :
    (twoHandleTriple p).gammaRight (.inl u) = 0 := by
  cases u
  simp [twoHandleTriple]

/-- The $`\gamma`-arc starting at $`w_m` has the region $`m + 1` on its right. -/
@[simp]
theorem twoHandleTriple_gammaRight_inr (m : Fin p) :
    (twoHandleTriple p).gammaRight (.inr m) = m.succ.castSucc := by
  simp [twoHandleTriple]

/-- The generator of the diagram $`(\alpha, \gamma)` of {lean}`twoHandleTriple p` at the point
$`w_i`. -/
def twoHandleGenerator (i : Fin p) : (twoHandleTriple p).alphaGamma.Generator :=
  (twoHandleIntersection p).generatorOf 1 (fun _ => i) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The generator at $`w_i` chooses the point $`w_i`. -/
@[simp]
theorem coe_twoHandleGenerator_snd (i : Fin p) (j : Fin 1) :
    ((twoHandleGenerator p i).2 j : Fin p) = i := by
  simp [twoHandleGenerator]

/-- The $`0`-chain of the generator at $`w_i` is the point $`w_i`. -/
@[simp]
theorem generatorChain_twoHandleGenerator (i : Fin p) :
    (twoHandleTriple p).alphaGamma.generatorChain (twoHandleGenerator p i) = Pi.single i 1 := by
  funext j
  simp [HeegaardIntersectionSystem.generatorChain_apply, Pi.single_apply, eq_comm]

/-- The generators of the diagram $`(\alpha, \gamma)` of {lean}`twoHandleTriple p` are indexed by
the points of $`\alpha \cap \gamma`. -/
theorem twoHandleGenerator_bijective : Function.Bijective (twoHandleGenerator p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w => w.2 0, fun _ => by simp, fun w => ?_⟩
  refine HeegaardIntersectionSystem.point_injective _ (funext fun i => ?_)
  simp [Subsingleton.elim i 0]

variable {p}

section Boundary

variable (D : Fin (p + 2) → ℤ)

private theorem alphaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).alphaArcBoundary ((twoHandleTriple p).alphaBoundary D) (.inl u) =
      D (Fin.last p).castSucc - D (Fin.last (p + 1)) - (D 0 - D 1) := by
  cases u
  simp [twoHandleTriple]

private theorem alphaArcBoundary_inr (m : Fin p) :
    (twoHandleTriple p).alphaArcBoundary ((twoHandleTriple p).alphaBoundary D) (.inr m) =
      D m.castSucc.castSucc - 2 * D m.castSucc.succ + D m.succ.succ := by
  simp [twoHandleTriple]
  ring

private theorem betaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).betaArcBoundary ((twoHandleTriple p).betaBoundary D) (.inl u) =
      D 0 - D (Fin.last p).castSucc - (D 1 - D (Fin.last (p + 1))) := by
  cases u
  simp [twoHandleTriple]

private theorem betaArcBoundary_inr (u : Unit) :
    (twoHandleTriple p).betaArcBoundary ((twoHandleTriple p).betaBoundary D) (.inr u) =
      D 1 - D (Fin.last (p + 1)) - (D 0 - D (Fin.last p).castSucc) := by
  cases u
  simp [twoHandleTriple]

private theorem gammaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).gammaArcBoundary ((twoHandleTriple p).gammaBoundary D) (.inl u) =
      D (Fin.last (p + 1)) - D (Fin.last p).castSucc - (D 1 - D 0) := by
  cases u
  simp [twoHandleTriple]

private theorem gammaArcBoundary_inr (m : Fin p) :
    (twoHandleTriple p).gammaArcBoundary ((twoHandleTriple p).gammaBoundary D) (.inr m) =
      -(D m.castSucc.castSucc - 2 * D m.castSucc.succ + D m.succ.succ) := by
  simp [twoHandleTriple]
  ring

end Boundary

section Domain

variable (x : (twoHandleTriple p).alphaBeta.Generator) (y : (twoHandleTriple p).betaGamma.Generator)

@[simp] private theorem generatorChain_alphaBeta :
    (twoHandleTriple p).alphaBeta.generatorChain x = 1 :=
  generatorChain_torusIntersection x

@[simp] private theorem generatorChain_betaGamma :
    (twoHandleTriple p).betaGamma.generatorChain y = 1 :=
  generatorChain_torusIntersection y

private theorem isTriangleDomain_twoHandleTriple_iff_secondDiff (i : Fin p)
    (D : Fin (p + 2) → ℤ) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ↔
      D 0 + D (Fin.last (p + 1)) - D 1 - D (Fin.last p).castSucc = 1 ∧
        ∀ m, finSecondDiff D m = if m = i then 1 else 0 := by
  simp only [isTriangleDomain_iff, funext_iff, Sum.forall, alphaArcBoundary_inl,
    alphaArcBoundary_inr, betaArcBoundary_inl, betaArcBoundary_inr, gammaArcBoundary_inl,
    gammaArcBoundary_inr, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.one_apply,
    generatorChain_twoHandleGenerator, generatorChain_alphaBeta, generatorChain_betaGamma,
    Pi.single_apply, finSecondDiff_apply, forall_const, neg_inj]
  constructor
  · rintro ⟨⟨-, h⟩, ⟨h₀, -⟩, -⟩
    exact ⟨by linarith, h⟩
  · rintro ⟨h₀, h⟩
    exact ⟨⟨by linarith, h⟩, ⟨by linarith, by linarith⟩, by linarith, h⟩

/-- The second differences of $`t \mapsto a + \sigma t + \max(0, t - i - 1)` vanish except for $`1`
at $`t = i`. -/
private theorem secondDiff_closedForm (a σ : ℤ) (i m : Fin p) :
    finSecondDiff (fun t : Fin (p + 2) => a + σ * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)) m =
      if m = i then 1 else 0 := by
  have key : max 0 ((m : ℤ) - i - 1) - 2 * max 0 ((m : ℤ) + 1 - i - 1) +
      max 0 ((m : ℤ) + 1 + 1 - i - 1) = if m = i then 1 else 0 := by
    split_ifs with h
    · subst h; omega
    · have : (m : ℕ) ≠ i := fun h' => h (Fin.ext h')
      omega
  simp only [finSecondDiff_apply, Fin.val_castSucc, Fin.val_succ]
  push_cast
  linear_combination key

/-- The multiplicities of a domain $`D(t) = D(0) + \sigma t + \max(0, t - i - 1)` in the regions
{lean}`p` and $`p + 1`. -/
private theorem apply_last_of_forall_eq {i : Fin p} {D : Fin (p + 2) → ℤ}
    (h : ∀ t : Fin (p + 2), D t = D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)) :
    D (Fin.last p).castSucc = D 0 + (D 1 - D 0) * p + (p - i - 1) ∧
      D (Fin.last (p + 1)) = D 0 + (D 1 - D 0) * (p + 1) + (p - i) := by
  have hi := i.isLt
  refine ⟨?_, ?_⟩
  · rw [h (Fin.last p).castSucc, Fin.val_castSucc, Fin.val_last,
      show max 0 ((p : ℤ) - i - 1) = p - i - 1 by omega]
  · rw [h (Fin.last (p + 1)), Fin.val_last]
    push_cast
    rw [show max 0 ((p : ℤ) + 1 - i - 1) = p - i by omega]

/-- The multiplicities of a domain $`D(t) = D(0) + \sigma t + \max(0, t - i - 1)` in the regions
{lean}`i`, $`i + 1` and $`i + 2`. -/
private theorem apply_corner_of_forall_eq {i : Fin p} {D : Fin (p + 2) → ℤ}
    (h : ∀ t : Fin (p + 2), D t = D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)) :
    D i.castSucc.castSucc = D 0 + (D 1 - D 0) * i ∧
      D i.castSucc.succ = D 0 + (D 1 - D 0) * (i + 1) ∧
      D i.succ.succ = D 0 + (D 1 - D 0) * (i + 2) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h i.castSucc.castSucc, Fin.val_castSucc, Fin.val_castSucc,
      show max 0 ((i : ℤ) - i - 1) = 0 by omega, add_zero]
  · rw [h i.castSucc.succ, Fin.val_succ, Fin.val_castSucc]
    push_cast
    rw [show max 0 ((i : ℤ) + 1 - i - 1) = 0 by omega, add_zero]
  · rw [h i.succ.succ, Fin.val_succ, Fin.val_succ]
    push_cast
    rw [show max 0 ((i : ℤ) + 1 + 1 - i - 1) = 1 by omega]
    ring

/-- *Triangle domains.* A domain of {lean}`twoHandleTriple p` is a triangle domain with corners
{lean}`x`, {lean}`y`, $`w_i` exactly when $`D(t) = D(0) + \sigma t + \max(0, t - i - 1)` for every
region $`t`, where $`\sigma = D(1) - D(0)`. -/
theorem isTriangleDomain_twoHandleTriple_iff (i : Fin p) (D : Fin (p + 2) → ℤ) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ↔
      ∀ t : Fin (p + 2), D t = D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1) := by
  rw [isTriangleDomain_twoHandleTriple_iff_secondDiff]
  set E : Fin (p + 2) → ℤ := fun t => D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)
  constructor
  · rintro ⟨-, h⟩
    have hE := eq_of_finSecondDiff_eq (f := D) (g := E) (by simp [E]) (by simp [E])
      fun m => by rw [h, secondDiff_closedForm]
    exact fun t => congrFun hE t
  · intro h
    have hD : D = E := funext h
    refine ⟨?_, fun m => by rw [hD, secondDiff_closedForm]⟩
    obtain ⟨hp, hl⟩ := apply_last_of_forall_eq h
    rw [hp, hl]
    ring

/-- The nonnegative triangle domains with corners {lean}`x`, {lean}`y`, $`w_i` avoiding the
basepoint, which lies in the region $`1`, so that $`D(1) = 0`: the domain
$`T_i(t) = \max(0, t - i - 1)`, and for $`i = 0` also the small triangle with corners {lean}`x`,
$`w_0`, {lean}`y`, the region $`0`. -/
theorem isTriangleDomain_twoHandleTriple_and_nonneg_iff (i : Fin p) {D : Fin (p + 2) → ℤ}
    (h₁ : D 1 = 0) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ∧ 0 ≤ D ↔
      D = (fun t : Fin (p + 2) => max 0 ((t : ℕ) - (i : ℤ) - 1)) ∨
        ((i : ℕ) = 0 ∧ D = Pi.single 0 1) := by
  rw [isTriangleDomain_twoHandleTriple_iff]
  have hi := i.isLt
  constructor
  · rintro ⟨h, hD⟩
    have hlast := (apply_last_of_forall_eq h).2
    have h₀ := hD 0
    have hl := hD (Fin.last (p + 1))
    rw [h₁] at hlast
    simp only [Pi.zero_apply] at h₀ hl
    -- `D 0 * p ≤ p - i`, so `D 0` is `0` or `1`, and `1` only for `i = 0`.
    obtain hD₀ | hD₀ : D 0 = 0 ∨ D 0 = 1 := by
      rcases lt_trichotomy (D 0) 1 with h' | h' | h'
      · left; omega
      · right; exact h'
      · nlinarith
    · left
      funext t
      rw [h t, hD₀, h₁]
      ring
    · right
      have hi₀ : (i : ℕ) = 0 := by nlinarith
      refine ⟨hi₀, funext fun t => ?_⟩
      rw [h t, hD₀, h₁, hi₀, Pi.single_apply]
      split_ifs with ht
      · subst ht; simp
      · have : (t : ℕ) ≠ 0 := fun h' => ht (Fin.ext h')
        push_cast
        omega
  · rintro (rfl | ⟨hi₀, rfl⟩)
    · exact ⟨fun t => by simp, fun t => le_max_left _ _⟩
    · refine ⟨fun t => ?_, fun t => ?_⟩
      · have h₁₀ : (1 : Fin (p + 2)) ≠ 0 := Fin.zero_lt_one.ne'
        by_cases ht : t = 0
        · subst ht; simp
        · have : (t : ℕ) ≠ 0 := fun h' => ht (Fin.ext h')
          simp only [Pi.single_apply, ht, h₁₀, ite_true, ite_false, hi₀]
          push_cast
          omega
      · rw [Pi.single_apply]; split_ifs <;> simp

private theorem mem_triplyPeriodicDomains_twoHandleTriple_iff (P : Fin (p + 2) → ℤ) :
    P ∈ (twoHandleTriple p).triplyPeriodicDomains ↔
      P 1 = 0 ∧ P 0 + P (Fin.last (p + 1)) - P 1 - P (Fin.last p).castSucc = 0 ∧
        ∀ m, finSecondDiff P m = 0 := by
  simp only [mem_triplyPeriodicDomains_iff, twoHandleTriple_basepoint, funext_iff, Sum.forall,
    alphaArcBoundary_inl, alphaArcBoundary_inr, betaArcBoundary_inl, betaArcBoundary_inr,
    gammaArcBoundary_inl, gammaArcBoundary_inr, Pi.zero_apply, finSecondDiff_apply, forall_const,
    neg_eq_zero]
  constructor
  · rintro ⟨h₁, ⟨h₀, h⟩, -, -⟩
    exact ⟨h₁, by linarith, h⟩
  · rintro ⟨h₁, h₀, h⟩
    exact ⟨h₁, ⟨by linarith, h⟩, ⟨by linarith, by linarith⟩, by linarith, h⟩

/-- *Triply periodic domains.* The triply periodic domains of {lean}`twoHandleTriple p` are the
multiples of $`P_0(t) = t - 1`, whose boundary is $`\alpha + p \beta - \gamma`. -/
theorem triplyPeriodicDomains_twoHandleTriple :
    (twoHandleTriple p).triplyPeriodicDomains =
      AddSubgroup.zmultiples (fun t : Fin (p + 2) => ((t : ℕ) : ℤ) - 1) := by
  ext P
  rw [mem_triplyPeriodicDomains_twoHandleTriple_iff, AddSubgroup.mem_zmultiples_iff]
  have hsd (k : ℤ) (m : Fin p) :
      finSecondDiff (k • fun t : Fin (p + 2) => ((t : ℕ) : ℤ) - 1) m = 0 := by
    rw [finSecondDiff_smul, Pi.smul_apply, finSecondDiff_apply]
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring
  constructor
  · rintro ⟨h₁, -, h⟩
    refine ⟨-P 0, (eq_of_finSecondDiff_eq (by simp) (by simp [h₁]) fun m => ?_).symm⟩
    rw [h, hsd]
  · rintro ⟨k, rfl⟩
    refine ⟨by simp, ?_, hsd k⟩
    simp only [Pi.smul_apply, Fin.val_zero, Fin.val_one, Fin.val_last, Fin.val_castSucc,
      smul_eq_mul]
    push_cast
    ring

end Domain

section MaslovIndex

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  (D : Fin (p + 2) → ℤ)

private theorem alphaBetaPointMeasure_twoHandleTriple (u : Unit) :
    (twoHandleTriple p).alphaBetaPointMeasure D u =
      ((D (Fin.last p).castSucc + D (Fin.last (p + 1)) + (D 0 + D 1) : ℤ) : ℚ) / 4 := by
  cases u
  simp [twoHandleTriple]

private theorem betaGammaPointMeasure_twoHandleTriple (u : Unit) :
    (twoHandleTriple p).betaGammaPointMeasure D u =
      ((D (Fin.last p).castSucc + D (Fin.last (p + 1)) + (D 0 + D 1) : ℤ) : ℚ) / 4 := by
  cases u
  simp [twoHandleTriple]
  ring

private theorem alphaGammaPointMeasure_twoHandleTriple (m : Fin p) :
    (twoHandleTriple p).alphaGammaPointMeasure D m =
      ((D m.castSucc.castSucc + 2 * D m.castSucc.succ + D m.succ.succ : ℤ) : ℚ) / 4 := by
  simp [twoHandleTriple]
  ring

private theorem betaGammaIntersection_twoHandleTriple :
    (twoHandleTriple p).betaGammaIntersection D D =
      (((D (Fin.last (p + 1)) - D (Fin.last p).castSucc + (D 1 - D 0)) *
        (D 1 + D 0 - (D (Fin.last (p + 1)) + D (Fin.last p).castSucc)) : ℤ) : ℚ) / 4 := by
  simp [betaGammaIntersection_apply, twoHandleTriple]

/-- The Euler measure of a domain of {lean}`twoHandleTriple p`, all of whose regions are discs. -/
private theorem eulerMeasure_twoHandleTriple :
    (twoHandleTriple p).eulerMeasure 1 D =
      ((D 0 - D 1 - D (Fin.last p).castSucc + D (Fin.last (p + 1)) : ℤ) : ℚ) / 4 := by
  have hw : ∑ m : Fin p, (twoHandleTriple p).alphaGammaPointMeasure D m =
      ((4 * ∑ t, D t - 3 * D 0 - D 1 - D (Fin.last p).castSucc - 3 * D (Fin.last (p + 1)) :
        ℤ) : ℚ) / 4 := by
    have hz : ∑ m : Fin p, (D m.castSucc.castSucc + 2 * D m.castSucc.succ + D m.succ.succ) =
        4 * ∑ t, D t - 3 * D 0 - D 1 - D (Fin.last p).castSucc - 3 * D (Fin.last (p + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination -Fin.sum_univ_castSucc_castSucc D - 2 * Fin.sum_univ_castSucc_succ D -
        Fin.sum_univ_succ_succ D
    rw [← hz, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => alphaGammaPointMeasure_twoHandleTriple D m
  rw [eulerMeasure_apply, hw]
  simp only [Pi.one_apply, Int.cast_one, one_mul, Fintype.sum_unique,
    alphaBetaPointMeasure_twoHandleTriple, betaGammaPointMeasure_twoHandleTriple, ← Int.cast_sum]
  push_cast
  ring

variable {D}

/-- *The Maslov index.* With all regions discs, Sarkar's Maslov index of a triangle domain {lean}`D`
with corners {lean}`x`, {lean}`y`, $`w_i` is $`2 D(0) - p \sigma^2 + (2 i + 2 - p) \sigma`, where
$`\sigma = D(1) - D(0)`. -/
theorem maslovIndex_twoHandleTriple {i : Fin p}
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D =
      2 * D 0 - p * (D 1 - D 0) ^ 2 + (2 * i + 2 - p) * (D 1 - D 0) := by
  have h := (isTriangleDomain_twoHandleTriple_iff x y i D).mp hD
  obtain ⟨hp, hl⟩ := apply_last_of_forall_eq h
  obtain ⟨h₀, h₁, h₂⟩ := apply_corner_of_forall_eq h
  rw [maslovIndex_apply, eulerMeasure_twoHandleTriple, betaGammaIntersection_twoHandleTriple]
  simp only [alphaBetaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply,
    Fintype.sum_unique, alphaBetaPointMeasure_twoHandleTriple,
    HeegaardIntersectionSystem.point_apply, coe_twoHandleGenerator_snd,
    alphaGammaPointMeasure_twoHandleTriple]
  rw [hp, hl, h₀, h₁, h₂]
  push_cast
  ring

/-- The nonnegative triangle domains with corners {lean}`x`, {lean}`y`, $`w_i` avoiding the
basepoint
({name}`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_and_nonneg_iff`) have
Maslov index zero: they are the classes that a triangle map counting Maslov index zero triangles
avoiding the basepoint sees at $`x \otimes y \mapsto w_i`. -/
theorem maslovIndex_twoHandleTriple_eq_zero {i : Fin p}
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) (hD₀ : 0 ≤ D)
    (hz : D 1 = 0) : (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D = 0 := by
  rw [maslovIndex_twoHandleTriple hD, hz]
  rcases (isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i hz).mp ⟨hD, hD₀⟩ with
    h | ⟨hi, h⟩
  · have h₀ : D 0 = 0 := by simp only [h, Fin.val_zero]; omega
    rw [h₀]
    ring
  · have h₀ : D 0 = 1 := by rw [h]; simp
    rw [h₀, hi]
    push_cast
    ring

end MaslovIndex

section GradingShift

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  {i : Fin p} {D : Fin (p + 2) → ℤ} (grAB : (twoHandleTriple p).alphaBeta.Generator → ℚ)
  (grBC : (twoHandleTriple p).betaGamma.Generator → ℚ)
  (grAC : (twoHandleTriple p).alphaGamma.Generator → ℚ)

/-- *The grading shift.* For gradings $`gr` of the three diagrams, the grading shift of a triangle
domain {lean}`D` with corners {lean}`x`, {lean}`y`, $`w_i` is
$`gr(w_i) - gr(x) - gr(y) - p \sigma^2 + (2 i - p) \sigma`, where $`\sigma = D(1) - D(0)`. -/
theorem gradingShift_twoHandleTriple
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
      grAC (twoHandleGenerator p i) - grAB x - grBC y - p * (D 1 - D 0) ^ 2 +
        (2 * i - p) * (D 1 - D 0) := by
  rw [gradingShift_def, maslovIndex_twoHandleTriple hD]
  simp only [twoHandleTriple_basepoint, Fintype.sum_unique]
  ring

/-- *The grading shift is a cobordism degree.* The grading shift of a triangle domain {lean}`D` with
corners {lean}`x`, {lean}`y`, $`w_i` is the degree $`(p - k^2) / (4 p)` of the two-handle cobordism
along an unknot of framing $`-p` ({name}`LinearMap.cobordismDegree_neg_mul_smul_one`) at
$`k = 2 p \sigma + p - 2 i`, where $`\sigma = D(1) - D(0)`, plus
$`gr(w_i) - gr(x) - gr(y) - (p - (p - 2 i)^2) / (4 p)`, which depends only on the corners. On the
geometric triple, $`k` is the value of the first Chern class of the spin^c structure of the triangle
class on the core of the two-handle; this identification is not formalized here. -/
theorem gradingShift_twoHandleTriple_eq_cobordismDegree_add
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
      (-(LinearMap.mul ℚ ℚ)).cobordismDegree ((p : ℚ) • LinearMap.id)
          (2 * p * (D 1 - D 0) + p - 2 * i) 1 +
        (grAC (twoHandleGenerator p i) - grAB x - grBC y - (p - (p - 2 * i) ^ 2) / (4 * p)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast i.pos
  rw [gradingShift_twoHandleTriple grAB grBC grAC hD,
    LinearMap.cobordismDegree_neg_mul_smul_one hp]
  field_simp
  ring

/-- *The normalization from the two-handle.* Every triangle domain with corners {lean}`x`,
{lean}`y`, $`w_i` has grading shift equal to the cobordism degree $`(p - k^2) / (4 p)` of its class,
with $`k = 2 p \sigma + p - 2 i` as in
{name}`TauCeti.HeegaardTripleRegionSystem.gradingShift_twoHandleTriple_eq_cobordismDegree_add`,
exactly when $`gr(w_i) = gr(x) + gr(y) + (p - (p - 2 i)^2) / (4 p)`. With {lean}`x` and {lean}`y` in
degree $`0`, as the generators of the two diagrams of $`S^3`, this is the correction term of the
lens space in the spin^c structure of $`w_i`. -/
theorem forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff
    (x : (twoHandleTriple p).alphaBeta.Generator) (y : (twoHandleTriple p).betaGamma.Generator)
    (i : Fin p) :
    (∀ D, (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D →
      (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
        (-(LinearMap.mul ℚ ℚ)).cobordismDegree ((p : ℚ) • LinearMap.id)
          (2 * p * (D 1 - D 0) + p - 2 * i) 1) ↔
      grAC (twoHandleGenerator p i) = grAB x + grBC y + (p - (p - 2 * i) ^ 2) / (4 * p) := by
  constructor
  · intro h
    have hT := ((isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i (D := fun t : Fin (p + 2) =>
      max 0 ((t : ℕ) - (i : ℤ) - 1)) (by simp)).mpr (.inl rfl)).1
    have := h _ hT
    rw [gradingShift_twoHandleTriple_eq_cobordismDegree_add grAB grBC grAC hT] at this
    linarith
  · intro h D hD
    rw [gradingShift_twoHandleTriple_eq_cobordismDegree_add grAB grBC grAC hD, h]
    ring

end GradingShift

section Admissibility

/-- A triply periodic domain of {lean}`twoHandleTriple p` is a multiple of $`P_0(t) = t - 1`. -/
private theorem exists_eq_zsmul_of_mem_triplyPeriodicDomains {P : Fin (p + 2) → ℤ}
    (hP : P ∈ (twoHandleTriple p).triplyPeriodicDomains) :
    ∃ k : ℤ, P = k • fun t : Fin (p + 2) => ((t : ℕ) : ℤ) - 1 := by
  rw [triplyPeriodicDomains_twoHandleTriple, AddSubgroup.mem_zmultiples_iff] at hP
  obtain ⟨k, rfl⟩ := hP
  exact ⟨k, rfl⟩

/-- The diagram $`(\alpha, \beta)` of $`S^3` in {lean}`twoHandleTriple p` has no nonzero periodic
domain: the only triply periodic domains are the multiples of $`P_0`, whose boundary contains
$`-\gamma`. -/
theorem alphaBetaPeriodicDomains_twoHandleTriple :
    (twoHandleTriple p).alphaBetaPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  obtain ⟨k, rfl⟩ := exists_eq_zsmul_of_mem_triplyPeriodicDomains
    (alphaBetaPeriodicDomains_le_triplyPeriodicDomains hP)
  have h := congrFun (mem_alphaBetaPeriodicDomains_iff.mp hP).2.2.2 (.inl ())
  simp [twoHandleTriple] at h
  simp [h]

/-- The diagram $`(\beta, \gamma)` of $`S^3` in {lean}`twoHandleTriple p` has no nonzero periodic
domain: the only triply periodic domains are the multiples of $`P_0`, whose boundary contains
$`\alpha`. -/
theorem betaGammaPeriodicDomains_twoHandleTriple :
    (twoHandleTriple p).betaGammaPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  obtain ⟨k, rfl⟩ := exists_eq_zsmul_of_mem_triplyPeriodicDomains
    (betaGammaPeriodicDomains_le_triplyPeriodicDomains hP)
  have h := congrFun (mem_betaGammaPeriodicDomains_iff.mp hP).2.1 (.inl ())
  simp [twoHandleTriple] at h
  simp [h]

/-- For $`p \ne 0`, the diagram $`(\alpha, \gamma)` of the lens space in {lean}`twoHandleTriple p`
has no nonzero periodic domain: the only triply periodic domains are the multiples of $`P_0`, whose
boundary contains $`p \beta`. For $`p = 0` the curves $`\alpha` and $`\gamma` do not meet, and
$`P_0` is a periodic domain of $`(\alpha, \gamma)`. -/
theorem alphaGammaPeriodicDomains_twoHandleTriple (hp : p ≠ 0) :
    (twoHandleTriple p).alphaGammaPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  obtain ⟨k, rfl⟩ := exists_eq_zsmul_of_mem_triplyPeriodicDomains
    (alphaGammaPeriodicDomains_le_triplyPeriodicDomains hP)
  have h := congrFun (mem_alphaGammaPeriodicDomains_iff.mp hP).2.2.1 (.inl ())
  simp [twoHandleTriple] at h
  simp [h.resolve_right hp]

/-- For $`p \ne 0`, the triple {lean}`twoHandleTriple p` has no nonzero sum of doubly periodic
domains. -/
theorem doublyPeriodicDomains_twoHandleTriple (hp : p ≠ 0) :
    (twoHandleTriple p).doublyPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  obtain ⟨P₁, h₁, P₂, h₂, P₃, h₃, rfl⟩ := mem_doublyPeriodicDomains_iff.mp hP
  rw [alphaBetaPeriodicDomains_twoHandleTriple, AddSubgroup.mem_bot] at h₁
  rw [betaGammaPeriodicDomains_twoHandleTriple, AddSubgroup.mem_bot] at h₂
  rw [alphaGammaPeriodicDomains_twoHandleTriple hp, AddSubgroup.mem_bot] at h₃
  simp [h₁, h₂, h₃]

/-- For $`p \ne 0`, the triply periodic domain $`P_0` of {lean}`twoHandleTriple p` is not a sum of
doubly periodic domains. So the finiteness theorems for the triangle counts which assume that every
triply periodic domain is such a sum, such as
{name}`TauCeti.HeegaardTripleRegionSystem.StronglyAdmissible.finite_minusTriangleDomains`, do not
apply to this triple. -/
theorem not_triplyPeriodicDomains_le_doublyPeriodicDomains_twoHandleTriple (hp : p ≠ 0) :
    ¬(twoHandleTriple p).triplyPeriodicDomains ≤ (twoHandleTriple p).doublyPeriodicDomains := by
  rw [triplyPeriodicDomains_twoHandleTriple, doublyPeriodicDomains_twoHandleTriple hp, le_bot_iff,
    AddSubgroup.zmultiples_eq_bot]
  intro h
  simpa using congrFun h 0

/-- For $`p \ne 0`, the triple {lean}`twoHandleTriple p` is weakly admissible, since it has no
nonzero sum of doubly periodic domains. For $`p = 0` it is not: $`-P_0` is the region $`0`. -/
theorem weaklyAdmissible_twoHandleTriple (hp : p ≠ 0) : (twoHandleTriple p).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, doublyPeriodicDomains_twoHandleTriple hp]
  exact fun P hP _ => AddSubgroup.mem_bot.mp hP

/-- The triple {lean}`twoHandleTriple p` is strongly admissible at every triangle domain, since it
has no nonzero sum of doubly periodic domains. -/
theorem stronglyAdmissible_twoHandleTriple (χ : Fin (p + 2) → ℤ)
    (x : (twoHandleTriple p).alphaBeta.Generator) (w : (twoHandleTriple p).alphaGamma.Generator)
    (E : Fin (p + 2) → ℤ) : (twoHandleTriple p).StronglyAdmissible χ x w E := by
  -- A generator `w_i` of `(α, γ)` exists only for `p ≠ 0`.
  obtain ⟨i, rfl⟩ := (twoHandleGenerator_bijective p).2 w
  rw [stronglyAdmissible_iff, doublyPeriodicDomains_twoHandleTriple i.pos.ne']
  exact fun P hP hP₀ => absurd (AddSubgroup.mem_bot.mp hP) hP₀

end Admissibility

section MinusDomains

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  {i : Fin p} {D D' : Fin (p + 2) → ℤ}

variable (i) in
/-- The triangle domain of {lean}`twoHandleTriple p` with corners $`x`, $`y`, $`w_i` and Maslov
index zero with $`D(1) - D(0) = \sigma`:
$`D_{\sigma}(t) = p \sigma (\sigma + 1) / 2 - \sigma (i + 1) + \sigma t + \max(0, t - i - 1)`. It is
nonnegative, and these domains, for $`\sigma \in \mathbb{Z}`, are exactly the domains counted by the
minus triangle map from $`x` and $`y` to $`w_i`
({forward}`TauCeti.HeegaardTripleRegionSystem.minusTriangleDomains_twoHandleTriple`). -/
def twoHandleTriangleDomain (σ : ℤ) : Fin (p + 2) → ℤ :=
  fun t => p * (σ * (σ + 1) / 2) - σ * (i + 1) + σ * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)

theorem twoHandleTriangleDomain_apply (σ : ℤ) (t : Fin (p + 2)) :
    twoHandleTriangleDomain i σ t =
      p * (σ * (σ + 1) / 2) - σ * (i + 1) + σ * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1) :=
  (rfl)

@[simp]
theorem twoHandleTriangleDomain_apply_zero (σ : ℤ) :
    twoHandleTriangleDomain i σ 0 = p * (σ * (σ + 1) / 2) - σ * (i + 1) := by
  simp only [twoHandleTriangleDomain_apply, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
  omega

/-- The basepoint multiplicity $`n_z(D_{\sigma}) = D_{\sigma}(1)` of $`D_{\sigma}`:
$`2 n_z(D_{\sigma}) = \sigma (p \sigma + p - 2 i)`.
In terms of $`k = 2 p \sigma + p - 2 i`, this is $`8 p n_z(D_{\sigma}) = k^2 - (p - 2 i)^2`. -/
theorem two_mul_twoHandleTriangleDomain_apply_one (σ : ℤ) :
    2 * twoHandleTriangleDomain i σ 1 = σ * (p * σ + p - 2 * i) := by
  have h := Int.two_mul_mul_add_one_ediv_two σ
  rw [twoHandleTriangleDomain_apply, Fin.val_one,
    show max 0 (((1 : ℕ) : ℤ) - i - 1) = 0 by omega]
  linear_combination (p : ℤ) * h

/-- The difference $`D_{\sigma}(1) - D_{\sigma}(0)` is {lean}`σ`. -/
theorem twoHandleTriangleDomain_apply_one_sub_apply_zero (σ : ℤ) :
    twoHandleTriangleDomain i σ 1 - twoHandleTriangleDomain i σ 0 = σ := by
  rw [twoHandleTriangleDomain_apply, twoHandleTriangleDomain_apply_zero, Fin.val_one,
    show max 0 (((1 : ℕ) : ℤ) - i - 1) = 0 by omega]
  ring

theorem twoHandleTriangleDomain_injective : Function.Injective (twoHandleTriangleDomain i) :=
  fun σ τ h => by
    rw [← twoHandleTriangleDomain_apply_one_sub_apply_zero (i := i) σ, h,
      twoHandleTriangleDomain_apply_one_sub_apply_zero]

/-- The domain $`D_0` is $`T_i(t) = \max(0, t - i - 1)`. -/
theorem twoHandleTriangleDomain_zero :
    twoHandleTriangleDomain i 0 = fun t : Fin (p + 2) => max 0 ((t : ℕ) - (i : ℤ) - 1) := by
  funext t
  simp [twoHandleTriangleDomain_apply]

/-- For $`i = 0`, the domain $`D_{-1}` is the region $`0`. -/
theorem twoHandleTriangleDomain_neg_one (hi : (i : ℕ) = 0) :
    twoHandleTriangleDomain i (-1) = Pi.single 0 1 := by
  funext t
  rw [twoHandleTriangleDomain_apply, hi]
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp
  · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero t), Fin.val_succ]
    norm_num

/-- The domain $`D_{\sigma}` is a triangle domain with corners {lean}`x`, {lean}`y`, $`w_i`. -/
theorem isTriangleDomain_twoHandleTriangleDomain (σ : ℤ) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i)
      (twoHandleTriangleDomain i σ) := by
  rw [isTriangleDomain_twoHandleTriple_iff, twoHandleTriangleDomain_apply_one_sub_apply_zero,
    twoHandleTriangleDomain_apply_zero]
  intro t
  rw [twoHandleTriangleDomain_apply]

/-- The domain $`D_{\sigma}` has Maslov index zero. -/
theorem maslovIndex_twoHandleTriangleDomain (σ : ℤ) :
    (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) (twoHandleTriangleDomain i σ) =
      0 := by
  have h := Int.two_mul_mul_add_one_ediv_two σ
  have h' : 2 * ((σ * (σ + 1) / 2 : ℤ) : ℚ) = σ * (σ + 1) := by exact_mod_cast h
  -- The `(β, γ)` intersection data of `twoHandleTriple p` is `torusIntersection` by definition;
  -- its generator at the one intersection point serves as the corner `y`.
  let y : (twoHandleTriple p).betaGamma.Generator := torusIntersection.generatorOf 1
    (fun _ => ()) (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  have hσ : ((twoHandleTriangleDomain i σ 1 : ℤ) : ℚ) - twoHandleTriangleDomain i σ 0 = σ := by
    exact_mod_cast twoHandleTriangleDomain_apply_one_sub_apply_zero σ
  rw [maslovIndex_twoHandleTriple (isTriangleDomain_twoHandleTriangleDomain (y := y) σ), hσ,
    twoHandleTriangleDomain_apply_zero]
  push_cast
  linear_combination (p : ℚ) * h'

/-- The domain $`D_{\sigma}` is nonnegative. -/
theorem twoHandleTriangleDomain_nonneg (σ : ℤ) : 0 ≤ twoHandleTriangleDomain i σ := by
  intro t
  have h := Int.two_mul_mul_add_one_ediv_two σ
  have ht := t.isLt
  have hi := i.isLt
  rw [Pi.zero_apply, twoHandleTriangleDomain_apply]
  set h₂ := σ * (σ + 1) / 2
  set τ : ℤ := ((t : ℕ) : ℤ)
  set ι : ℤ := ((i : ℕ) : ℤ)
  have : τ ≤ p + 1 := by omega
  have : ι + 1 ≤ p := by omega
  have : 0 ≤ τ := by omega
  have : 0 ≤ ι := by omega
  -- `σ (σ + 1)` is nonnegative for every integer `σ`, and so is `σ (σ - 1)`.
  have hσσ : 0 ≤ σ * (σ + 1) := by
    rcases le_or_gt 0 σ with hσ | hσ
    · positivity
    · nlinarith
  rcases le_or_gt 0 σ with hσ | hσ
  · rcases le_total τ (ι + 1) with htι | htι
    · rw [max_eq_left (by omega)]
      nlinarith [mul_nonneg hσ (show 0 ≤ (p : ℤ) - ι - 1 + τ by omega),
        mul_nonneg (show (0 : ℤ) ≤ p by omega) (show 0 ≤ σ * (σ - 1) by nlinarith)]
    · rw [max_eq_right (by omega)]
      nlinarith [mul_nonneg hσ (show 0 ≤ τ - ι - 1 by omega),
        mul_nonneg (show (0 : ℤ) ≤ p by omega) hσσ]
  · rcases le_total τ (ι + 1) with htι | htι
    · rw [max_eq_left (by omega)]
      nlinarith [mul_nonneg (show 0 ≤ -σ by omega) (show 0 ≤ ι + 1 - τ by omega),
        mul_nonneg (show (0 : ℤ) ≤ p by omega) hσσ]
    · rw [max_eq_right (by omega)]
      -- Twice the multiplicity is `(σ + 1) (p σ + 2 (t - i - 1))`, a product of two nonpositive
      -- factors since `t - i - 1 ≤ p`.
      rcases eq_or_lt_of_le (show σ ≤ -1 by omega) with hσ₁ | hσ₁
      · subst hσ₁
        have h₀ : h₂ = 0 := by simp [h₂]
        rw [h₀]
        linarith
      · nlinarith [mul_nonneg (show 0 ≤ -(σ + 1) by omega)
          (show 0 ≤ -((p : ℤ) * σ + 2 * (τ - ι - 1)) by nlinarith)]

/-- *The triangle domains of Maslov index zero.* A triangle domain {lean}`D` with corners {lean}`x`,
{lean}`y`, $`w_i` of Maslov index zero is $`D_{\sigma}` for $`\sigma = D(1) - D(0)`. -/
theorem eq_twoHandleTriangleDomain_of_maslovIndex_eq_zero
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D)
    (hμ : (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D = 0) :
    D = twoHandleTriangleDomain i (D 1 - D 0) := by
  have h := Int.two_mul_mul_add_one_ediv_two (D 1 - D 0)
  rw [maslovIndex_twoHandleTriple hD] at hμ
  have hμ' : 2 * D 0 = p * (D 1 - D 0) ^ 2 - (2 * i + 2 - p) * (D 1 - D 0) := by
    have : (2 * D 0 : ℚ) = p * (D 1 - D 0) ^ 2 - (2 * i + 2 - p) * (D 1 - D 0) := by
      linear_combination hμ
    exact_mod_cast this
  have h₀ : D 0 = p * ((D 1 - D 0) * (D 1 - D 0 + 1) / 2) - (D 1 - D 0) * (i + 1) :=
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination hμ' - (p : ℤ) * h)
  funext t
  rw [(isTriangleDomain_twoHandleTriple_iff x y i D).mp hD t, twoHandleTriangleDomain_apply, ← h₀]

variable (x y i) in
/-- *The minus triangle domains.* The domains counted by the minus triangle map of
{lean}`twoHandleTriple p` from {lean}`x` and {lean}`y` to $`w_i` are the domains $`D_{\sigma}`,
$`\sigma \in \mathbb{Z}`. -/
theorem minusTriangleDomains_twoHandleTriple :
    (twoHandleTriple p).minusTriangleDomains 1 x y (twoHandleGenerator p i) =
      Set.range (twoHandleTriangleDomain i) := by
  ext D
  rw [mem_minusTriangleDomains_iff]
  constructor
  · rintro ⟨hD, -, hμ⟩
    exact ⟨_, (eq_twoHandleTriangleDomain_of_maslovIndex_eq_zero hD hμ).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨isTriangleDomain_twoHandleTriangleDomain σ, twoHandleTriangleDomain_nonneg σ,
      maslovIndex_twoHandleTriangleDomain σ⟩

variable (x y i) in
/-- The minus triangle map of {lean}`twoHandleTriple p` from {lean}`x` and {lean}`y` to $`w_i`
counts infinitely many domains, although the triple is strongly admissible at each of them
({name}`TauCeti.HeegaardTripleRegionSystem.stronglyAdmissible_twoHandleTriple`): the hypothesis
$`\operatorname{triplyPeriodicDomains}(T) \le \operatorname{doublyPeriodicDomains}(T)` of
{name}`TauCeti.HeegaardTripleRegionSystem.StronglyAdmissible.finite_minusTriangleDomains` cannot be
dropped. -/
theorem infinite_minusTriangleDomains_twoHandleTriple :
    ((twoHandleTriple p).minusTriangleDomains 1 x y (twoHandleGenerator p i)).Infinite := by
  rw [minusTriangleDomains_twoHandleTriple]
  exact Set.infinite_range_of_injective twoHandleTriangleDomain_injective

variable (x y i) in
/-- *Finiteness at fixed Maslov index and basepoint multiplicity.* For each value {lean}`m` of the
Maslov index and each value {lean}`k` of the basepoint multiplicity, {lean}`twoHandleTriple p` has
only finitely many triangle domains with corners {lean}`x`, {lean}`y`, $`w_i`, nonnegative or not:
such a domain is determined by $`\sigma = D(1) - D(0)`, which is a root of
$`p \sigma^2 + (p - 2 i) \sigma + m - 2 k`. -/
theorem finite_setOf_isTriangleDomain_twoHandleTriple (m : ℚ) (k : ℤ) :
    {D : Fin (p + 2) → ℤ | (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ∧
      (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D = m ∧ D 1 = k}.Finite := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast i.pos.ne'
  set f : ℚ[X] := C (p : ℚ) * X ^ 2 + C ((p : ℚ) - 2 * i) * X + C (m - 2 * k)
  have hf : f ≠ 0 := fun h => hp <| by
    simpa [f, coeff_X, coeff_C] using congrArg (fun q : ℚ[X] => q.coeff 2) h
  have hR : {σ : ℤ | f.IsRoot σ}.Finite :=
    (finite_setOfPred_isRoot hf).preimage Int.cast_injective.injOn
  refine (hR.image fun σ (t : Fin (p + 2)) =>
    k - σ + σ * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)).subset ?_
  rintro D ⟨hD, hμ, hk⟩
  refine ⟨D 1 - D 0, ?_, funext fun t => ?_⟩
  · rw [maslovIndex_twoHandleTriple hD] at hμ
    have hk' : (D 1 : ℚ) = k := by exact_mod_cast hk
    simp only [Set.mem_ofPred_eq, IsRoot.def, f, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    linear_combination -hμ + 2 * hk'
  · rw [(isTriangleDomain_twoHandleTriple_iff x y i D).mp hD t, hk]
    ring

/-- *The spin^c classes of triangle domains.* Two triangle domains of {lean}`twoHandleTriple p` with
corners {lean}`x`, {lean}`y`, $`w_i` differ by a sum of doubly periodic domains and copies of the
whole surface exactly when they have the same $`\sigma = D(1) - D(0)`. So the classes of triangle
domains, which on the geometric triple are the spin^c structures of the two-handle cobordism, are
indexed by $`\sigma`, or by $`k = 2 p \sigma + p - 2 i`, and each contains exactly one domain
counted by the minus triangle map, $`D_{\sigma}`
({name}`TauCeti.HeegaardTripleRegionSystem.minusTriangleDomains_twoHandleTriple`). -/
theorem sub_mem_doublyPeriodicDomains_sup_zmultiples_one_twoHandleTriple_iff
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D)
    (hD' : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D') :
    D' - D ∈ (twoHandleTriple p).doublyPeriodicDomains ⊔ AddSubgroup.zmultiples 1 ↔
      D' 1 - D' 0 = D 1 - D 0 := by
  rw [doublyPeriodicDomains_twoHandleTriple i.pos.ne', bot_sup_eq, AddSubgroup.mem_zmultiples_iff]
  have h := (isTriangleDomain_twoHandleTriple_iff x y i D).mp hD
  have h' := (isTriangleDomain_twoHandleTriple_iff x y i D').mp hD'
  constructor
  · rintro ⟨c, hc⟩
    have h₀ := congrFun hc 0
    have h₁ := congrFun hc 1
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at h₀ h₁
    linarith
  · intro hσ
    refine ⟨D' 0 - D 0, funext fun t => ?_⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply]
    rw [h t, h' t, hσ]
    ring

end MinusDomains

section HatMap

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  {i : Fin p} {D : Fin (p + 2) → ℤ}

/-- *The hat triangle domains.* The domains counted by the hat triangle map of
{lean}`twoHandleTriple p` from {lean}`x` and {lean}`y` to $`w_i` are $`D_0 = T_i`,
$`T_i(t) = \max(0, t - i - 1)`
({name}`TauCeti.HeegaardTripleRegionSystem.twoHandleTriangleDomain_zero`), and for $`i = 0` also
$`D_{-1}`, the region $`0`
({name}`TauCeti.HeegaardTripleRegionSystem.twoHandleTriangleDomain_neg_one`). -/
theorem mem_hatTriangleDomains_twoHandleTriple_iff :
    D ∈ (twoHandleTriple p).hatTriangleDomains 1 x y (twoHandleGenerator p i) ↔
      D = twoHandleTriangleDomain i 0 ∨
        ((i : ℕ) = 0 ∧ D = twoHandleTriangleDomain i (-1)) := by
  simp only [mem_hatTriangleDomains_iff, twoHandleTriple_basepoint, forall_const]
  have key : D = twoHandleTriangleDomain i 0 ∨
        ((i : ℕ) = 0 ∧ D = twoHandleTriangleDomain i (-1)) ↔
      D = (fun t : Fin (p + 2) => max 0 ((t : ℕ) - (i : ℤ) - 1)) ∨
        ((i : ℕ) = 0 ∧ D = Pi.single 0 1) := by
    rw [twoHandleTriangleDomain_zero]
    exact or_congr_right (and_congr_right fun hi => by rw [twoHandleTriangleDomain_neg_one hi])
  rw [key]
  constructor
  · rintro ⟨hD, h₁, hD₀, -⟩
    exact (isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i h₁).mp ⟨hD, hD₀⟩
  · intro h
    have h₁ : D 1 = 0 := by
      rcases h with rfl | ⟨-, rfl⟩
      · simp
      · simp [Fin.zero_lt_one.ne']
    obtain ⟨hD, hD₀⟩ := (isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i h₁).mpr h
    exact ⟨hD, h₁, hD₀, maslovIndex_twoHandleTriple_eq_zero hD hD₀ h₁⟩

variable (x y i) in
/-- *The hat triangle coefficients.* The coefficient of $`w_i` in the image of $`x \otimes y` under
the hat triangle map of {lean}`twoHandleTriple p` is $`1`, except for $`i = 0`, where the two
counted domains cancel: $`T_0` and the region $`0`, whose classes have $`k = p` and $`k = -p`. -/
theorem hatTriangleCoefficient_twoHandleTriple :
    (twoHandleTriple p).hatTriangleCoefficient 1 x y (twoHandleGenerator p i) =
      if (i : ℕ) = 0 then 0 else 1 := by
  rw [hatTriangleCoefficient_def]
  split_ifs with hi
  · have hset : (twoHandleTriple p).hatTriangleDomains 1 x y (twoHandleGenerator p i) =
        {twoHandleTriangleDomain i 0, twoHandleTriangleDomain i (-1)} := by
      ext D
      rw [mem_hatTriangleDomains_twoHandleTriple_iff]
      simp [hi]
    rw [hset, Set.ncard_pair (twoHandleTriangleDomain_injective.ne (by norm_num))]
    exact ZMod.natCast_self 2
  · have hset : (twoHandleTriple p).hatTriangleDomains 1 x y (twoHandleGenerator p i) =
        {twoHandleTriangleDomain i 0} := by
      ext D
      rw [mem_hatTriangleDomains_twoHandleTriple_iff]
      simp [hi]
    rw [hset, Set.ncard_singleton, Nat.cast_one]

variable (x y) in
/-- *The hat triangle map of the two-handle triple.* It sends $`x \otimes y` to
$`w_1 + \cdots + w_{p-1}`. In particular it vanishes for $`p = 1`, the blow-up. -/
theorem hatTriangleMap_twoHandleTriple_single_single (a b : ZMod 2) :
    (twoHandleTriple p).hatTriangleMap 1 (Finsupp.single x a) (Finsupp.single y b) =
      ∑ i ∈ univ.filter fun i : Fin p => (i : ℕ) ≠ 0,
        Finsupp.single (twoHandleGenerator p i) (a * b) := by
  ext w
  obtain ⟨i, rfl⟩ := (twoHandleGenerator_bijective p).2 w
  rw [hatTriangleMap_single_single_apply, hatTriangleCoefficient_twoHandleTriple]
  by_cases hi : (i : ℕ) = 0 <;>
    simp [hi, Finsupp.single_apply, (twoHandleGenerator_bijective p).1.eq_iff]

end HatMap

end HeegaardTripleRegionSystem

end TauCeti
