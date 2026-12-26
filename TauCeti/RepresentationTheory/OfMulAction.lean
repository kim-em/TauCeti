/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Commuting permutation representations and invariants of permutation representations

If monoids $`G` and $`H` act on a type $`X` and the two actions commute, then the permutation
representations {name}`Representation.ofMulAction` for $`k`, $`G`, $`X` and
{name}`Representation.ofMulAction` for $`k`, $`H`, $`X` on the free $`k`-module $`k[X]` commute with
each other. For the left and right multiplication actions of a group $`G`, that is, commuting
actions of $`G` and $`G^{mop}`, this makes $`k[X]` a $`k[G]`-bimodule. On $`k[G]` itself, the left
regular representation {name}`Representation.ofMulAction` for $`k`, $`G`, $`G` is left
multiplication by the monomials {forward_lean (ns := MonoidAlgebra)}`single g 1`. Its equivariant
endomorphism corresponding to $`x : k[G]` under {name}`Rep.leftRegularHomEquiv` is right
multiplication by $`x`, and the morphism {name}`Rep.leftRegularHom` of $`A` and $`x` from $`k[G]` to
a representation $`A` is $`a \mapsto a \cdot x`.

When $`G` and $`H` are groups, $`G` permutes the $`H`-orbits, and the orbit sums of $`k[X]` along
the $`H`-orbits are equivariant: the sum of the coefficients of $`g \cdot v` along the $`H`-orbit of
$`g \cdot x` is the sum of the coefficients of $`v` along the $`H`-orbit of $`x`. Hence if $`g`
fixes $`\sum_{i \in s} h(i) \cdot v` for a family $`h : \iota \to H` and $`\#s` is cancellable in
$`k`, then the $`H`-orbit sums of $`v` are invariant under $`g`. The orbit sums of $`v` are the
finitely supported function obtained from the coefficients {name}`MonoidAlgebra.coeff` of $`v` by
{name}`Finsupp.mapDomain` along {name}`Quotient.mk` of {name}`MulAction.orbitRel` for $`H` and $`X`
on the orbit space.

For a finite group $`G`, the coefficient of the norm $`\sum_g g \cdot v` at $`x` is
$`\sum_g v(g \cdot x)`. In particular the norm of the basis vector at $`x` has coefficient $`|G_x|`
at $`x` and vanishes off the orbit of $`x`, while a vector fixed by $`G` has constant coefficients
along each orbit, so it is determined by its coefficients at a set of orbit representatives. These
are the inputs of the computation of the low-degree Tate cohomology of $`k[X]`.

Over a commutative ring $`k`, the invariants of $`k[X]` under a group $`I` acting on a set $`X` are
free on the finite orbits, with the orbit sums as basis: an invariant vector has coefficients
constant along orbits, so it vanishes on the infinite ones. When $`X` is finite this basis is
indexed by the orbit space {name}`MulAction.orbitRel.Quotient` of $`I` and $`X`. If $`I`
is a normal subgroup of a group $`D` acting on $`X`, then $`D / I` permutes the $`I`-orbits, and the
orbit sums identify the permutation representation of $`D / I` on the free module on the $`I`-orbits
with the representation of $`D / I` on the $`I`-invariants of $`k[X]` (Mathlib's
{name}`Representation.quotientToInvariants`). In arithmetic applications $`D` and $`I` are a
decomposition group and its inertia subgroup, acting on the cosets of a subgroup of a finite
Galois group.

## Main results

* {forward}`TauCeti.commute_ofMulAction`: commuting actions on $`X` give commuting permutation
  representations on $`k[X]`.
* {forward}`Representation.linHom_ofMulAction_apply_single`: the action on the linear maps out of
  $`k[X]`, evaluated at a basis vector.
* {forward}`Representation.ofMulAction_comp_subtype`: restricting a permutation representation to a
  subgroup gives the permutation representation of the subgroup.
* {forward}`Representation.IntertwiningMap.coeff_ofMulAction_single_smul`: the matrix entries of an
  intertwining map between permutation representations are invariant under the diagonal action.
* {forward}`MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single`: on $`k[X]`, $`a \in k[G]` sends
  $`r [x]` to $`\sum_g r a(g) [g \cdot x]`.
* {forward}`TauCeti.single_mul_eq_smul_ofMulAction`: on $`k[G]`, left multiplication by a monomial
  {name}`MonoidAlgebra.single` of $`g` and $`c` is $`c` times the left regular action of $`g`.
* {forward}`Representation.leftRegular_apply_eq_single_mul`: the left regular action of $`g` is left
  multiplication by {forward_lean (ns := MonoidAlgebra)}`single g 1`.
* {forward}`Representation.IntertwiningMap.apply_eq_mul_apply_single_one`: an endomorphism of the
  left regular representation, as an intertwining map, is right multiplication by its value at $`1`.
* {forward}`Rep.leftRegularHomEquiv_symm_apply`: equivariant endomorphisms of the left regular
  representation are right multiplications.
* {forward}`Rep.leftRegularHom_hom_apply`: the morphism {name}`Rep.leftRegularHom` of $`A` and $`x`
  out of the left regular representation sends $`a : k[G]` to $`a \cdot x`.
* {forward}`TauCeti.mapDomain_orbitRel_mk_coeff_ofMulAction`: the orbit sums of $`k[X]` are
  invariant under the permutation representation.
* {forward}`TauCeti.mapDomain_orbitRel_mk_coeff_ofMulAction_smul`: for commuting actions of $`G` and
  $`H`, the $`H`-orbit sums of $`g \cdot v` at $`g \cdot x` are those of $`v` at $`x`.
* {forward}`TauCeti.mapDomain_orbitRel_mk_coeff_smul_of_ofMulAction_sum`: if $`g` fixes
  $`\sum_{i \in s} h(i) \cdot v` and $`\#s` is cancellable, the $`H`-orbit sums of $`v` are
  $`g`-invariant.
* {forward}`TauCeti.coeff_smul_of_forall_ofMulAction_eq`: a fixed vector of $`k[X]` has the same
  coefficient at every point of an orbit.
* {forward}`TauCeti.eq_of_coeff_out_eq_of_forall_ofMulAction_eq`: two fixed vectors of $`k[X]`
  agreeing at the chosen representative of every orbit are equal.
* {forward}`TauCeti.coeff_norm_ofMulAction`: the coefficients of the norm of a vector of $`k[X]`.
* {forward}`TauCeti.coeff_norm_ofMulAction_single_self`,
  {forward}`TauCeti.coeff_norm_ofMulAction_single_of_notMem_orbit`: the norm of the basis vector at
  $`x` has coefficient $`|G_x|` at $`x` and vanishes off the orbit of $`x`.
* {forward}`TauCeti.mem_invariants_ofMulAction_iff`: a vector of $`k[X]` is invariant exactly when
  its coefficients are constant along orbits.
* {forward}`TauCeti.coeff_eq_zero_of_mem_invariants_of_infinite`: an invariant vector of $`k[X]`
  vanishes on the infinite orbits.
* {forward}`TauCeti.invariantFiniteOrbitSumBasis`: the orbit-sum basis of the invariants of $`k[X]`,
  indexed by the finite orbits.
* {forward}`TauCeti.coeff_invariantFiniteOrbitSumBasis`,
  {forward}`TauCeti.invariantFiniteOrbitSumBasis_mk_eq_sum`: the basis vector at a finite orbit is
  the indicator of the orbit, the sum of the basis vectors at its points.
* {forward}`TauCeti.invariantOrbitSumBasis`: for finite $`X`, the orbit-sum basis indexed by the
  orbit space.
* {forward}`TauCeti.coeff_invariantOrbitSumBasis`,
  {forward}`TauCeti.invariantOrbitSumBasis_mk_eq_sum`: the basis vector at an orbit is the indicator
  of the orbit, the sum of the basis vectors at its points.
* {forward}`TauCeti.ofMulAction_invariantOrbitSumBasis_mk`: an element normalizing $`I` sends the
  sum over the $`I`-orbit of $`x` to the sum over the $`I`-orbit of its translate of $`x`.
* {forward}`TauCeti.orbitSumEquiv`: for a normal subgroup $`I`, the permutation representation of
  $`D / I` on the $`I`-orbits is equivalent to the representation of $`D / I` on the
  $`I`-invariants.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_, J. Reine Angew.
  Math. *762* (2020), 105–122, arXiv:1711.00327. The right coset sums $`\langle\xi, K\rangle` of §3
  Theorem 2(a) are the orbit sums for the right action of $`\operatorname{PSL}(2, \mathbb{Z})` on
  the integral matrices of positive determinant, which commutes with the left action.
-/

public section

/-- The action of {lean}`g` on a linear map $`F : k[X] \to V`, evaluated at a basis vector: the
value at $`[x]` is $`g \cdot F [g^{-1} \cdot x]`. -/
theorem Representation.linHom_ofMulAction_apply_single {k G X V : Type*} [CommSemiring k] [Group G]
    [MulAction G X] [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (g : G)
    (F : MonoidAlgebra k X →ₗ[k] V) (x : X) :
    (Representation.ofMulAction k G X).linHom ρ g F (MonoidAlgebra.single x 1) =
      ρ g (F (MonoidAlgebra.single (g⁻¹ • x) 1)) := by
  simp [Representation.linHom_apply, Representation.ofMulAction_single]

namespace TauCeti

open Representation

variable {k G H X : Type*} [Semiring k] [Monoid G] [Monoid H] [MulAction G X] [MulAction H X]

/-- If the actions of {lean}`G` and {lean}`H` on {lean}`X` commute, then so do the permutation
representations of {lean}`G` and {lean}`H` on $`k[X]`. -/
theorem commute_ofMulAction [SMulCommClass G H X] (g : G) (h : H) :
    Commute (ofMulAction k G X g) (ofMulAction k H X h) := by
  ext
  simp [smul_comm g h]

/-- On the monoid algebra $`k[G]`, left multiplication by the monomial {name}`MonoidAlgebra.single`
of $`g` and $`c` is {lean}`c` times the left regular representation of {lean}`g`. -/
theorem single_mul_eq_smul_ofMulAction (g : G) (c : k) (a : MonoidAlgebra k G) :
    MonoidAlgebra.single g c * a = c • ofMulAction k G G g a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, ha, hb, map_add, smul_add]
  | single g' c' => simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]

/-- A monoid element acts on the regular representation by left multiplication with the
corresponding basis element: the case $`c = 1` of {name}`TauCeti.single_mul_eq_smul_ofMulAction`,
oriented to rewrite the action. -/
theorem _root_.Representation.leftRegular_apply_eq_single_mul (g : G) (x : MonoidAlgebra k G) :
    leftRegular k G g x = MonoidAlgebra.single g 1 * x := by
  rw [single_mul_eq_smul_ofMulAction, one_smul]

/-- *An endomorphism of the regular representation is right multiplication* by its value at $`1`:
the intertwining-map form, over any semiring, of {forward}`Rep.leftRegularHomEquiv_symm_apply`. -/
theorem _root_.Representation.IntertwiningMap.apply_eq_mul_apply_single_one
    (f : (leftRegular k G).IntertwiningMap (leftRegular k G)) (x : MonoidAlgebra k G) :
    f x = x * f (MonoidAlgebra.single 1 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul]
  | add x y hx hy => rw [map_add, hx, hy, add_mul]
  | single g c =>
    have hg : MonoidAlgebra.single g c = c • leftRegular k G g (MonoidAlgebra.single 1 1) := by
      simp [leftRegular_apply_eq_single_mul]
    conv_lhs => rw [hg, map_smul, f.isIntertwining, leftRegular_apply_eq_single_mul]
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single', mul_one]

/-- The permutation representation of a subgroup {lean}`H` on $`k[X]` is the restriction of that of
{lean}`G`. -/
theorem _root_.Representation.ofMulAction_subgroup {G : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (h : H) : ofMulAction k H X h = ofMulAction k G X h := by
  ext
  simp [Subgroup.smul_def]

/-- Restricting the permutation representation of a group {lean}`G` on $`k[X]` to a subgroup
{lean}`S` gives the permutation representation of {lean}`S` on $`k[X]`. -/
@[simp]
theorem _root_.Representation.ofMulAction_comp_subtype {G : Type*} [Group G] [MulAction G X]
    (S : Subgroup G) : (ofMulAction k G X).comp S.subtype = ofMulAction k S X :=
  MonoidHom.ext fun s ↦ (ofMulAction_subgroup S s).symm

/-- The matrix entries $`(t, s) \mapsto \varphi(s)(t)` of an intertwining map
$`\varphi : k[X] \to k[Y]` between permutation representations are invariant under the diagonal
action of {lean}`G` on $`X \times Y`. -/
theorem _root_.Representation.IntertwiningMap.coeff_ofMulAction_single_smul {G Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y]
    (φ : (ofMulAction k G X).IntertwiningMap (ofMulAction k G Y)) (g : G) (s : X) (t : Y) :
    (φ (MonoidAlgebra.single (g • s) 1)).coeff (g • t) =
      (φ (MonoidAlgebra.single s 1)).coeff t := by
  rw [← ofMulAction_single, φ.isIntertwining, coeff_ofMulAction, inv_smul_smul]

section AsAlgebraHom

variable {k G : Type*} [CommSemiring k] [Monoid G] [MulAction G X]

/-- On the permutation representation of {lean}`G` on $`k[X]`, $`a = \sum_g a(g) g \in k[G]` sends
$`r [x]` to $`\sum_g r a(g) [g \cdot x]`. -/
theorem _root_.MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single (a : MonoidAlgebra k G)
    (x : X) (r : k) :
    ((ofMulAction k G X).asAlgebraHom a (MonoidAlgebra.single x r)).coeff =
      r • Finsupp.mapDomain (· • x) a.coeff := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
  | single g c =>
    simp [asAlgebraHom_single, Finsupp.mapDomain_single, ofMulAction_single,
      MonoidAlgebra.smul_single, Finsupp.smul_single, mul_comm]

end AsAlgebraHom

section LeftRegular

open scoped _root_.MonoidAlgebra

variable {k G : Type*} [CommRing k] [Monoid G]

/-- The endomorphism of the left regular representation $`k[G]` corresponding to {lean}`x`
under {name}`Rep.leftRegularHomEquiv` is right multiplication by {lean}`x`. -/
@[simp↓]
theorem _root_.Rep.leftRegularHomEquiv_symm_apply (x a : k[G]) :
    ((Rep.leftRegularHomEquiv (Rep.leftRegular k G)).symm x).hom a = a * x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Rep.leftRegularHomEquiv_symm_single,
      TauCeti.single_mul_eq_smul_ofMulAction, one_smul]
  | add a b ha hb => rw [map_add, ha, hb, add_mul]
  | smul c a ha => rw [map_smul, ha, smul_mul_assoc]

/-- The morphism {lean}`Rep.leftRegularHom A x : k[G] ⟶ A` sends {lean}`a` to $`a \cdot x`, where
$`k[G]` acts on {lean}`A` through {name}`Representation.asAlgebraHom`. Not {attr}`@[simp]`:
{name}`Rep.leftRegularHom` is an abbreviation, so {tactic}`simp` unfolds the left-hand side before
this lemma could fire. -/
theorem _root_.Rep.leftRegularHom_hom_apply {A : Rep k G} (x : A) (a : k[G]) :
    (Rep.leftRegularHom A x).hom a = A.ρ.asAlgebraHom a x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, LinearMap.add_apply]
  | single g r =>
    rw [asAlgebraHom_single, LinearMap.smul_apply]
    exact Rep.leftRegularHom_hom_single g x r

end LeftRegular

/-! ### Orbit sums -/

open _root_.MonoidAlgebra _root_.MulAction

/-- The orbit sums from $`k[X]` to the finitely supported functions $`X / G \to k` are invariant
under the permutation representation. -/
@[simp]
theorem mapDomain_orbitRel_mk_coeff_ofMulAction {G : Type*} [Group G] [MulAction G X] (g : G)
    (v : k[X]) :
    (ofMulAction k G X g v).coeff.mapDomain (Quotient.mk (orbitRel G X)) =
      v.coeff.mapDomain (Quotient.mk (orbitRel G X)) := by
  induction v using induction_linear with
  | zero => simp
  | add v w hv hw => simp [Finsupp.mapDomain_add, hv, hw]
  | single y r => simp [Quotient.sound (s := orbitRel G X) (mem_orbit y g)]

section Commuting

variable {G H : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X] [SMulCommClass G H X]

open scoped Finset

/-- *Equivariance of orbit sums.* If the actions of {lean}`G` and {lean}`H` on {lean}`X` commute,
then the sum of the coefficients of $`g \cdot v` along the {lean}`H`-orbit of $`g \cdot x` is the
sum of the coefficients of {lean}`v` along the {lean}`H`-orbit of {lean}`x`. -/
@[simp]
theorem mapDomain_orbitRel_mk_coeff_ofMulAction_smul (g : G) (v : k[X]) (x : X) :
    (ofMulAction k G X g v).coeff.mapDomain (Quotient.mk (orbitRel H X)) ⟦g • x⟧ =
      v.coeff.mapDomain (Quotient.mk (orbitRel H X)) ⟦x⟧ := by
  classical
  -- `g` maps distinct `H`-orbits to distinct `H`-orbits
  have hmk (y : X) : Quotient.mk (orbitRel H X) (g • x) = Quotient.mk _ (g • y) ↔
      Quotient.mk (orbitRel H X) x = Quotient.mk _ y := by
    simp [Quotient.eq, orbitRel_apply, mem_orbit_iff, ← smul_comm g]
  induction v using induction_linear with
  | zero => simp
  | add v w hv hw => simp [Finsupp.mapDomain_add, hv, hw]
  | single y r => simp [Finsupp.single_apply, hmk]

/-- If the actions of {lean}`G` and {lean}`H` on {lean}`X` commute, $`h : \iota \to H`, {lean}`#s`
is cancellable in {lean}`k` and $`g \cdot w = w` for $`w = \sum_{i \in s} h(i) \cdot v`, then the
{lean}`H`-orbit sums of {lean}`v` are invariant under {lean}`g`: the coefficients of {lean}`v` have
the same sum along the {lean}`H`-orbits of $`g \cdot x` and of {lean}`x`. -/
theorem mapDomain_orbitRel_mk_coeff_smul_of_ofMulAction_sum {ι : Type*} {s : Finset ι} {h : ι → H}
    {g : G} {v : k[X]} (hs : IsSMulRegular k #s)
    (hfix : ofMulAction k G X g (∑ i ∈ s, ofMulAction k H X (h i) v) =
      ∑ i ∈ s, ofMulAction k H X (h i) v) (x : X) :
    v.coeff.mapDomain (Quotient.mk (orbitRel H X)) ⟦g • x⟧ =
      v.coeff.mapDomain (Quotient.mk (orbitRel H X)) ⟦x⟧ := by
  -- the `H`-orbit sums of `∑ i ∈ s, h i • v` are `#s` times those of `v`
  exact hs <| by simpa [hfix, Finsupp.mapDomain_finsetSum] using
    mapDomain_orbitRel_mk_coeff_ofMulAction_smul (H := H) g (∑ i ∈ s, ofMulAction k H X (h i) v) x

end Commuting

/-! ### Norms and invariant vectors -/

section Norm

variable {G : Type*} [Group G] [MulAction G X]

/-- A vector of $`k[X]` fixed by the permutation representation has the same coefficient at every
point of an orbit. -/
theorem coeff_smul_of_forall_ofMulAction_eq {v : k[X]} (hv : ∀ g, ofMulAction k G X g v = v)
    (g : G) (x : X) : v.coeff (g • x) = v.coeff x := by
  conv_rhs => rw [← hv g⁻¹]
  rw [coeff_ofMulAction, inv_inv]

/-- Two vectors of $`k[X]` fixed by the permutation representation are equal as soon as they agree
at the chosen representative of every orbit. -/
theorem eq_of_coeff_out_eq_of_forall_ofMulAction_eq {v w : k[X]}
    (hv : ∀ g, ofMulAction k G X g v = v) (hw : ∀ g, ofMulAction k G X g w = w)
    (h : ∀ ω : MulAction.orbitRel.Quotient G X, v.coeff ω.out = w.coeff ω.out) : v = w := by
  ext x
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk (MulAction.orbitRel G X) x).out :=
    Quotient.mk_out (s := MulAction.orbitRel G X) x
  rw [← coeff_smul_of_forall_ofMulAction_eq hv g, ← coeff_smul_of_forall_ofMulAction_eq hw g, hg,
    h]

variable [Fintype G]

/-- The coefficient of the norm $`\sum_g g \cdot v` of $`v : k[X]` at {lean}`x` is the sum of the
coefficients of {lean}`v` at the points $`g \cdot x`. -/
@[simp]
theorem coeff_norm_ofMulAction (v : k[X]) (x : X) :
    ((ofMulAction k G X).norm v).coeff x = ∑ g : G, v.coeff (g • x) := by
  simp only [Representation.norm, LinearMap.sum_apply, coeff_sum, sum_apply,
    coeff_ofMulAction]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

/-- The norm of {lean}`single x r` has coefficient $`|G_x| \cdot r` at {lean}`x`, where $`G_x` is
the stabilizer of {lean}`x`. -/
theorem coeff_norm_ofMulAction_single_self (x : X) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff x = Nat.card (stabilizer G x) • r := by
  classical
  simp [coeff_single, Finsupp.single_apply, Finset.sum_ite, Nat.card_eq_fintype_card,
    Fintype.card_subtype, eq_comm]

/-- The norm of {lean}`single x r` vanishes off the orbit of {lean}`x`. -/
theorem coeff_norm_ofMulAction_single_of_notMem_orbit {x y : X} (h : y ∉ orbit G x) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff y = 0 := by
  classical
  simp_all [coeff_single, mem_orbit_iff, ← inv_smul_eq_iff]

end Norm

/-! ### The orbit-sum basis of the invariants -/

section OrbitSumBasis

variable {k I X : Type*} [CommRing k] [Group I] [MulAction I X]

/-- A vector of $`k[X]` is invariant under the permutation representation exactly when its
coefficients are constant along the orbits. -/
theorem mem_invariants_ofMulAction_iff {v : k[X]} :
    v ∈ (ofMulAction k I X).invariants ↔ ∀ (g : I) (x : X), v.coeff (g • x) = v.coeff x := by
  refine ⟨fun hv ↦ coeff_smul_of_forall_ofMulAction_eq hv, fun hv g ↦ ?_⟩
  ext x
  rw [coeff_ofMulAction, hv]

/-- An invariant vector of $`k[X]` vanishes on every infinite orbit: its coefficients are constant
along orbits and finitely supported. -/
theorem coeff_eq_zero_of_mem_invariants_of_infinite {v : k[X]}
    (hv : v ∈ (ofMulAction k I X).invariants) {x : X} (hx : (orbit I x).Infinite) :
    v.coeff x = 0 := by
  by_contra h
  refine hx (v.coeff.support.finite_toSet.subset ?_)
  rintro _ ⟨g, rfl⟩
  exact Finsupp.mem_support_iff.2 ((coeff_smul_of_forall_ofMulAction_eq hv g x).symm ▸ h)

variable (k I X)

open Classical in
/-- The coefficients of an invariant vector of $`k[X]`, as a finitely supported function on the
finite orbits; the inverse sends such a function to the vector with that coefficient at each point
of the corresponding orbit, and zero on the infinite orbits. -/
private noncomputable def invariantsFiniteOrbitEquiv :
    (ofMulAction k I X).invariants ≃ₗ[k] ({ω : orbitRel.Quotient I X // ω.orbit.Finite} →₀ k) where
  toFun v := Finsupp.subtypeDomain _ <| Finsupp.ofSupportFinite
    (fun ω ↦ Quotient.liftOn' ω (v : k[X]).coeff fun _ _ ⟨g, hg⟩ ↦ by
      rw [← hg]
      exact coeff_smul_of_forall_ofMulAction_eq v.property g _)
    (((v : k[X]).coeff.support.finite_toSet.image (Quotient.mk (orbitRel I X))).subset
      fun ω hω ↦ by
        induction ω using Quotient.inductionOn with
        | h x => exact ⟨x, Finsupp.mem_support_iff.2 hω, rfl⟩)
  map_add' v w := Finsupp.ext fun ⟨ω, _⟩ ↦ by
    induction ω using Quotient.inductionOn with
    | h x => simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
  map_smul' r v := Finsupp.ext fun ⟨ω, _⟩ ↦ by
    induction ω using Quotient.inductionOn with
    | h x => simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
  invFun c := ⟨ofCoeff (Finsupp.ofSupportFinite (fun x ↦ c.extendDomain ⟦x⟧)
      ((c.support.finite_toSet.biUnion fun ω _ ↦ ω.property).subset fun x hx ↦ by
        rw [Function.mem_support, Finsupp.extendDomain_apply] at hx
        split_ifs at hx
        · exact Set.mem_biUnion (Finsupp.mem_support_iff.2 hx) (mem_orbit_self x)
        · exact absurd rfl hx)),
    (mem_invariants_ofMulAction_iff).2 fun g x ↦ by
      simp only [Finsupp.ofSupportFinite_coe]
      exact congrArg _ (Quotient.sound (mem_orbit x g))⟩
  left_inv v := Subtype.ext <| by
    ext x
    simp only [Finsupp.ofSupportFinite_coe, Finsupp.extendDomain_apply]
    split_ifs with h
    · simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
    · exact (coeff_eq_zero_of_mem_invariants_of_infinite v.property h).symm
  right_inv c := Finsupp.ext fun ⟨ω, hω⟩ ↦ by
    induction ω using Quotient.inductionOn with
    | h x =>
      have hx : (orbit I x).Finite := hω
      simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'', hx]

/-- *The orbit-sum basis.* For a group {lean}`I` acting on a set {lean}`X`, the invariants of the
permutation representation $`k[X]` are free on the finite orbits: the basis vector at a finite orbit
$`\omega` is the orbit sum $`\sum_{x \in \omega} x`
({forward}`TauCeti.invariantFiniteOrbitSumBasis_mk_eq_sum`).
-/
noncomputable def invariantFiniteOrbitSumBasis :
    Module.Basis {ω : orbitRel.Quotient I X // ω.orbit.Finite} k (ofMulAction k I X).invariants :=
  .ofRepr (invariantsFiniteOrbitEquiv k I X)

variable {k I X}

/-- The coordinate of an invariant vector at the finite orbit of {lean}`x` is its coefficient at
{lean}`x`. -/
@[simp]
theorem invariantFiniteOrbitSumBasis_repr_mk (v : (ofMulAction k I X).invariants) {x : X}
    (hx : (orbit I x).Finite) :
    (invariantFiniteOrbitSumBasis k I X).repr v ⟨⟦x⟧, hx⟩ = (v : k[X]).coeff x := by
  simp [invariantFiniteOrbitSumBasis, invariantsFiniteOrbitEquiv, Finsupp.ofSupportFinite_coe,
    Quotient.liftOn'_mk'']

/-- The invariant vector with coordinates {lean}`c` in the orbit-sum basis has coefficient
{lean}`c ⟨⟦x⟧, hx⟩` at a point {lean}`x` with finite orbit. -/
theorem coeff_invariantFiniteOrbitSumBasis_repr_symm
    (c : {ω : orbitRel.Quotient I X // ω.orbit.Finite} →₀ k) {x : X} (hx : (orbit I x).Finite) :
    (((invariantFiniteOrbitSumBasis k I X).repr.symm c : _) : k[X]).coeff x = c ⟨⟦x⟧, hx⟩ := by
  rw [← invariantFiniteOrbitSumBasis_repr_mk _ hx, LinearEquiv.apply_symm_apply]

/-- The basis vector at a finite orbit {lean}`ω` is the indicator function of {lean}`ω`. -/
@[simp]
theorem coeff_invariantFiniteOrbitSumBasis (ω : {ω : orbitRel.Quotient I X // ω.orbit.Finite})
    (x : X) :
    (invariantFiniteOrbitSumBasis k I X ω : k[X]).coeff x = ω.val.orbit.indicator 1 x := by
  classical
  by_cases hx : (orbit I x).Finite
  · rw [← Module.Basis.repr_symm_single_one, coeff_invariantFiniteOrbitSumBasis_repr_symm _ hx]
    obtain ⟨ω, hω⟩ := ω
    simp [Set.indicator_apply, Finsupp.single_apply, orbitRel.Quotient.mem_orbit, eq_comm,
      Subtype.ext_iff]
  · rw [coeff_eq_zero_of_mem_invariants_of_infinite (Subtype.property _) hx,
      Set.indicator_of_notMem]
    intro hxω
    rw [orbitRel.Quotient.mem_orbit] at hxω
    exact hx (by simpa [← hxω] using ω.property)

/-- The basis vector at the finite orbit of {lean}`x` is the sum of the basis vectors of $`k[X]` at
the points of the orbit of {lean}`x`. -/
theorem invariantFiniteOrbitSumBasis_mk_eq_sum (x : X) (hx : (orbit I x).Finite)
    [Fintype (orbit I x)] :
    (invariantFiniteOrbitSumBasis k I X ⟨⟦x⟧, hx⟩ : k[X]) =
      ∑ y ∈ (orbit I x).toFinset, single y 1 := by
  classical
  ext y
  simp [coeff_invariantFiniteOrbitSumBasis, Set.indicator_apply, coeff_sum,
    sum_apply, coeff_single, Finsupp.single_apply]

variable (k I X) [Finite X]

/-- *The orbit-sum basis.* For a group {lean}`I` acting on a finite set {lean}`X`, the invariants of
the permutation representation $`k[X]` are free on the orbit space: the basis vector at an orbit
$`\omega` is the orbit sum $`\sum_{x \in \omega} x`
({forward}`TauCeti.invariantOrbitSumBasis_mk_eq_sum`). This is
{name}`TauCeti.invariantFiniteOrbitSumBasis`, every orbit being finite. -/
noncomputable def invariantOrbitSumBasis :
    Module.Basis (orbitRel.Quotient I X) k (ofMulAction k I X).invariants :=
  (invariantFiniteOrbitSumBasis k I X).reindex (Equiv.subtypeUnivEquiv fun _ ↦ Set.toFinite _)

variable {k I X}

/-- The coordinate of an invariant vector at the orbit of {lean}`x` is its coefficient at {lean}`x`.
-/
@[simp]
theorem invariantOrbitSumBasis_repr_mk (v : (ofMulAction k I X).invariants) (x : X) :
    (invariantOrbitSumBasis k I X).repr v ⟦x⟧ = (v : k[X]).coeff x :=
  invariantFiniteOrbitSumBasis_repr_mk v (Set.toFinite _)

/-- The basis vector at an orbit {lean}`ω` is the indicator function of {lean}`ω`. -/
@[simp]
theorem coeff_invariantOrbitSumBasis (ω : orbitRel.Quotient I X) (x : X) :
    (invariantOrbitSumBasis k I X ω : k[X]).coeff x = ω.orbit.indicator 1 x := by
  rw [invariantOrbitSumBasis, Module.Basis.reindex_apply]
  exact coeff_invariantFiniteOrbitSumBasis _ x

/-- The vector with coordinates {lean}`c` in the orbit-sum basis has coefficient {lean}`c ⟦x⟧` at
{lean}`x`. -/
@[simp]
theorem coeff_invariantOrbitSumBasis_equivFun_symm (c : orbitRel.Quotient I X → k) (x : X) :
    (((invariantOrbitSumBasis k I X).equivFun.symm c : _) : k[X]).coeff x = c ⟦x⟧ := by
  rw [← invariantOrbitSumBasis_repr_mk, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The basis vector at the orbit of {lean}`x` is the sum of the basis vectors of $`k[X]` at the
points of the orbit of {lean}`x`. -/
theorem invariantOrbitSumBasis_mk_eq_sum (x : X) [Fintype (orbit I x)] :
    (invariantOrbitSumBasis k I X ⟦x⟧ : k[X]) = ∑ y ∈ (orbit I x).toFinset, single y 1 := by
  rw [invariantOrbitSumBasis, Module.Basis.reindex_apply]
  exact invariantFiniteOrbitSumBasis_mk_eq_sum x (Set.toFinite _)

end OrbitSumBasis

/-! ### Equivariance of orbit sums under a normal subgroup -/

section Equivariance

variable (k : Type*) {D X : Type*} [CommRing k] [Group D] [MulAction D X] [Finite X]
  (I : Subgroup D)

variable {I} in
/-- *Orbit sums are equivariant.* An element {lean}`d` normalizing {lean}`I` sends the sum over the
{lean}`I`-orbit of {lean}`x` to the sum over the {lean}`I`-orbit of $`d \cdot x`. -/
theorem ofMulAction_invariantOrbitSumBasis_mk {d : D} (hd : d ∈ Subgroup.normalizer (I : Set D))
    (x : X) :
    ofMulAction k D X d (invariantOrbitSumBasis k I X ⟦x⟧) =
      invariantOrbitSumBasis k I X ⟦d • x⟧ := by
  ext y
  rw [coeff_ofMulAction, coeff_invariantOrbitSumBasis, coeff_invariantOrbitSumBasis]
  -- `d` permutes the `I`-orbits, sending the orbit of `d⁻¹ • y` to the orbit of `y`
  have h : (Quotient.mk'' (d⁻¹ • y) : orbitRel.Quotient I X) = ⟦x⟧ ↔
      (Quotient.mk'' y : orbitRel.Quotient I X) = ⟦d • x⟧ := by
    rw [← (MulAction.normalizerOrbitRelQuotientEquiv I ⟨d, hd⟩).apply_eq_iff_eq,
      MulAction.normalizerOrbitRelQuotientEquiv_apply,
      MulAction.normalizerOrbitRelQuotientEquiv_apply, smul_inv_smul]
  classical
  simp only [Set.indicator_apply, orbitRel.Quotient.mem_orbit, h, Pi.one_apply]

variable (X)

/-- The linear isomorphism underlying {forward}`TauCeti.orbitSumEquiv`. -/
private noncomputable def orbitSumLinearEquiv :
    k[orbitRel.Quotient I X] ≃ₗ[k] invariants ((ofMulAction k D X).comp I.subtype) :=
  (MonoidAlgebra.basis _ k).equiv ((invariantOrbitSumBasis k I X).map
    (LinearEquiv.ofEq _ _ (by rw [ofMulAction_comp_subtype]))) (.refl _)

private theorem coe_orbitSumLinearEquiv_single (ω : orbitRel.Quotient I X) :
    (orbitSumLinearEquiv k X I (single ω 1) : k[X]) = invariantOrbitSumBasis k I X ω := by
  simp [orbitSumLinearEquiv, ← MonoidAlgebra.basis_apply]

variable [I.Normal]

/-- *The orbit-sum equivalence.* For a normal subgroup {lean}`I`, the orbit sums identify the
permutation representation of $`D / I` on the {lean}`I`-orbits with the representation of $`D / I`
on the {lean}`I`-invariants of $`k[X]`: the basis vector at an orbit goes to the sum over that
orbit. -/
noncomputable def orbitSumEquiv :
    (ofMulAction k (D ⧸ I) (orbitRel.Quotient I X)).Equiv
      ((ofMulAction k D X).quotientToInvariants I) :=
  .mk (orbitSumLinearEquiv k X I) fun σ ↦ by
    induction σ using QuotientGroup.induction_on with | H d => ?_
    refine MonoidAlgebra.lhom_ext' fun ω ↦ LinearMap.ext_ring <| Subtype.ext ?_
    induction ω using Quotient.inductionOn with | h x => ?_
    simp [ofQuotient_coe_apply, coe_orbitSumLinearEquiv_single,
      ofMulAction_invariantOrbitSumBasis_mk k
        (by simp [Subgroup.normalizer_eq_top] : d ∈ Subgroup.normalizer (I : Set D))]

variable {k X I}

/-- The orbit-sum equivalence sends {lean}`r` times the basis vector at an orbit to {lean}`r` times
the sum over that orbit. -/
@[simp]
theorem coe_orbitSumEquiv_single (ω : orbitRel.Quotient I X) (r : k) :
    (orbitSumEquiv k X I (single ω r) : k[X]) = r • (invariantOrbitSumBasis k I X ω : k[X]) := by
  have hr : single ω r = r • single ω (1 : k) := by simp
  rw [hr, map_smul, Submodule.coe_smul, orbitSumEquiv, Equiv.mk_apply,
    coe_orbitSumLinearEquiv_single]

/-- The coefficient of the image of {lean}`v` under the orbit-sum equivalence at {lean}`x` is the
coefficient of {lean}`v` at the orbit of {lean}`x`. -/
@[simp]
theorem coeff_orbitSumEquiv (v : k[orbitRel.Quotient I X]) (x : X) :
    ((orbitSumEquiv k X I v : _) : k[X]).coeff x = v.coeff ⟦x⟧ := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single ω r =>
    classical
    simp [coeff_single, Finsupp.single_apply, Set.indicator_apply,
      orbitRel.Quotient.mem_orbit, eq_comm]

/-- The coefficient of the preimage of {lean}`w` under the orbit-sum equivalence at the orbit of
{lean}`x` is the coefficient of {lean}`w` at {lean}`x`. -/
@[simp]
theorem coeff_orbitSumEquiv_symm (w : invariants ((ofMulAction k D X).comp I.subtype)) (x : X) :
    ((orbitSumEquiv k X I).symm w).coeff ⟦x⟧ = (w : k[X]).coeff x := by
  conv_rhs => rw [← (orbitSumEquiv k X I).apply_symm_apply w]
  rw [coeff_orbitSumEquiv]

end Equivariance

end TauCeti
