/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Card
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.GroupTheory.DoubleCoset.Identity
public import TauCeti.NumberTheory.HeckeRing.Basic

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Group
import TauCeti.Data.List.ProdOfFn
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Coset systems of a double coset

Let $`H` and $`K` be subgroups of a group $`G` and $`g : G`. The double coset $`HgK` is a union of
left cosets $`xK`, and a _coset system_ for $`HgK` is an indexed family
$`\operatorname{reps} : \iota \to G` naming each of these left cosets exactly once:

* every $`\operatorname{reps}(i)` lies in $`HgK`;
* the cosets $`\operatorname{reps}(i) \cdot K` cover $`HgK`;
* the map $`i \mapsto \operatorname{reps}(i) \cdot K` (that is,
  $`i \mapsto (\operatorname{reps}(i) : G / K)`) is injective.

Equivalently, $`HgK = \bigsqcup_i \operatorname{reps}(i) \cdot K` is a disjoint union
({forward}`Subgroup.isCosetSystem_iff`), or the classes $`(\operatorname{reps}(i) : G / K)`
enumerate the image of $`HgK` in $`G / K` without repetition
({forward}`Subgroup.isCosetSystem_iff_injective_and_range_eq`). The predicate depends only on the
classes of the representatives modulo $`K` and on the double coset, not on the chosen $`g`, and it
is stable under reindexing. Any two coset systems are matched by a bijection of their index types,
so their number of members is the relative index $`[H : H \cap gKg^{-1}]`
({forward}`Subgroup.IsCosetSystem.natCard_eq_relIndex`).

The decomposition $`HgK = \bigcup_i \sigma_i g K` over representatives $`\sigma_i` of
$`H / (H \cap gKg^{-1})` ({name}`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`) is a coset system
({forward}`Subgroup.isCosetSystem_out_mul`), so coset systems always exist. When $`HgK` contains
only finitely many left cosets of $`K` there is one indexed by a {name}`Fin`; for a Hecke triple
$`(H, \Delta, K)` this holds for every double coset $`D`, with exactly {name}`HeckeCoset.degree` of
$`D` members.

Let $`a` from $`G_0` to $`G` be a homomorphism of groups with a retraction $`r` from $`G` to $`G_0`,
$`r \circ a = id`, and let $`L_0 \le G_0`, $`L \le G` be subgroups with $`a(L_0) \subseteq L` and
$`r(L) \subseteq L_0`. If conjugation by $`a(x)` maps the elements of $`L` killed by $`r` into $`L`,
then $`a` carries a coset system of $`L_0 x L_0` to a coset system of $`L a(x) L`: every $`k \in L`
is $`a(r(k))` times an element of $`L \cap \ker r`, which moves past $`a(x)` at the cost of a factor
in $`L`, so every left coset of $`L` in $`L a(x) L` is the image $`a(h) L` of a left coset $`h L_0`
of $`L_0` in $`L_0 x L_0`, and $`r` tells these images apart. Left multiplication by an element $`c`
normalizing $`H` carries a coset system of $`HgK` to one of $`H(cg)K = c \cdot HgK`. The coset
function $`xK \mapsto \#\{i : \operatorname{reps}(i) K = x K\}` of a finite coset system of $`HgK`,
the image of $`\sum_i [\operatorname{reps}(i)]` in the functions on $`G / K`, is the indicator of
the image of $`HgK` in $`G / K`.

Coset systems index the sums $`a \mapsto \sum_i \rho(\operatorname{reps}(i)) a` defining Hecke
operators on $`K`-invariant vectors of a representation $`\rho`, and they compute the measure of a
double coset for a left-invariant measure
({module -checked}`TauCeti.NumberTheory.HeckeRing.CosetSystem.Volume`).

## Main definitions

* {forward}`Subgroup.IsCosetSystem` for $`H`, $`K`, $`g` and $`\operatorname{reps}`:
  $`\operatorname{reps}` names each left coset of $`K` in $`HgK` exactly once.
* {forward}`Subgroup.IsCosetSystem.equivCosets`: the bijection between the index type of a coset
  system and the set of left cosets of $`K` contained in $`HgK`.

## Main results

* {forward}`Subgroup.isCosetSystem_iff`: the disjoint-union characterization.
* {forward}`Subgroup.IsCosetSystem.iUnion_prod_smul_eq_doubleCoset_pow`: for a coset system $`b` of
  $`K g K / K` and $`m \ne 0`,
  $`\bigcup_{c : \operatorname{Fin}(m) \to \kappa} (b(c(0)) \cdots b(c(m-1))) \cdot K = (K g K)^m`.
* {forward}`Subgroup.isCosetSystem_iff_injective_and_range_eq`: the characterization by the classes
  in $`G / K`.
* {forward}`Subgroup.IsCosetSystem.finite_support_indicator`: a finite coset system bounds the
  support of a double coset indicator on the left coset quotient.
* {forward}`HeckeCosetModule.finite_support_sum_mul_indicator_doubleCoset_on_quotient`: the function
  $`\sum_D f(D) 1_D` on $`G` of $`f \in \operatorname{HeckeCosetModule}(\Delta, H, K, R)` is
  supported on finitely many left cosets of $`K` when each double coset in the support of $`f` is a
  finite union of such cosets.
* {forward}`Subgroup.isCosetSystem_congr`, {forward}`Subgroup.IsCosetSystem.mul_right`: changing
  representatives within their cosets; {forward}`Subgroup.isCosetSystem_comp_equiv_iff`: reindexing;
  {forward}`Subgroup.isCosetSystem_congr_of_mem`: changing the representative $`g` of the double
  coset.
* {forward}`Subgroup.isCosetSystem_out_mul`, {forward}`Subgroup.isCosetSystem_mul_of_section`: coset
  systems indexed by $`H / (H \cap gKg^{-1})`, using the canonical or an arbitrary choice of
  representatives.
* {forward}`Subgroup.IsCosetSystem.natCard_eq_relIndex`: a coset system has $`[H : H \cap gKg^{-1}]`
  members.
* {forward}`Subgroup.IsCosetSystem.natCard_setOf_mem`: the members of a coset system lying in a
  union $`S` of left cosets of $`K` are counted by the left cosets of $`K` in $`HgK \cap S`.
* {forward}`Subgroup.isCosetSystem_inv_of_rightCosets`: inverting representatives of a decomposition
  of $`HgK` into right cosets of $`H` gives a coset system for $`K g^{-1} H`.
* {forward}`Subgroup.exists_isCosetSystem_fin_of_finite`,
  {forward}`HeckeCoset.exists_isCosetSystem_fin_degree`: existence of finite coset systems, in
  particular for a Hecke triple, where {forward}`Subgroup.IsCosetSystem.natCard_eq_degree` counts
  the members by the degree.
* {forward}`Subgroup.IsCosetSystem.map_of_retraction`: the image of a coset system along a group
  homomorphism with a retraction.
* {forward}`Subgroup.IsCosetSystem.mul_left_of_mem_normalizer`: left translation of a coset system
  by an element normalizing the left subgroup.
* {forward}`Subgroup.IsCosetSystem.coe_mapDomain_sum_single`: the coset function of a finite coset
  system of $`HgK` is the indicator of the image of $`HgK` in $`G / K`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1.

## Attribution

The retraction argument is the coset form of the proof that the Hecke sum at a split place lies in
the Hecke algebra, the source's corresponding theorem in
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open scoped Pointwise

open DoubleCoset Function

variable {G : Type*} [Group G]

namespace Subgroup

variable {H K : Subgroup G} {g : G} {ι ι' : Type*} {reps : ι → G}

/-- A *coset system* for the double coset $`HgK`: a family {lean}`reps : ι → G` naming each left
coset $`xK` contained in $`HgK` exactly once. Each $`\operatorname{reps}(i)` lies in $`HgK`, the
cosets $`\operatorname{reps}(i) \cdot K` cover $`HgK`, and distinct indices give distinct cosets. -/
structure IsCosetSystem (H K : Subgroup G) (g : G) (reps : ι → G) : Prop where
  /-- Each representative lies in the double coset $`HgK`. -/
  mem_doubleCoset (i : ι) : reps i ∈ doubleCoset g H K
  /-- The left cosets $`\operatorname{reps}(i) \cdot K` cover the double coset $`HgK`. -/
  doubleCoset_subset_iUnion : doubleCoset g H K ⊆ ⋃ i, reps i • (K : Set G)
  /-- Distinct indices name distinct left cosets of {lean}`K`. -/
  injective : Function.Injective fun i ↦ (reps i : G ⧸ K)

namespace IsCosetSystem

/-- The left cosets of a coset system lie in the double coset. -/
theorem smul_subset (h : IsCosetSystem H K g reps) (i : ι) :
    reps i • (K : Set G) ⊆ doubleCoset g H K := by
  rintro _ ⟨k, hk, rfl⟩
  exact mul_mem_doubleCoset_of_mem_right (h.mem_doubleCoset i) hk

/-- A coset system decomposes the double coset: $`HgK = \bigcup_i \operatorname{reps}(i) \cdot K`.
-/
theorem iUnion_smul_eq (h : IsCosetSystem H K g reps) :
    ⋃ i, reps i • (K : Set G) = doubleCoset g H K :=
  (Set.iUnion_subset h.smul_subset).antisymm h.doubleCoset_subset_iUnion

/-- For a coset system $`b : \kappa \to G` of $`K g K / K` and $`m \ne 0`, the union of the left
cosets $`(b(c(0)) \cdot \cdots \cdot b(c(m - 1)))(K)` is the {lean}`m`-fold pointwise product
$`(K g K)^m`.

Adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC),
[Lib/Adelic/TraceFormula/LineStabiliser.lean](https://github.com/lsernau/grh-lean/blob/main/Lib/Adelic/TraceFormula/LineStabiliser.lean)
(the source's lemma on powers of line Hecke operators). -/
theorem iUnion_prod_smul_eq_doubleCoset_pow {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) {m : ℕ} (hm : m ≠ 0) :
    (⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • (K : Set G)) =
      (doubleCoset g (K : Set G) K) ^ m := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n with
    | zero =>
      rw [pow_one, ← hb.iUnion_smul_eq]
      refine Set.ext fun x ↦ ?_
      simp only [Set.mem_iUnion, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Function.comp_apply]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, hc⟩, fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩⟩
    | succ n ih =>
      rw [pow_succ']
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        rw [List.prod_ofFn_succ, Function.comp_apply, mul_smul] at hc
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hc
        exact Set.mul_mem_mul (hb.mem_doubleCoset (c 0))
          (ih ▸ Set.mem_iUnion.mpr ⟨c ∘ Fin.succ, hy⟩)
      · intro hx
        obtain ⟨u, hu, y, hy, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hu)
        obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hi
        have hky : k * y ∈ (doubleCoset g (K : Set G) K) ^ (n + 1) := by
          rw [pow_succ'] at hy ⊢
          obtain ⟨v, hv, z, hz, rfl⟩ := Set.mem_mul.mp hy
          exact ⟨k * v, (mul_mem_doubleCoset_iff hk).mpr hv, z, hz, mul_assoc _ _ _⟩
        obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp (ih.symm ▸ hky)
        refine ⟨Fin.cons i c', ?_⟩
        rw [Fin.comp_cons, List.prod_ofFn_cons, mul_smul]
        exact Set.mem_smul_set.mpr ⟨k * y, hc', (mul_assoc _ _ _).symm⟩

/-- The left cosets of a coset system are pairwise disjoint. -/
theorem pairwise_disjoint (h : IsCosetSystem H K g reps) :
    Pairwise (Disjoint on fun i ↦ reps i • (K : Set G)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij (h.injective ?_)
  rw [mem_leftCoset_iff] at hxi hxj
  have hK : (reps i)⁻¹ * x * ((reps j)⁻¹ * x)⁻¹ ∈ K := K.mul_mem hxi (K.inv_mem hxj)
  exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hK)

end IsCosetSystem

/-- *The disjoint-union characterization of a coset system*: {lean}`reps` is a coset system for
$`HgK` exactly when $`HgK` is the disjoint union of the left cosets
$`\operatorname{reps}(i) \cdot K`.
-/
theorem isCosetSystem_iff :
    IsCosetSystem H K g reps ↔
      ⋃ i, reps i • (K : Set G) = doubleCoset g H K ∧
        Pairwise (Disjoint on fun i ↦ reps i • (K : Set G)) := by
  refine ⟨fun h ↦ ⟨h.iUnion_smul_eq, h.pairwise_disjoint⟩, fun ⟨hU, hD⟩ ↦ ⟨fun i ↦ ?_, hU.ge, ?_⟩⟩
  · exact hU ▸ Set.mem_iUnion_of_mem i (mem_leftCoset_iff _ |>.mpr (by simp))
  · intro i j hij
    by_contra hne
    have hi : reps i ∈ reps i • (K : Set G) := (mem_leftCoset_iff _).mpr (by simp)
    exact Set.disjoint_left.mp (hD hne) hi
      ((mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp hij.symm))

/-- *The quotient characterization of a coset system*: {lean}`reps` is a coset system for $`HgK`
exactly when the classes $`(\operatorname{reps}(i) : G / K)` are pairwise distinct and are precisely
the left cosets of {lean}`K` contained in $`HgK`. -/
theorem isCosetSystem_iff_injective_and_range_eq :
    IsCosetSystem H K g reps ↔
      Function.Injective (fun i ↦ (reps i : G ⧸ K)) ∧
        Set.range (fun i ↦ (reps i : G ⧸ K)) = QuotientGroup.mk '' doubleCoset g H K := by
  have hmul : ∀ x ∈ doubleCoset g H K, ∀ k ∈ K, x * k ∈ doubleCoset g H K :=
    fun _ hx _ hk ↦ mul_mem_doubleCoset_of_mem_right hx hk
  refine ⟨fun h ↦ ⟨h.injective, ?_⟩, fun ⟨hinj, hrange⟩ ↦ ⟨fun i ↦ ?_, fun x hx ↦ ?_, hinj⟩⟩
  · ext q
    induction q using QuotientGroup.induction_on with | H x => ?_
    rw [mk_mem_image_iff_of_forall_mul_mem hmul]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, hi⟩
      rw [← mk_mem_image_iff_of_forall_mul_mem hmul, ← hi]
      exact ⟨reps i, h.mem_doubleCoset i, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
      exact ⟨i, (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hi))⟩
  · exact (mk_mem_image_iff_of_forall_mul_mem hmul).mp
      (hrange ▸ Set.mem_range_self i)
  · obtain ⟨i, hi⟩ := hrange.ge ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp hi)⟩

/-- *Changing representatives within their cosets.* A coset system depends only on the classes
of its members modulo {lean}`K`. -/
theorem isCosetSystem_congr {reps' : ι → G} (h : ∀ i, (reps' i : G ⧸ K) = reps i) :
    IsCosetSystem H K g reps' ↔ IsCosetSystem H K g reps := by
  have hfun : (fun i ↦ (reps' i : G ⧸ K)) = fun i ↦ (reps i : G ⧸ K) := funext h
  simp only [isCosetSystem_iff_injective_and_range_eq, hfun]

/-- Multiplying each member of a coset system on the right by an element of {lean}`K` gives another
coset system. -/
theorem IsCosetSystem.mul_right (h : IsCosetSystem H K g reps) {k : ι → G} (hk : ∀ i, k i ∈ K) :
    IsCosetSystem H K g fun i ↦ reps i * k i :=
  (isCosetSystem_congr fun i ↦ (QuotientGroup.mk_mul_of_mem _ (hk i))).mpr h

/-- *Reindexing a coset system* along an equivalence of index types. -/
theorem isCosetSystem_comp_equiv_iff (e : ι' ≃ ι) :
    IsCosetSystem H K g (reps ∘ e) ↔ IsCosetSystem H K g reps := by
  simp only [isCosetSystem_iff_injective_and_range_eq]
  exact and_congr (e.injective_comp fun i ↦ (reps i : G ⧸ K))
    (Iff.of_eq (congrArg (· = _) (e.surjective.range_comp fun i ↦ (reps i : G ⧸ K))))

/-- A coset system reindexed along an equivalence is a coset system. -/
theorem IsCosetSystem.comp_equiv (h : IsCosetSystem H K g reps) (e : ι' ≃ ι) :
    IsCosetSystem H K g (reps ∘ e) :=
  (isCosetSystem_comp_equiv_iff e).mpr h

/-- *Changing the representative of the double coset.* If $`g' \in HgK`, then $`Hg'K = HgK` has the
same coset systems. -/
theorem isCosetSystem_congr_of_mem {g' : G} (hg' : g' ∈ doubleCoset g H K) :
    IsCosetSystem H K g' reps ↔ IsCosetSystem H K g reps := by
  simp only [isCosetSystem_iff, doubleCoset_eq_of_mem hg']

/-- The identity double coset $`H1H = H` has the singleton coset system $`\{1\}`. -/
theorem isCosetSystem_one (H : Subgroup G) : IsCosetSystem H H 1 fun _ : Unit ↦ (1 : G) := by
  rw [isCosetSystem_iff, TauCeti.doubleCoset_one_self]
  exact ⟨by simp only [one_smul, Set.iUnion_const], Subsingleton.pairwise⟩

/-- *The canonical coset system.* For representatives $`\sigma_i` of $`H / (H \cap gKg^{-1})`, the
elements $`\sigma_i g` form a coset system for $`HgK`. -/
theorem isCosetSystem_out_mul (H K : Subgroup G) (g : G) :
    IsCosetSystem H K g fun i : DecompQuotient H K g ↦ (i.out : G) * g where
  mem_doubleCoset i := mem_doubleCoset.mpr ⟨i.out, i.out.property, 1, K.one_mem, by simp⟩
  doubleCoset_subset_iUnion := (doubleCoset_eq_iUnion_leftCosets H K g).le
  injective := mk_out_mul_injective H K g

/-- Any choice of representatives of $`H / (H \cap gKg^{-1})`, multiplied on the right by {lean}`g`,
forms a coset system for $`HgK`. -/
theorem isCosetSystem_mul_of_section {s : DecompQuotient H K g → H}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    IsCosetSystem H K g fun q ↦ (s q : G) * g := by
  refine (isCosetSystem_congr (fun q ↦ QuotientGroup.eq.mpr ?_)).mpr
    (isCosetSystem_out_mul H K g)
  -- Equal decomposition classes give equal left cosets after right multiplication by `g`.
  simpa only [_root_.mul_inv_rev, mul_assoc] using
    conj_mem_of_mk_eq g ((hs _).trans (QuotientGroup.out_eq' _).symm)

/-- *A right-coset decomposition inverts to a coset system.* If the right cosets $`H a_i` are
pairwise distinct and cover $`HgK`, then the inverses $`a_i^{-1}` form a coset system for
$`(HgK)^{-1} = K g^{-1} H`: inversion carries the right coset $`H a_i` to the left coset
$`a_i^{-1} H`. -/
theorem isCosetSystem_inv_of_rightCosets {a : ι → G}
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G)) :
    IsCosetSystem K H g⁻¹ fun i ↦ (a i)⁻¹ where
  mem_doubleCoset i := inv_mem_doubleCoset_inv_iff.mpr
    (hcover ▸ Set.mem_iUnion_of_mem i (mem_own_rightCoset H.toSubmonoid (a i)))
  doubleCoset_subset_iUnion x hx := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (hcover ▸ inv_mem_doubleCoset_inv_iff.mp ((inv_inv x).symm ▸ hx))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    simpa using H.inv_mem ((mem_rightCoset_iff _).mp hi)
  injective i j hij := hinj <| (rightCoset_eq_iff H).mpr <| by
    simpa using H.inv_mem (QuotientGroup.eq.mp hij)

namespace IsCosetSystem

/-- The index type of a coset system is in bijection with the set of left cosets of {lean}`K`
contained in $`HgK`, by $`i \mapsto \operatorname{reps}(i) \cdot K`. -/
noncomputable def equivCosets (h : IsCosetSystem H K g reps) :
    ι ≃ (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) :=
  (Equiv.ofInjective _ h.injective).trans
    (Set.equivOfEq (isCosetSystem_iff_injective_and_range_eq.mp h).2)

@[simp]
theorem coe_equivCosets_apply (h : IsCosetSystem H K g reps) (i : ι) :
    (h.equivCosets i : G ⧸ K) = reps i := by
  simp [equivCosets]

/-- *Coset systems of the same double coset are matched by a bijection* $`e` of their index types
with $`\operatorname{reps}'(e(i)) \cdot K = \operatorname{reps}(i) \cdot K`. -/
theorem exists_equiv {reps' : ι' → G} (h : IsCosetSystem H K g reps)
    (h' : IsCosetSystem H K g reps') :
    ∃ e : ι ≃ ι', ∀ i, (reps' (e i) : G ⧸ K) = reps i :=
  ⟨h.equivCosets.trans h'.equivCosets.symm, fun i ↦ by
    rw [← h'.coe_equivCosets_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      coe_equivCosets_apply]⟩

/-- A coset system has as many members as there are left cosets of {lean}`K` in $`HgK`. -/
theorem natCard_eq (h : IsCosetSystem H K g reps) :
    Nat.card ι = Nat.card (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) :=
  Nat.card_congr h.equivCosets

/-- *The number of members of a coset system* is the relative index $`[H : H \cap gKg^{-1}]`. Both
sides are $`0` when there are infinitely many left cosets of {lean}`K` in $`HgK`. -/
theorem natCard_eq_relIndex (h : IsCosetSystem H K g reps) :
    Nat.card ι = (ConjAct.toConjAct g • K).relIndex H := by
  obtain ⟨e, -⟩ := h.exists_equiv (isCosetSystem_out_mul H K g)
  rw [Nat.card_congr e, relIndex, index_eq_card]

/-- A coset system for $`HgK` is finite whenever $`[H : H \cap gKg^{-1}]` is finite. -/
theorem finite_of_isFiniteRelIndex [(ConjAct.toConjAct g • K).IsFiniteRelIndex H]
    (h : IsCosetSystem H K g reps) : Finite ι :=
  Nat.finite_of_card_ne_zero (h.natCard_eq_relIndex ▸ relIndex_ne_zero)

/-- A coset system is finite exactly when $`HgK` contains finitely many left cosets of {lean}`K`. -/
theorem finite_iff (h : IsCosetSystem H K g reps) :
    Finite ι ↔ (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite := by
  rw [Set.finite_coe_iff.symm]
  exact h.equivCosets.finite_iff

/-- Restricting a function {lean}`f` to a double coset with a finite coset system {lean}`reps` gives
finite support on the left coset quotient, evaluated at {name}`Quotient.out`. -/
theorem finite_support_indicator [Finite ι] (h : IsCosetSystem H K g reps)
    {M : Type*} [Zero M] (f : G → M) :
    (Function.support fun q : G ⧸ K ↦ (doubleCoset g H K).indicator f q.out).Finite := by
  have hfinite : (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite :=
    h.finite_iff.mp inferInstance
  exact hfinite.subset fun q hq ↦
    ⟨q.out, Set.mem_of_indicator_ne_zero hq, QuotientGroup.out_eq' q⟩

/-- *Counting the members of a coset system that lie in a union of cosets.* If {lean}`S` is a union
of left cosets of {lean}`K`, the members of a coset system of $`HgK` lying in {lean}`S` are as many
as the left cosets of {lean}`K` in $`HgK \cap S`. -/
theorem natCard_setOf_mem (h : IsCosetSystem H K g reps) {S : Set G}
    (hS : ∀ x ∈ S, ∀ k ∈ K, x * k ∈ S) :
    Nat.card {i | reps i ∈ S} =
      Nat.card (QuotientGroup.mk '' (doubleCoset g H K ∩ S) : Set (G ⧸ K)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun i ↦ ⟨(reps i : G ⧸ K), reps i, ⟨h.mem_doubleCoset i, i.property⟩, rfl⟩) ⟨?_, ?_⟩)
  · exact fun i j hij ↦ Subtype.ext (h.injective (congrArg Subtype.val hij))
  · rintro ⟨_, x, ⟨hx, hxS⟩, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
    rw [mem_leftCoset_iff] at hi
    -- `reps i = x * ((reps i)⁻¹ * x)⁻¹` is `x` moved within its left coset of `K`
    refine ⟨⟨i, by simpa using hS x hxS _ (K.inv_mem hi)⟩, Subtype.ext ?_⟩
    exact QuotientGroup.eq.mpr hi

end IsCosetSystem

/-- *Existence of finite coset systems.* If the double coset $`HgK` contains only finitely many left
cosets of {lean}`K`, it has a coset system indexed by {forward_lean}`Fin n` for $`n` the number of
these cosets. -/
theorem exists_isCosetSystem_fin_of_finite
    (hfin : (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite) :
    ∃ reps : Fin (Nat.card (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K))) → G,
      IsCosetSystem H K g reps := by
  have h := isCosetSystem_out_mul H K g
  have : Finite (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)) := hfin.to_subtype
  exact ⟨_, h.comp_equiv (h.equivCosets.trans (Finite.equivFin _)).symm⟩

end Subgroup

namespace HeckeCoset

open Subgroup

variable {Δ : Submonoid G} {H K : Subgroup G}

/-- *Coset systems of a Hecke double coset.* For a Hecke triple $`(H, \Delta, K)`, every double
coset $`D = H\delta K` has a coset system with exactly {lean}`D.degree` members. -/
theorem exists_isCosetSystem_fin_degree [IsHeckeTriple Δ H K] (D : HeckeCoset Δ H K) :
    ∃ reps : Fin D.degree → G, IsCosetSystem H K (D.rep : G) reps := by
  have h := isCosetSystem_out_mul H K (D.rep : G)
  exact ⟨_, h.comp_equiv
    (Fintype.equivFinOfCardEq (degree_eq_card_decompQuotient D).symm).symm⟩

/-- A coset system of a Hecke double coset {lean}`D` has {lean}`D.degree` members. -/
theorem _root_.Subgroup.IsCosetSystem.natCard_eq_degree {ι : Type*} {reps : ι → G}
    {D : HeckeCoset Δ H K} (h : IsCosetSystem H K (D.rep : G) reps) : Nat.card ι = D.degree :=
  h.natCard_eq_relIndex.trans (degree_eq_relIndex D).symm

end HeckeCoset

namespace HeckeCosetModule

variable {R : Type*} [Semiring R] {Δ : Submonoid G} {H K : Subgroup G}

/-- An element {lean}`f` of the Hecke coset module, read as the function $`\sum_D f(D) 1_D` on
{lean}`G`, is supported on finitely many left cosets of {lean}`K` when each double coset in the
support of {lean}`f` is a finite union of such cosets. -/
theorem finite_support_sum_mul_indicator_doubleCoset_on_quotient (f : HeckeCosetModule Δ H K R)
    (hf : ∀ D ∈ f.support, Finite (DecompQuotient H K (D.rep : G))) :
    (Function.support fun q : G ⧸ K ↦
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H K).indicator 1 (q.out : G)).Finite := by
  refine Function.HasFiniteSupport.sum (fun D ↦ ?_) f.support
  by_cases hD : D ∈ f.support
  · have := hf D hD
    exact Function.HasFiniteSupport.mul_right (fun _ ↦ f D)
      ((Subgroup.isCosetSystem_out_mul H K (D.rep : G)).finite_support_indicator (1 : G → R))
  · simp [notMem_support_iff.mp hD, Function.HasFiniteSupport]

end HeckeCosetModule

/-! ### Coset systems along a retraction, under translation, and their coset functions -/

namespace Subgroup.IsCosetSystem

variable {G₀ : Type*} [Group G₀] {ι : Type*}

/-- *Coset systems along a retraction.* Let $`r \circ a = id` for {lean}`a : G₀ →* G` and
{lean}`r : G →* G₀`, and $`L_0 \le G_0`, $`L \le G` with $`a(L_0) \subseteq L` and
$`r(L) \subseteq L_0`. If conjugation by {lean}`a x` maps $`L \cap \ker r` into {lean}`L`, then the
image under {lean}`a` of a coset system of $`L_0 x L_0` is a coset system of $`L a(x) L`. -/
theorem map_of_retraction {a : G₀ →* G} {r : G →* G₀} (hr : ∀ h, r (a h) = h) {L : Subgroup G}
    {L₀ : Subgroup G₀} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) {x : G₀}
    (hconj : ∀ k ∈ r.ker ⊓ L, (a x)⁻¹ * k * a x ∈ L) {reps : ι → G₀}
    (h : IsCosetSystem L₀ L₀ x reps) : IsCosetSystem L L (a x) fun i ↦ a (reps i) where
  mem_doubleCoset i :=
    map_mem_doubleCoset a (fun _ hk ↦ hL₀ hk) (fun _ hk ↦ hL₀ hk) (h.mem_doubleCoset i)
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    -- `k₁ = a (r k₁) m` with `m ∈ L ∩ ker r`, and `(a x)⁻¹ m (a x) ∈ L`
    set m := (a (r k₁))⁻¹ * k₁ with hm_def
    have hm : m ∈ r.ker ⊓ L :=
      mem_inf.mpr ⟨by rw [MonoidHom.mem_ker, hm_def, map_mul, map_inv, hr, inv_mul_cancel],
        L.mul_mem (L.inv_mem (hL₀ (hL hk₁))) hk₁⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨r k₁, hL hk₁, 1, L₀.one_mem, (mul_one _).symm⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    have hi' : a ((reps i)⁻¹ * (r k₁ * x)) ∈ L := hL₀ ((mem_leftCoset_iff _).mp hi)
    have hk : (a (reps i))⁻¹ * (k₁ * a x * k₂) =
        a ((reps i)⁻¹ * (r k₁ * x)) * ((a x)⁻¹ * m * a x) * k₂ := by
      simp only [hm_def, map_mul, map_inv]
      group
    rw [hk]
    exact L.mul_mem (L.mul_mem hi' (hconj m hm)) hk₂
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [Subgroup.mem_comap, map_mul, map_inv, hr] using hL (QuotientGroup.eq.mp hij)))

/-- *Left translation of a coset system.* If {lean}`c` normalizes {lean}`K`, then left
multiplication by {lean}`c` carries a coset system of $`KgL` to a coset system of $`K(cg)L`, as
$`K(cg)L = c \cdot KgL`. -/
theorem mul_left_of_mem_normalizer {K L : Subgroup G} {g c : G}
    (hc : c ∈ normalizer (K : Set G)) {reps : ι → G} (h : IsCosetSystem K L g reps) :
    IsCosetSystem K L (c * g) fun i ↦ c * reps i := by
  -- `K (c g) L = c • K g L`, as `c K = K c`
  have hD : doubleCoset (c * g) K L = c • doubleCoset g K L := by
    have hcK := set_mul_normalizer_comm {c} K (Set.singleton_subset_iff.mpr hc)
    rw [doubleCoset, doubleCoset, ← Set.singleton_mul_singleton, ← mul_assoc, ← hcK,
      mul_assoc, mul_assoc, Set.singleton_mul, ← mul_assoc]
    exact Set.image_smul (a := c)
  rw [isCosetSystem_iff, hD, ← h.iUnion_smul_eq, Set.smul_set_iUnion]
  refine ⟨by simp only [mul_smul], fun i j hij ↦ ?_⟩
  simpa only [Function.onFun, mul_smul] using
    (Set.disjoint_smul_set (a := c)).mpr (h.pairwise_disjoint hij)

/-- *The coset function of a coset system.* For a finite coset system {lean}`reps` of $`KgL`, the
image of $`\sum_i [\operatorname{reps}(i)]` under $`G \to G / L` is the indicator of the image of
$`KgL` in $`G / L`. -/
theorem coe_mapDomain_sum_single {S : Type*} [AddCommMonoid S] [One S] {K L : Subgroup G}
    {g : G} [Fintype ι] {reps : ι → G} (h : IsCosetSystem K L g reps) :
    ⇑(Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ L) (∑ i, Finsupp.single (reps i) (1 : S))) =
      ((QuotientGroup.mk : G → G ⧸ L) '' doubleCoset g K L).indicator 1 := by
  classical
  -- the classes `reps i L` are distinct and fill the image of `KgL`
  obtain ⟨hinj, hrange⟩ := isCosetSystem_iff_injective_and_range_eq.mp h
  funext q
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, sum_apply,
    Finsupp.single_apply, ← hrange]
  by_cases hq : q ∈ Set.range fun i ↦ (reps i : G ⧸ L)
  · obtain ⟨i, rfl⟩ := hq
    rw [Set.indicator_of_mem (Set.mem_range_self i), Pi.one_apply,
      Finset.sum_eq_single i (fun _ _ hne ↦ ite_eq_right fun he ↦ hne (hinj he).symm) (by simp),
      ite_eq_left rfl]
  · rw [Set.indicator_of_notMem hq]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun he ↦ hq ⟨i, he.symm⟩

end Subgroup.IsCosetSystem
