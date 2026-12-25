/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The class $`\varepsilon(x, y)` of a pair of generators in the knot complement

Let $`(\Sigma, \alpha, \beta, w, z)` be a doubly pointed Heegaard diagram of a knot $`K` in a closed
$`3`-manifold $`Y`. Its generators $`x`, $`y` carry the class $`\varepsilon(x, y) \in H_1(Y)` of
{module}`TauCeti.LowDimTopology.Heegaard.CurveHomology`: the class of a loop running from $`x` to
$`y` along the $`\alpha`-curves and back along the $`\beta`-curves. The same loop avoids the knot,
so it also has a class in $`H_1(Y \setminus K)`, finer than its class in $`H_1(Y)`. This class is
the difference of the relative spin^c structures of $`x` and $`y`, and Ozsváth and Szabó show
(_Holomorphic disks and knot invariants_, Lemma 2.5) that for a Whitney disk $`\varphi` from $`x` to
$`y` it is $`(n_z(\varphi) - n_w(\varphi))` times the meridian $`\mu` of the knot. In $`S^3` the
meridian generates $`H_1(S^3 \setminus K) \cong \mathbb{Z}`, and this coefficient is the relative
Alexander grading.

This file develops the class in the complement for the incidence data
{name}`TauCeti.HeegaardRegionSystem`, with two basepoints $`w` and $`z` singled out among the
basepoints. The knot meets $`\Sigma` only at $`w` and $`z`, so the boundaries of the domains with
multiplicity zero at both basepoints bound in $`Y \setminus K`, while the boundary of a domain
meeting the basepoints need not bound there: its class is $`(n_z(D) - n_w(D)) \mu`, as computed
below. Accordingly {forward_lean}`TauCeti.HeegaardRegionSystem.KnotCurveHomology w z` is the group
of $`1`-cycles of $`\alpha \cup \beta` modulo combinations of whole curves and boundaries of domains
with multiplicity zero at $`w` and at $`z`. It maps onto
{name}`TauCeti.HeegaardRegionSystem.CurveHomology`, which allows the boundaries of all domains. The
class {forward_lean}`TauCeti.HeegaardRegionSystem.knotMeridian w z` of the boundary of the region
containing $`z` plays the role of the meridian: when $`w` and $`z` lie in different regions, in
$`\Sigma \setminus \{w, z\}` the boundary of that region is homologous to a small circle around
$`z`, the boundary of a meridian disk of the knot. That identification with $`H_1(Y \setminus K)`
and with relative spin^c structures is geometric and is not formalized here; as for
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsConnectingChain)}`CurveHomology`, the group only
sees classes carried by $`\alpha \cup \beta`.

The combinatorial counterpart of Lemma 2.5 holds for every domain $`D`: the class of its boundary is
$`(n_z(D) - n_w(D)) \mu`, since $`D - n_w(D) - (n_z(D) - n_w(D)) R_z` vanishes at both basepoints
and the whole surface has no boundary. So $`\varepsilon(x, y) = (n_z(D) - n_w(D)) \mu` for every
domain $`D` from $`x` to $`y`, and $`\varepsilon(x, y) = A(x, y) \mu` in terms of the relative
Alexander grading whenever $`x` and $`y` are joined by a domain. The meridian spans the kernel of
the map to {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsConnectingChain)}`CurveHomology`,
matching the exact sequence $`\mathbb{Z} \mu \to H_1(Y \setminus K) \to H_1(Y) \to 0`, and when $`w`
and $`z` lie in different regions its multiples $`k \mu` vanish exactly for the periodic Alexander
values $`k`. So the meridian has infinite order exactly when the periodic Alexander values vanish,
that is, when the relative Alexander grading is independent of the chosen domain.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.knotArcRelations`: boundaries of domains with multiplicity
  zero at $`w` and $`z`, plus whole curves.
* {forward}`TauCeti.HeegaardRegionSystem.KnotCurveHomology`: the $`1`-cycles of $`\alpha \cup \beta`
  modulo {forward (full := TauCeti.HeegaardRegionSystem.knotArcRelations)}`knotArcRelations`, with
  its class map
  {forward (full := TauCeti.HeegaardRegionSystem.KnotCurveHomology.mk)}`KnotCurveHomology.mk`,
  universal property
  {forward (full := TauCeti.HeegaardRegionSystem.KnotCurveHomology.lift)}`KnotCurveHomology.lift`
  and map
  {forward (full := TauCeti.HeegaardRegionSystem.KnotCurveHomology.toCurveHomology)}`KnotCurveHomology.toCurveHomology`
  to {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsConnectingChain)}`CurveHomology`.
* {forward}`TauCeti.HeegaardRegionSystem.knotMeridian`: the meridian class $`\mu`.
* {forward}`TauCeti.HeegaardRegionSystem.knotEpsilon`: the class $`\varepsilon(x, y)` in the knot
  complement.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.KnotCurveHomology.mk_domainBoundary`: the boundary of a
  domain $`D` has class $`(n_z(D) - n_w(D)) \mu`.
* {forward}`TauCeti.HeegaardRegionSystem.IsDomainBetween.knotEpsilon_eq`:
  $`\varepsilon(x, y) = (n_z(D) - n_w(D)) \mu` for every domain $`D` from $`x` to $`y`.
* {forward}`TauCeti.HeegaardRegionSystem.knotEpsilon_eq_zero_iff`: $`\varepsilon(x, y)` vanishes
  exactly when some domain with multiplicity zero at $`w` and $`z` connects $`x` to $`y`.
* {forward}`TauCeti.HeegaardRegionSystem.KnotCurveHomology.toCurveHomology_knotEpsilon`:
  $`\varepsilon(x, y)` maps to the class $`\varepsilon(x, y)` of the closed diagram.
* {forward}`TauCeti.HeegaardRegionSystem.KnotCurveHomology.ker_toCurveHomology`: the kernel of the
  map to {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsConnectingChain)}`CurveHomology` is
  spanned by the meridian.
* {forward}`TauCeti.HeegaardRegionSystem.KnotCurveHomology.exact_zmultiplesHom_toCurveHomology`: the
  same statement as exactness of
  $`\mathbb{Z} \to \operatorname{KnotCurveHomology}(w, z) \to \operatorname{CurveHomology}`,
  $`k \mapsto k \mu`.
* {forward}`TauCeti.HeegaardRegionSystem.zsmul_knotMeridian_eq_zero_iff` and
  {forward}`TauCeti.HeegaardRegionSystem.isOfFinAddOrder_knotMeridian_iff`: when $`w` and $`z` lie
  in different regions, $`k \mu = 0` exactly when $`k` is a periodic Alexander value, so $`\mu` has
  finite order exactly when the periodic Alexander values do not vanish.
* {forward}`TauCeti.HeegaardRegionSystem.knotEpsilon_eq_relativeAlexanderGrading_smul`: when a
  domain joins $`x` to $`y`, $`\varepsilon(x, y) = A(x, y) \mu`.
* {forward}`TauCeti.HeegaardRegionSystem.coe_relativeAlexanderGrading_eq_of_knotEpsilon_eq`: when
  $`w` and $`z` lie in different regions, $`\varepsilon(x, y) = k \mu` gives $`A(x, y) \equiv k`
  modulo the periodic Alexander values.
* {forward}`TauCeti.HeegaardRegionSystem.knotEpsilon_eq_zero_of_mem_hatDomains`: the domains counted
  by the hat differential join generators with the same class.

## References

* P. Ozsváth and Z. Szabó, _Holomorphic disks and knot invariants_, Adv. Math. *186* (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2.3: relative spin^c structures of
  a doubly pointed diagram and Lemma 2.5.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4: the class $`\varepsilon(x, y)`.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Relations

/-- The relations defining {forward_lean}`KnotCurveHomology w z`: boundaries of domains with
multiplicity zero at {lean}`w` and at {lean}`z`, plus combinations of whole curves. -/
def knotArcRelations (w z : Basepoint) : AddSubgroup ((Point → ℤ) × (Point → ℤ)) :=
  ((Pi.evalAddMonoidHom (fun _ : Region => ℤ) (H.basepoint w)).ker ⊓
    (Pi.evalAddMonoidHom (fun _ : Region => ℤ) (H.basepoint z)).ker).map H.domainBoundary ⊔
    H.curveCycles

variable {H} {w z : Basepoint}

/-- A $`1`-chain is a relation exactly when it differs from the boundary of a domain with
multiplicity zero at {lean}`w` and at {lean}`z` by a combination of whole curves. -/
theorem mem_knotArcRelations_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.knotArcRelations w z ↔ ∃ D : Region → ℤ, D (H.basepoint w) = 0 ∧
      D (H.basepoint z) = 0 ∧ c - H.domainBoundary D ∈ H.curveCycles := by
  simp only [knotArcRelations, AddSubgroup.mem_sup, AddSubgroup.mem_map, AddSubgroup.mem_inf,
    AddMonoidHom.mem_ker, Pi.evalAddMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨D, ⟨hw, hz⟩, rfl⟩, e, he, rfl⟩
    exact ⟨D, hw, hz, by simpa using he⟩
  · rintro ⟨D, hw, hz, hD⟩
    exact ⟨_, ⟨D, ⟨hw, hz⟩, rfl⟩, _, hD, add_sub_cancel _ _⟩

/-- The boundary of a domain with multiplicity zero at {lean}`w` and at {lean}`z` is a relation. -/
theorem domainBoundary_mem_knotArcRelations {D : Region → ℤ} (hw : D (H.basepoint w) = 0)
    (hz : D (H.basepoint z) = 0) : H.domainBoundary D ∈ H.knotArcRelations w z :=
  mem_knotArcRelations_iff.mpr ⟨D, hw, hz, by simp⟩

variable (H w z)

/-- Combinations of whole curves are relations. -/
theorem curveCycles_le_knotArcRelations : H.curveCycles ≤ H.knotArcRelations w z :=
  le_sup_right

/-- The relations of the knot complement are relations of the closed diagram. -/
theorem knotArcRelations_le_arcRelations : H.knotArcRelations w z ≤ H.arcRelations :=
  fun _ hc =>
    have ⟨D, _, _, hD⟩ := mem_knotArcRelations_iff.mp hc
    mem_arcRelations_iff.mpr ⟨D, hD⟩

/-- Every relation is a cycle. -/
theorem knotArcRelations_le_arcCycles : H.knotArcRelations w z ≤ H.arcCycles :=
  (H.knotArcRelations_le_arcRelations w z).trans H.arcRelations_le_arcCycles

end Relations

section KnotCurveHomology

variable (w z : Basepoint)

/-- The $`1`-cycles of $`\alpha \cup \beta` modulo boundaries of domains with multiplicity zero at
{lean}`w` and at {lean}`z` and combinations of whole curves. For the incidence data of a doubly
pointed Heegaard diagram of a knot $`K \subseteq Y` this models the classes in
$`H_1(Y \setminus K; \mathbb{Z})` carried by $`\alpha \cup \beta`, the group in which the classes
{forward_lean}`knotEpsilon w z x y` live. -/
def KnotCurveHomology : Type u :=
  H.arcCycles ⧸ (H.knotArcRelations w z).addSubgroupOf H.arcCycles

instance : AddCommGroup (H.KnotCurveHomology w z) :=
  inferInstanceAs
    (AddCommGroup (H.arcCycles ⧸ (H.knotArcRelations w z).addSubgroupOf H.arcCycles))

namespace KnotCurveHomology

/-- The class of a $`1`-cycle of $`\alpha \cup \beta` in {forward_lean}`KnotCurveHomology w z`. -/
def mk : H.arcCycles →+ H.KnotCurveHomology w z :=
  QuotientAddGroup.mk' _

/-- Every element of {forward_lean}`KnotCurveHomology w z` is the class of a cycle. -/
theorem mk_surjective : Function.Surjective (mk H w z) :=
  QuotientAddGroup.mk'_surjective _

variable {H w z}

/-- A cycle has class zero exactly when it is a relation. -/
@[simp]
theorem mk_eq_zero_iff {c : H.arcCycles} :
    mk H w z c = 0 ↔ (c : (Point → ℤ) × (Point → ℤ)) ∈ H.knotArcRelations w z :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Two cycles have the same class exactly when they differ by a relation. -/
@[simp]
theorem mk_eq_mk_iff {c d : H.arcCycles} :
    mk H w z c = mk H w z d ↔
      (c - d : (Point → ℤ) × (Point → ℤ)) ∈ H.knotArcRelations w z := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Two additive homomorphisms out of {forward_lean}`KnotCurveHomology w z` agree once they agree on
classes of cycles. -/
@[ext]
theorem hom_ext {A : Type*} [AddMonoid A] {f g : H.KnotCurveHomology w z →+ A}
    (h : f.comp (mk H w z) = g.comp (mk H w z)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

variable (H w z) in
/-- An additive homomorphism on $`1`-cycles that vanishes on the relations descends to
{forward_lean}`KnotCurveHomology w z`. -/
def lift {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles,
      (c : (Point → ℤ) × (Point → ℤ)) ∈ H.knotArcRelations w z → f c = 0) :
    H.KnotCurveHomology w z →+ A :=
  QuotientAddGroup.lift _ f fun c hc => hf c (AddSubgroup.mem_addSubgroupOf.mp hc)

@[simp]
theorem lift_mk {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles,
      (c : (Point → ℤ) × (Point → ℤ)) ∈ H.knotArcRelations w z → f c = 0)
    (c : H.arcCycles) : lift H w z f hf (mk H w z c) = f c :=
  (rfl)

variable (H w z) in
/-- The map from the knot complement to the closed manifold: a class of
{forward_lean}`KnotCurveHomology w z` is sent to the class of the same cycle in
{name}`CurveHomology`. -/
def toCurveHomology : H.KnotCurveHomology w z →+ H.CurveHomology :=
  lift H w z (CurveHomology.mk H) fun _ hc =>
    (CurveHomology.mk_eq_zero_iff H).mpr (H.knotArcRelations_le_arcRelations w z hc)

@[simp]
theorem toCurveHomology_mk (c : H.arcCycles) :
    toCurveHomology H w z (mk H w z c) = CurveHomology.mk H c :=
  (rfl)

/-- Every class of {name}`CurveHomology` comes from the knot complement. -/
theorem toCurveHomology_surjective : Function.Surjective (toCurveHomology H w z) := by
  intro a
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H a
  exact ⟨mk H w z c, rfl⟩

end KnotCurveHomology

end KnotCurveHomology

section Meridian

open scoped Classical in
/-- The meridian class $`\mu` of the knot: the class in {forward_lean}`KnotCurveHomology w z` of the
boundary of the region containing {lean}`z`. Every domain $`D` with $`n_z(D) - n_w(D) = 1` has
boundary of class $`\mu`
({forward}`TauCeti.HeegaardRegionSystem.knotMeridian_eq_mk_domainBoundary`). -/
noncomputable def knotMeridian (w z : Basepoint) : H.KnotCurveHomology w z :=
  KnotCurveHomology.mk H w z
    ⟨H.domainBoundary (Pi.single (H.basepoint z) 1), H.domainBoundary_mem_arcCycles _⟩

variable {H} {w z : Basepoint}

/-- *The boundary of a domain in the knot complement.* The boundary of every domain {lean}`D` has
class $`(n_z(D) - n_w(D)) \mu` in {forward_lean}`KnotCurveHomology w z`. -/
theorem KnotCurveHomology.mk_domainBoundary (D : Region → ℤ) :
    KnotCurveHomology.mk H w z ⟨H.domainBoundary D, H.domainBoundary_mem_arcCycles D⟩ =
      (D (H.basepoint z) - D (H.basepoint w)) • H.knotMeridian w z := by
  classical
  -- With `R_z` the region containing `z`, the domain `D - n_w(D) - (n_z(D) - n_w(D)) R_z` has
  -- multiplicity zero at `w` and at `z`, and the whole surface has no boundary.
  set k := D (H.basepoint z) - D (H.basepoint w) with hk
  rw [knotMeridian, ← map_zsmul, mk_eq_mk_iff, AddSubgroup.coe_zsmul]
  have hE := domainBoundary_mem_knotArcRelations (H := H) (w := w) (z := z)
    (D := D - D (H.basepoint w) • 1 - k • Pi.single (H.basepoint z) 1)
    (by by_cases h : H.basepoint w = H.basepoint z <;> simp [h, hk])
    (by simp [hk])
  have h1 : H.domainBoundary 1 = 0 := by simp
  rwa [map_sub, map_sub, map_zsmul, map_zsmul, h1, smul_zero, sub_zero] at hE

/-- The meridian is the class of the boundary of every domain {lean}`D` with $`n_z(D) - n_w(D) = 1`.
-/
theorem knotMeridian_eq_mk_domainBoundary {D : Region → ℤ}
    (hD : D (H.basepoint z) - D (H.basepoint w) = 1) :
    H.knotMeridian w z =
      KnotCurveHomology.mk H w z ⟨H.domainBoundary D, H.domainBoundary_mem_arcCycles D⟩ := by
  rw [KnotCurveHomology.mk_domainBoundary, hD, one_smul]

/-- When {lean}`w` and {lean}`z` lie in the same region, the meridian vanishes. -/
theorem knotMeridian_eq_zero_of_basepoint_eq (h : H.basepoint w = H.basepoint z) :
    H.knotMeridian w z = 0 := by
  classical
  have hμ := KnotCurveHomology.mk_domainBoundary (H := H) (w := w) (z := z)
    (Pi.single (H.basepoint z) 1)
  rwa [← knotMeridian, h, sub_self, zero_smul] at hμ

/-- The meridian bounds in the closed manifold: it maps to zero in {name}`CurveHomology`. -/
@[simp]
theorem KnotCurveHomology.toCurveHomology_knotMeridian :
    KnotCurveHomology.toCurveHomology H w z (H.knotMeridian w z) = 0 := by
  rw [knotMeridian, toCurveHomology_mk, CurveHomology.mk_eq_zero_iff]
  exact H.domainBoundary_mem_arcRelations _

/-- *The meridian spans the kernel.* A class of the knot complement vanishes in the closed
manifold exactly when it is a multiple of the meridian, as in the exact sequence
$`\mathbb{Z} \mu \to H_1(Y \setminus K) \to H_1(Y) \to 0`. -/
theorem KnotCurveHomology.ker_toCurveHomology :
    (KnotCurveHomology.toCurveHomology H w z).ker =
      AddSubgroup.zmultiples (H.knotMeridian w z) := by
  ext a
  obtain ⟨c, rfl⟩ := mk_surjective H w z a
  rw [AddMonoidHom.mem_ker, toCurveHomology_mk, CurveHomology.mk_eq_zero_iff,
    mem_arcRelations_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D (H.basepoint z) - D (H.basepoint w), ?_⟩
    rw [← mk_domainBoundary, mk_eq_mk_iff, ← neg_mem_iff, neg_sub]
    exact H.curveCycles_le_knotArcRelations w z hD
  · rintro ⟨k, hk⟩
    have h := congrArg (toCurveHomology H w z) hk
    rw [map_zsmul, toCurveHomology_knotMeridian, smul_zero, toCurveHomology_mk, eq_comm,
      CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff] at h
    exact h

/-- The sequence
$`\mathbb{Z} \to \operatorname{KnotCurveHomology}(w, z) \to \operatorname{CurveHomology}`,
$`k \mapsto k \mu`, is exact: the meridian spans the kernel of
{name (full := TauCeti.HeegaardRegionSystem.KnotCurveHomology.toCurveHomology)}`toCurveHomology`. -/
theorem KnotCurveHomology.exact_zmultiplesHom_toCurveHomology :
    Function.Exact (zmultiplesHom _ (H.knotMeridian w z)).toIntLinearMap
      (KnotCurveHomology.toCurveHomology H w z).toIntLinearMap := by
  intro a
  have := SetLike.ext_iff.mp (KnotCurveHomology.ker_toCurveHomology (H := H) (w := w) (z := z)) a
  rw [AddMonoidHom.mem_ker, ← AddSubgroup.range_zmultiplesHom, AddMonoidHom.mem_range] at this
  simpa using this

/-- The periodic Alexander values annihilate the meridian: a domain $`P` whose boundary is a
combination of whole curves has $`(n_z(P) - n_w(P)) \mu = 0`. -/
theorem zsmul_knotMeridian_eq_zero_of_mem_periodicAlexanderValues {k : ℤ}
    (hk : k ∈ H.periodicAlexanderValues w z) : k • H.knotMeridian w z = 0 := by
  obtain ⟨P, hα, hβ, rfl⟩ := mem_periodicAlexanderValues_iff.mp hk
  rw [← KnotCurveHomology.mk_domainBoundary, KnotCurveHomology.mk_eq_zero_iff]
  exact H.curveCycles_le_knotArcRelations w z (mem_curveCycles_iff.mpr (by simpa using ⟨hα, hβ⟩))

/-- *The order of the meridian.* When {lean}`w` and {lean}`z` lie in different regions, a multiple
$`k \mu` of the meridian vanishes exactly when {lean}`k` is a periodic Alexander value, the value
$`n_z - n_w` of a domain whose boundary is a combination of whole curves. -/
theorem zsmul_knotMeridian_eq_zero_iff (hwz : H.basepoint w ≠ H.basepoint z) {k : ℤ} :
    k • H.knotMeridian w z = 0 ↔ k ∈ H.periodicAlexanderValues w z := by
  classical
  refine ⟨fun h => ?_, zsmul_knotMeridian_eq_zero_of_mem_periodicAlexanderValues⟩
  rw [knotMeridian, ← map_zsmul, KnotCurveHomology.mk_eq_zero_iff, AddSubgroup.coe_zsmul,
    mem_knotArcRelations_iff] at h
  obtain ⟨D, hw, hz, hD⟩ := h
  rw [← map_zsmul, ← map_sub, mem_curveCycles_iff] at hD
  simp only [domainBoundary_apply] at hD
  refine mem_periodicAlexanderValues_iff.mpr ⟨_, hD.1, hD.2, ?_⟩
  simp [hw, hz, Ne.symm hwz]

/-- Multiples of the meridian whose coefficients differ by a periodic Alexander value agree. -/
theorem zsmul_knotMeridian_eq_zsmul_of_sub_mem {k l : ℤ}
    (hkl : k - l ∈ H.periodicAlexanderValues w z) :
    k • H.knotMeridian w z = l • H.knotMeridian w z := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← sub_zsmul]
  exact zsmul_knotMeridian_eq_zero_of_mem_periodicAlexanderValues hkl

/-- When {lean}`w` and {lean}`z` lie in different regions, two multiples $`k \mu` and $`l \mu` of
the meridian agree exactly when $`k - l` is a periodic Alexander value. -/
theorem zsmul_knotMeridian_eq_zsmul_iff (hwz : H.basepoint w ≠ H.basepoint z) {k l : ℤ} :
    k • H.knotMeridian w z = l • H.knotMeridian w z ↔ k - l ∈ H.periodicAlexanderValues w z := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← sub_zsmul, zsmul_knotMeridian_eq_zero_iff hwz]

/-- When {lean}`w` and {lean}`z` lie in different regions, the meridian has finite order exactly
when the periodic Alexander values do not vanish, that is, exactly when the relative Alexander
grading is only determined modulo a nonzero subgroup of $`\mathbb{Z}` and depends on the chosen
domain. -/
theorem isOfFinAddOrder_knotMeridian_iff (hwz : H.basepoint w ≠ H.basepoint z) :
    IsOfFinAddOrder (H.knotMeridian w z) ↔ H.periodicAlexanderValues w z ≠ ⊥ := by
  rw [← not_iff_not, ← injective_zsmul_iff_not_isOfFinAddOrder, not_not]
  refine ⟨fun h => (AddSubgroup.eq_bot_iff_forall _).mpr fun k hk => h ?_, fun h k l hkl => ?_⟩
  · simpa using (zsmul_knotMeridian_eq_zero_iff hwz).mpr hk
  · rw [← sub_eq_zero, ← AddSubgroup.mem_bot, ← h]
    exact (zsmul_knotMeridian_eq_zsmul_iff hwz).mp hkl

end Meridian

section Epsilon

variable (w z : Basepoint)

/-- The class $`\varepsilon(x, y)` in the knot complement: the class in
{forward_lean}`KnotCurveHomology w z` of any chain connecting {lean}`x` to {lean}`y` (see
{forward}`IsConnectingChain.knotEpsilon_eq`). -/
noncomputable def knotEpsilon (x y : H.Generator) : H.KnotCurveHomology w z :=
  KnotCurveHomology.mk H w z
    ⟨_, (H.exists_isConnectingChain x y).choose_spec.mem_arcCycles⟩

variable {H w z} {x y v : H.Generator} {D : Region → ℤ}

/-- $`\varepsilon(x, y)` is the class of every chain connecting {lean}`x` to {lean}`y`. -/
theorem IsConnectingChain.knotEpsilon_eq {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) :
    H.knotEpsilon w z x y = KnotCurveHomology.mk H w z ⟨c, hc.mem_arcCycles⟩ :=
  KnotCurveHomology.mk_eq_mk_iff.mpr <| H.curveCycles_le_knotArcRelations w z <|
    (H.exists_isConnectingChain x y).choose_spec.sub_mem_curveCycles hc

/-- $`\varepsilon(x, x) = 0`. -/
@[simp]
theorem knotEpsilon_self (x : H.Generator) : H.knotEpsilon w z x x = 0 := by
  rw [(isConnectingChain_self_iff.mpr (zero_mem H.curveCycles)).knotEpsilon_eq,
    KnotCurveHomology.mk_eq_zero_iff]
  exact zero_mem _

/-- The classes $`\varepsilon` are additive along a chain of generators:
$`\varepsilon(x, y) + \varepsilon(y, v) = \varepsilon(x, v)`. -/
@[simp]
theorem knotEpsilon_add_knotEpsilon (x y v : H.Generator) :
    H.knotEpsilon w z x y + H.knotEpsilon w z y v = H.knotEpsilon w z x v := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  obtain ⟨d, hd⟩ := H.exists_isConnectingChain y v
  rw [hc.knotEpsilon_eq, hd.knotEpsilon_eq, (hc.add hd).knotEpsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Exchanging the generators negates $`\varepsilon`: $`-\varepsilon(x, y) = \varepsilon(y, x)`. -/
@[simp]
theorem neg_knotEpsilon (x y : H.Generator) : -H.knotEpsilon w z x y = H.knotEpsilon w z y x :=
  neg_eq_of_add_eq_zero_right (by rw [knotEpsilon_add_knotEpsilon, knotEpsilon_self])

/-- The class in the knot complement refines the class of the closed diagram: $`\varepsilon(x, y)`
maps to $`\varepsilon(x, y)` in {name}`CurveHomology`. -/
@[simp]
theorem KnotCurveHomology.toCurveHomology_knotEpsilon (x y : H.Generator) :
    KnotCurveHomology.toCurveHomology H w z (H.knotEpsilon w z x y) = H.epsilon x y := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.knotEpsilon_eq, hc.epsilon_eq, toCurveHomology_mk]

/-- *Relative spin^c structures and multiplicities at the basepoints.* For every domain {lean}`D`
from {lean}`x` to {lean}`y`, $`\varepsilon(x, y) = (n_z(D) - n_w(D)) \mu`, the combinatorial
counterpart of Ozsváth and Szabó's formula
$`s_{w,z}(x) - s_{w,z}(y) = (n_z(\varphi) - n_w(\varphi)) \operatorname{PD}[\mu]` for a Whitney disk
$`\varphi`. -/
theorem IsDomainBetween.knotEpsilon_eq (hD : H.IsDomainBetween x y D) :
    H.knotEpsilon w z x y = (D (H.basepoint z) - D (H.basepoint w)) • H.knotMeridian w z := by
  rw [hD.isConnectingChain.knotEpsilon_eq, KnotCurveHomology.mk_domainBoundary]

/-- $`\varepsilon(x, y)` vanishes exactly when some domain with multiplicity zero at {lean}`w` and
at {lean}`z` connects {lean}`x` to {lean}`y`. -/
@[simp]
theorem knotEpsilon_eq_zero_iff :
    H.knotEpsilon w z x y = 0 ↔
      ∃ D, H.IsDomainBetween x y D ∧ D (H.basepoint w) = 0 ∧ D (H.basepoint z) = 0 := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.knotEpsilon_eq, KnotCurveHomology.mk_eq_zero_iff, mem_knotArcRelations_iff]
  exact ⟨fun ⟨D, hw, hz, h⟩ => ⟨D, hc.isDomainBetween_of_sub_mem_curveCycles h, hw, hz⟩,
    fun ⟨D, hD, hw, hz⟩ => ⟨D, hw, hz, hc.sub_mem_curveCycles hD.isConnectingChain⟩⟩

/-- *The class in the knot complement is the Alexander grading times the meridian.* When some domain
joins {lean}`x` to {lean}`y`, that is, when $`\varepsilon(x, y)` vanishes in {name}`CurveHomology`,
$`\varepsilon(x, y) = A(x, y) \mu` for the relative Alexander grading $`A`. -/
theorem knotEpsilon_eq_relativeAlexanderGrading_smul (h : H.epsilon x y = 0) :
    H.knotEpsilon w z x y = H.relativeAlexanderGrading w z x y • H.knotMeridian w z := by
  obtain ⟨D, hD⟩ := epsilon_eq_zero_iff.mp h
  rw [hD.knotEpsilon_eq]
  exact zsmul_knotMeridian_eq_zsmul_of_sub_mem <|
    QuotientAddGroup.eq_iff_sub_mem.mp (hD.coe_relativeAlexanderGrading_eq (w := w) (z := z)).symm

/-- When {lean}`w` and {lean}`z` lie in different regions, a class $`\varepsilon(x, y) = k \mu`
determines the relative Alexander grading modulo the periodic Alexander values: $`A(x, y) \equiv k`.
Such generators are joined by a domain, since $`\varepsilon(x, y)` then vanishes in
{name}`CurveHomology`. -/
theorem coe_relativeAlexanderGrading_eq_of_knotEpsilon_eq (hwz : H.basepoint w ≠ H.basepoint z)
    {k : ℤ} (hk : H.knotEpsilon w z x y = k • H.knotMeridian w z) :
    (H.relativeAlexanderGrading w z x y : ℤ ⧸ H.periodicAlexanderValues w z) = k := by
  have h : H.epsilon x y = 0 := by
    rw [← KnotCurveHomology.toCurveHomology_knotEpsilon (w := w) (z := z), hk, map_zsmul,
      KnotCurveHomology.toCurveHomology_knotMeridian, smul_zero]
  rw [knotEpsilon_eq_relativeAlexanderGrading_smul h, zsmul_knotMeridian_eq_zsmul_iff hwz] at hk
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hk

/-- When {lean}`w` and {lean}`z` lie in different regions and the periodic Alexander values vanish,
a class $`\varepsilon(x, y) = k \mu` determines the relative Alexander grading $`A(x, y) = k`. -/
theorem relativeAlexanderGrading_eq_of_knotEpsilon_eq (hwz : H.basepoint w ≠ H.basepoint z)
    (hA : H.periodicAlexanderValues w z = ⊥) {k : ℤ}
    (hk : H.knotEpsilon w z x y = k • H.knotMeridian w z) :
    H.relativeAlexanderGrading w z x y = k := by
  have h := coe_relativeAlexanderGrading_eq_of_knotEpsilon_eq hwz hk
  rwa [QuotientAddGroup.eq_iff_sub_mem, hA, AddSubgroup.mem_bot, sub_eq_zero] at h

section Hat

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}

/-- *The hat differential preserves the class in the knot complement.* A domain counted by the hat
differential avoids {lean}`w` and {lean}`z`, so it joins generators {lean}`x`, {lean}`y` with
$`\varepsilon(x, y) = 0`. -/
theorem knotEpsilon_eq_zero_of_mem_hatDomains (hD : D ∈ H.hatDomains χ x y) :
    H.knotEpsilon w z x y = 0 := by
  obtain ⟨hD, hb, -⟩ := mem_hatDomains_iff.mp hD
  rw [hD.knotEpsilon_eq, hb, hb, sub_self, zero_smul]

/-- A nonzero coefficient of the hat differential joins generators with the same class in the
knot complement. -/
theorem knotEpsilon_eq_zero_of_hatCoefficient_ne_zero (h : H.hatCoefficient χ x y ≠ 0) :
    H.knotEpsilon w z x y = 0 :=
  have ⟨_, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero h
  knotEpsilon_eq_zero_of_mem_hatDomains hD

end Hat

end Epsilon

end HeegaardRegionSystem

end TauCeti
