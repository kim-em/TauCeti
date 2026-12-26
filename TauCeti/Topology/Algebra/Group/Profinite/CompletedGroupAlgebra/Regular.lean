/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Regular
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.Topology.Algebra.Group.Profinite.CentralPadicInt
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.Algebra.Module.Torsion.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular elements of completed group algebras over a central open subgroup

Let $`P` be an open subgroup of finite index of a topological group $`\Gamma`, contained in the
centre of $`\Gamma`. Then the completed group algebra $`R[[P]]` is commutative, its image in
$`R[[\Gamma]]` is central ({name}`TauCeti.completedGroupAlgebra.range_map_le_center`), so
$`R[[\Gamma]]` is an $`R[[P]]`-algebra ({name}`TauCeti.completedGroupAlgebra.algebraOfLeCenter`),
and $`R[[\Gamma]]` is a free $`R[[P]]`-module of rank $`[\Gamma : P]`
({name}`TauCeti.completedGroupAlgebra.free_of_isOpen`). So $`R[[\Gamma]]` is an algebra, finite and
free, over the commutative ring $`R[[P]]`, and when $`R[[P]]` is a domain the results of
{module}`TauCeti.RingTheory.IntegralClosure.IsIntegral.Regular` apply to every element of
$`R[[\Gamma]]`:

* an element $`x` of $`R[[\Gamma]]` is left regular exactly when some nonzero $`c \in R[[P]]` is a
  left multiple $`a \cdot x` of $`x`, and right regular exactly when some nonzero $`c` is a right
  multiple $`x \cdot a`;
* left and right regularity agree in $`R[[\Gamma]]`.

Equivalently, after base change to the fraction field $`K` of $`R[[P]]`, $`R[[\Gamma]]` embeds in
the finite-dimensional $`K`-algebra $`K \otimes_{R[[P}]] R[[\Gamma]]`, and the regular elements of
$`R[[\Gamma]]` are exactly those that become units there.

The case of interest is a finite-by-$`\mathbb{Z}_p` profinite group: the quotient $`G / J` of a
profinite group $`G` with $`G / H \cong \mathbb{Z}_p` by a normal subgroup $`J \le H` of $`G` open
in $`H`. It has an open central subgroup $`\Pi \cong \mathbb{Z}_p`
({name}`TauCeti.exists_openSubgroup_quotient_le_center`), whose completed group algebra
$`O[[\Pi]] \cong O[[T]]` is a domain for every complete noetherian local domain $`O` in which $`p`
is not a unit, for instance $`O = \mathbb{Z}_p` or $`O = \mathbb{F}_p`
({name}`TauCeti.completedGroupAlgebra.isDomain_of_continuousMulEquiv`). So left and right regularity
agree in $`O[[G / J]]`
({forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_quotient`). For
$`O = \mathbb{F}_p` this is the left-right symmetry of Coates, Fukaya, Kato, Sujatha and Venjakob's
criteria for membership in the canonical Ore set, which they derive from the finite-dimensional
algebra $`V(G/J) = R(\Pi) \otimes_{\Omega(\Pi)} \Omega(G/J)`.

Over a finite field $`k` of characteristic $`p`, the algebra $`k[[\Pi]] \cong k[[T]]` is moreover an
infinite domain with finite quotients
({name}`TauCeti.completedGroupAlgebra.hasFiniteQuotients_of_continuousMulEquiv`), so a finitely
generated $`k[[\Pi]]`-module is torsion exactly when it is finite. Hence an element $`x` of
$`k[[G / J]]` is right regular exactly when the cyclic left module $`k[[G / J]] / k[[G / J]] x` is
finite, and left regular exactly when the cyclic right module $`k[[G / J]] / x k[[G / J]]` is. For
$`k = \mathbb{F}_p` and $`x = \psi_J(f)`, the image of $`f \in \Lambda(G)` in $`\Omega(G/J)`, these
are the equivalences (iii) ⇔ (iv) of CFKSV's Lemma 2.1 and the corresponding right-handed criteria
of their Lemma 2.2.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_exists_mul_eq_map`,
  {forward}`TauCeti.completedGroupAlgebra.isRightRegular_iff_exists_mul_eq_map`: regularity in
  $`R[[\Gamma]]` is divisibility of a nonzero element of $`R[[P]]`, for $`P` open and central with
  $`R[[P]]` a domain.
* {forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_of_le_center`: left and
  right regularity agree in $`R[[\Gamma]]`.
* {forward}`TauCeti.completedGroupAlgebra.includeRight_injective_of_le_center`: $`R[[\Gamma]]`
  embeds in its base change to a localization of $`R[[P]]` at non-zero-divisors.
* {forward}`TauCeti.completedGroupAlgebra.isUnit_includeRight_iff_isLeftRegular`,
  {forward}`TauCeti.completedGroupAlgebra.isUnit_includeRight_iff_isRightRegular`: an element of
  $`R[[\Gamma]]` becomes a unit of $`K \otimes_{R[[P}]] R[[\Gamma]]` exactly when it is regular.
* {forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_quotient`: left and right
  regularity agree in $`O[[G / J]]` for a finite-by-$`\mathbb{Z}_p` quotient $`G / J`.
* {forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_finite_quotient_of_le_center`,
  {forward}`TauCeti.completedGroupAlgebra.isRightRegular_iff_finite_quotient_of_le_center`: when
  $`R[[P]]` is moreover infinite with finite quotients, regularity in $`R[[\Gamma]]` is finiteness
  of a cyclic quotient.
* {forward}`TauCeti.completedGroupAlgebra.isRightRegular_iff_finite_quotient_span_quotient`,
  {forward}`TauCeti.completedGroupAlgebra.isLeftRegular_iff_finite_quotient_span_op_quotient`: over
  a finite field $`k` of characteristic $`p`, $`k[[G / J]] / k[[G / J]] x` is finite exactly when
  $`x` is right regular, and $`k[[G / J]] / x k[[G / J]]` exactly when $`x` is left regular.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The $`\operatorname{GL}_2` main
  conjecture for elliptic curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2,
  equations (5)–(6) and Lemmas 2.1–2.2.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace TauCeti.completedGroupAlgebra

section Central

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {P : Subgroup Γ}

variable [SeparatelyContinuousMul Γ]

/-- The setup shared by the regularity criteria: a central subgroup {lean}`P` is commutative, and
for {lean}`P` open of finite index every $`x \in R[[\Gamma]]` is integral over $`R[[P]]` and
$`R[[\Gamma]]` is torsion-free over $`R[[P]]`. -/
private theorem exists_isIntegral_and_isTorsionFree (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) (x : completedGroupAlgebra R Γ) :
    ∃ h : IsMulCommutative P, haveI := h; letI := algebraOfLeCenter R hc
      IsIntegral (completedGroupAlgebra R P) x ∧
        Module.IsTorsionFree (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) := by
  have hP' : IsMulCommutative P :=
    .of_setLike_mul_comm fun a _ b hb ↦ (Subgroup.mem_center_iff.mp (hc hb) a)
  exact ⟨hP', (isIntegral_algebraOfLeCenter R hP hc).isIntegral x,
    isTorsionFree_algebraOfLeCenter R hP hc⟩

/-- *Left regularity in a completed group algebra.* Let {lean}`P` be an open central subgroup of
finite index of {lean}`Γ` whose completed group algebra $`R[[P]]` is a domain. An element {lean}`x`
of $`R[[\Gamma]]` is left regular exactly when some nonzero $`c \in R[[P]]` is a left multiple of
{lean}`x`: $`a \cdot x = c` for some $`a \in R[[\Gamma]]`. -/
theorem isLeftRegular_iff_exists_mul_eq_map (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsLeftRegular x ↔ ∃ c : completedGroupAlgebra R P, c ≠ 0 ∧
      ∃ a : completedGroupAlgebra R Γ, a * x = map R P.subtype P.continuous_subtype c := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isLeftRegular_iff_exists_mul_eq_algebraMap

/-- *Right regularity in a completed group algebra.* Let {lean}`P` be an open central subgroup of
finite index of {lean}`Γ` whose completed group algebra $`R[[P]]` is a domain. An element {lean}`x`
of $`R[[\Gamma]]` is right regular exactly when some nonzero $`c \in R[[P]]` is a right multiple of
{lean}`x`: $`x \cdot a = c` for some $`a \in R[[\Gamma]]`. -/
theorem isRightRegular_iff_exists_mul_eq_map (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsRightRegular x ↔ ∃ c : completedGroupAlgebra R P, c ≠ 0 ∧
      ∃ a : completedGroupAlgebra R Γ, x * a = map R P.subtype P.continuous_subtype c := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isRightRegular_iff_exists_mul_eq_algebraMap

/-- *Left and right regularity agree* in the completed group algebra $`R[[\Gamma]]` of a group with
an open central subgroup {lean}`P` of finite index whose completed group algebra $`R[[P]]` is a
domain. -/
theorem isLeftRegular_iff_isRightRegular_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) : IsLeftRegular x ↔ IsRightRegular x := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isLeftRegular_iff_isRightRegular

open Algebra.TensorProduct

variable (R) in
/-- *$`R[[\Gamma]]` embeds in its base change to a localization of $`R[[P]]`.* For an open central
subgroup {lean}`P` of finite index and a localization {lean}`K` of $`R[[P]]` at a submonoid
{lean}`S` of non-zero-divisors, such as its fraction field, $`a \mapsto 1 \otimes a` is injective
from $`R[[\Gamma]]` to $`K \otimes_{R[[P}]] R[[\Gamma]]`. -/
theorem includeRight_injective_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [CommRing K]
    [Algebra (completedGroupAlgebra R P) K] {S : Submonoid (completedGroupAlgebra R P)}
    [IsLocalization S K] (hS : S ≤ nonZeroDivisors (completedGroupAlgebra R P)) :
    letI := algebraOfLeCenter R hc
    Function.Injective (includeRight : completedGroupAlgebra R Γ →ₐ[completedGroupAlgebra R P]
      K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact Module.IsTorsionFree.mk_one_injective_of_isLocalization K hS

/-- *Units of the generic fibre and left regularity.* For an open central subgroup {lean}`P` of
finite index and a fraction field {lean}`K` of $`R[[P]]`, an element {lean}`x` of $`R[[\Gamma]]`
becomes a unit of $`K \otimes_{R[[P}]] R[[\Gamma]]` exactly when it is left regular. -/
theorem isUnit_includeRight_iff_isLeftRegular (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [Field K]
    [Algebra (completedGroupAlgebra R P) K] [IsFractionRing (completedGroupAlgebra R P) K]
    (x : completedGroupAlgebra R Γ) :
    letI := algebraOfLeCenter R hc
    IsUnit (includeRight x : K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) ↔
      IsLeftRegular x := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact ((isIntegral_algebraOfLeCenter R hP hc).isIntegral x).isUnit_includeRight_iff_isLeftRegular
    K

/-- *Units of the generic fibre and right regularity.* For an open central subgroup {lean}`P` of
finite index and a fraction field {lean}`K` of $`R[[P]]`, an element {lean}`x` of $`R[[\Gamma]]`
becomes a unit of $`K \otimes_{R[[P}]] R[[\Gamma]]` exactly when it is right regular. -/
theorem isUnit_includeRight_iff_isRightRegular (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [Field K]
    [Algebra (completedGroupAlgebra R P) K] [IsFractionRing (completedGroupAlgebra R P) K]
    (x : completedGroupAlgebra R Γ) :
    letI := algebraOfLeCenter R hc
    IsUnit (includeRight x : K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) ↔
      IsRightRegular x := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact ((isIntegral_algebraOfLeCenter R hP hc).isIntegral x).isUnit_includeRight_iff_isRightRegular
    K

/-- *Left regularity and finite cyclic quotients.* Let {lean}`P` be an open central subgroup of
finite index of {lean}`Γ` whose completed group algebra $`R[[P]]` is an infinite domain with finite
quotients, such as $`\mathbb{F}_q[[\mathbb{Z}_p]] \cong \mathbb{F}_q[[T]]`. An element {lean}`x` of
$`R[[\Gamma]]` is left regular exactly when the cyclic left module $`R[[\Gamma]] / R[[\Gamma]] x` is
finite. -/
theorem isLeftRegular_iff_finite_quotient_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    [Infinite (completedGroupAlgebra R P)] [Ring.HasFiniteQuotients (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsLeftRegular x ↔
      Finite (completedGroupAlgebra R Γ ⧸ Submodule.span (completedGroupAlgebra R Γ) {x}) := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  have : Module.Finite (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
    finite_of_isOpen R hP
  exact isLeftRegular_iff_finite_quotient (completedGroupAlgebra R P) x

/-- *Right regularity and finite cyclic quotients.* Let {lean}`P` be an open central subgroup of
finite index of {lean}`Γ` whose completed group algebra $`R[[P]]` is an infinite domain with finite
quotients, such as $`\mathbb{F}_q[[\mathbb{Z}_p]] \cong \mathbb{F}_q[[T]]`. An element {lean}`x` of
$`R[[\Gamma]]` is right regular exactly when the cyclic right module $`R[[\Gamma]] / x R[[\Gamma]]`
is finite. -/
theorem isRightRegular_iff_finite_quotient_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    [Infinite (completedGroupAlgebra R P)] [Ring.HasFiniteQuotients (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsRightRegular x ↔
      Finite (completedGroupAlgebra R Γ ⧸ Submodule.span (completedGroupAlgebra R Γ)ᵐᵒᵖ {x}) := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  have : Module.Finite (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
    finite_of_isOpen R hP
  exact isRightRegular_iff_finite_quotient (completedGroupAlgebra R P) x

end Central

section PadicInt

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
  [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- *Left and right regularity agree in $`O[[G / J]]`.* Let {lean}`G` be a profinite group,
{lean}`H` a normal subgroup with $`G / H \cong \mathbb{Z}_p`, and $`J \le H` a normal subgroup of
{lean}`G` that is open in {lean}`H`. Over a complete noetherian local domain {lean}`O` in which
{lean}`p` is not a unit, such as $`\mathbb{Z}_p` or $`\mathbb{F}_p`, an element of the completed
group algebra $`O[[G / J]]` is left regular exactly when it is right regular. -/
theorem isLeftRegular_iff_isRightRegular_quotient (hp : (p : O) ∈ maximalIdeal O) {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {H : Subgroup G} [H.Normal] (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p])
    {J : Subgroup G} [J.Normal] (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H))
    (x : completedGroupAlgebra O (G ⧸ J)) : IsLeftRegular x ↔ IsRightRegular x := by
  obtain ⟨P, -, e', hc, -⟩ := exists_openSubgroup_quotient_le_center e hJH hJ
  have := isDomain_of_continuousMulEquiv hp e'
  exact isLeftRegular_iff_isRightRegular_of_le_center P.isOpen hc x

end PadicInt

section FiniteField

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {H : Subgroup G} [H.Normal] {J : Subgroup G} [J.Normal]

/-- The finite-by-$`\mathbb{Z}_p` quotient $`G / J` has an open central subgroup $`P` of finite
index whose completed group algebra $`k[[P]] \cong k[[T]]` over the finite field {lean}`k` is an
infinite domain with finite quotients: the hypotheses of
{name}`isLeftRegular_iff_finite_quotient_of_le_center`. -/
private theorem exists_le_center_hasFiniteQuotients (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p])
    (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H)) :
    ∃ P : OpenSubgroup (G ⧸ J), P.toSubgroup ≤ Subgroup.center (G ⧸ J) ∧
      ∃ _ : IsMulCommutative P.toSubgroup, IsDomain (completedGroupAlgebra k P) ∧
        Infinite (completedGroupAlgebra k P) ∧
          Ring.HasFiniteQuotients (completedGroupAlgebra k P) := by
  obtain ⟨P, -, e', hc, -⟩ := exists_openSubgroup_quotient_le_center e hJH hJ
  have : IsMulCommutative P.toSubgroup :=
    .of_setLike_mul_comm fun a _ b hb ↦ (Subgroup.mem_center_iff.mp (hc hb) a)
  have hp : (p : k) ∈ maximalIdeal k := by simp
  exact ⟨P, hc, this, isDomain_of_continuousMulEquiv hp e', infinite_of_continuousMulEquiv hp e',
    hasFiniteQuotients_of_continuousMulEquiv e'⟩

/-- *Finite cyclic quotients of $`\Omega(G / J)`, on the left.* Let {lean}`G` be a profinite group,
{lean}`H` a normal subgroup with $`G / H \cong \mathbb{Z}_p`, and $`J \le H` a normal subgroup of
{lean}`G` that is open in {lean}`H`. Over a finite field {lean}`k` of characteristic {lean}`p`, the
cyclic left module $`k[[G / J]] / k[[G / J]] x` is finite exactly when right multiplication by
{lean}`x` is injective. For $`k = \mathbb{F}_p` this is the equivalence (iii) ⇔ (iv) of
Coates–Fukaya–Kato–Sujatha–Venjakob's criterion for membership in the canonical Ore set, applied to
$`x = \psi_J(f)`. -/
theorem isRightRegular_iff_finite_quotient_span_quotient (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p])
    (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H)) (x : completedGroupAlgebra k (G ⧸ J)) :
    IsRightRegular x ↔ Finite (completedGroupAlgebra k (G ⧸ J) ⧸
      Submodule.span (completedGroupAlgebra k (G ⧸ J)) {x}) := by
  obtain ⟨P, hc, _, _, _, _⟩ := exists_le_center_hasFiniteQuotients (k := k) e hJH hJ
  rw [← isLeftRegular_iff_isRightRegular_of_le_center P.isOpen hc]
  exact isLeftRegular_iff_finite_quotient_of_le_center P.isOpen hc x

/-- *Finite cyclic quotients of $`\Omega(G / J)`, on the right.* Let {lean}`G` be a profinite group,
{lean}`H` a normal subgroup with $`G / H \cong \mathbb{Z}_p`, and $`J \le H` a normal subgroup of
{lean}`G` that is open in {lean}`H`. Over a finite field {lean}`k` of characteristic {lean}`p`, the
cyclic right module $`k[[G / J]] / x k[[G / J]]` is finite exactly when left multiplication by
{lean}`x` is injective. For $`k = \mathbb{F}_p` this is the right-handed criterion of
Coates–Fukaya–Kato–Sujatha–Venjakob for membership in the canonical Ore set, applied to
$`x = \psi_J(f)`. -/
theorem isLeftRegular_iff_finite_quotient_span_op_quotient (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p])
    (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H)) (x : completedGroupAlgebra k (G ⧸ J)) :
    IsLeftRegular x ↔ Finite (completedGroupAlgebra k (G ⧸ J) ⧸
      Submodule.span (completedGroupAlgebra k (G ⧸ J))ᵐᵒᵖ {x}) := by
  obtain ⟨P, hc, _, _, _, _⟩ := exists_le_center_hasFiniteQuotients (k := k) e hJH hJ
  rw [isLeftRegular_iff_isRightRegular_of_le_center P.isOpen hc]
  exact isRightRegular_iff_finite_quotient_of_le_center P.isOpen hc x

end FiniteField

end TauCeti.completedGroupAlgebra
