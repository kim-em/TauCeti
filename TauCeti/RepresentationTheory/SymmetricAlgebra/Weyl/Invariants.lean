/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.Hyperplane.Jacobian
public import TauCeti.RepresentationTheory.SymmetricAlgebra.RegularEigenvector
public import TauCeti.RepresentationTheory.Weyl.Reflections
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial invariants, degrees, and Jacobian of a Weyl group

Let $`P : \operatorname{RootPairing}(\iota, R, M, N)` be a root pairing. Under the contragredient
action, the {name}`Representation.dual` of {name}`RootPairing.weylGroupRootRep` of $`P`, of
{name}`RootPairing.weylGroup` of $`P` on {name}`Module.Dual` of $`M` over $`R`, the symmetric
algebra {name}`SymmetricAlgebra` over $`R` of {name}`Module.Dual` of $`M` over $`R` is the algebra
of polynomial functions on the weight space $`M`. Combining the reflection geometry of
{name}`RootPairing.weylGroupRootRep` of $`P` with the Chevalley–Shephard–Todd theorem, the Molien
degree identities, and the hyperplane Jacobian formula yields the invariant theory of finite Weyl
groups:

* *No degree-one invariants for root systems*
  ({forward (full := RootPairing.two_le_of_injective_aeval_weylGroupRootRep_dual)}`two_le_of_injective_aeval_weylGroupRootRep_dual`,
  {forward (full := RootPairing.card_filter_eq_one_eq_zero_of_injective_aeval_weylGroupRootRep_dual)}`card_filter_eq_one_eq_zero_of_injective_aeval_weylGroupRootRep_dual`):
  over an integral domain $`R` with $`2 \ne 0`, when {name}`RootPairing.IsRootSystem` of $`P` holds,
  every algebraically independent homogeneous invariant in $`\operatorname{Sym}(M^*)^W` has degree
  at least $`2` (and hence none has degree $`1`).
* *Chevalley's theorem*
  ({forward (full := RootPairing.exists_bijective_aeval_weylGroupRootRep_dual)}`exists_bijective_aeval_weylGroupRootRep_dual`,
  {forward (full := RootPairing.exists_bijective_aeval_weylGroupRootRep_dual_of_base)}`exists_bijective_aeval_weylGroupRootRep_dual_of_base`):
  over a field $`K` with $`2 \ne 0`, when $`M` is finite-dimensional and {name}`Nat.card` of
  {name}`RootPairing.weylGroup` of $`P` is nonzero in $`K`, the invariant subalgebra
  $`\operatorname{Sym}(M^*)^W` is a polynomial algebra on $`\operatorname{finrank}(K, M)`
  homogeneous invariants of positive degree. Over a field of characteristic zero with $`M`
  finite-dimensional, a base $`b` of a finite reduced crystallographic pairing suffices.
* *Rank and degree-one invariants*
  ({forward (full := RootPairing.natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual)}`natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual`,
  {forward (full := RootPairing.card_filter_eq_one_of_bijective_aeval_weylGroupRootRep_dual)}`card_filter_eq_one_of_bijective_aeval_weylGroupRootRep_dual`):
  over a field $`K`, for a finite Weyl group {name}`RootPairing.weylGroup` of $`P`, any polynomial
  generating system of $`\operatorname{Sym}(M^*)^W` has $`\operatorname{finrank}(K, M)` members;
  when $`2 \ne 0` in $`K` and $`M` is finite-dimensional, any finite homogeneous basic invariant
  system has
  $`\operatorname{finrank}(K, M) - \operatorname{finrank}(K, \operatorname{rootSpan}(P, K))` members
  of degree $`1`.
* *Inertia groups of coroot hyperplanes*
  ({forward (full := RootPairing.mem_dual_inertia_coroot'_iff)}`mem_dual_inertia_coroot'_iff`,
  {forward (full := RootPairing.natCard_inertia_coroot'_weylGroup)}`natCard_inertia_coroot'_weylGroup`):
  over a field $`K` with $`2 \ne 0`, when {name}`RootPairing.flip` of $`P` is reduced, the inertia
  group in {name}`RootPairing.weylGroup` of $`P` of the ideal
  $`(\iota(\operatorname{coroot}'(P, \alpha)))` in $`\operatorname{Sym}(M^*)` is
  $`\{1, \operatorname{ofIdx}(P, \alpha)\}`, of order $`2`.
* *Degrees and exponents*
  ({forward (full := RootPairing.prod_eq_natCard_weylGroup_of_bijective_aeval_weylGroupRootRep_dual)}`prod_eq_natCard_weylGroup_of_bijective_aeval_weylGroupRootRep_dual`,
  {forward (full := RootPairing.sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual)}`sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual`,
  {forward (full := RootPairing.sum_eq_finrank_add_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual)}`sum_eq_finrank_add_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual`):
  over a field $`K` of characteristic zero with $`M` finite-dimensional, for a finite
  {name}`RootPairing.weylGroup` of $`P`, the product of the degrees $`d(k)` of a finite homogeneous
  basic invariant system is $`|W|`; given a base $`b` of a finite reduced crystallographic pairing,
  the sum of the exponents $`d(k) - 1` is the number of positive roots $`|\Phi^+|`, and
  $`\sum_k d(k) = \dim M + |\Phi^+|`.
* *Weyl Jacobian and regular eigenvectors*
  ({forward (full := RootPairing.exists_jacobian_eq_algebraMap_mul_prod_posRootsFinset)}`exists_jacobian_eq_algebraMap_mul_prod_posRootsFinset`,
  {forward (full := RootPairing.lift_jacobian_eq_zero_iff_not_isRegularWeight)}`lift_jacobian_eq_zero_iff_not_isRegularWeight`,
  {forward (full := RootPairing.lift_jacobian_ne_zero_iff_isRegularWeight)}`lift_jacobian_ne_zero_iff_isRegularWeight`,
  {forward (full := RootPairing.charpoly_weylGroupRootRep_of_isRegularWeight_of_smul_eq)}`charpoly_weylGroupRootRep_of_isRegularWeight_of_smul_eq`):
  over a field $`K` of characteristic zero with $`M` finite-dimensional, for a finite reduced
  crystallographic pairing with a base $`b`, a {name}`RootPairing.Base` of $`P`,, up to a nonzero
  scalar the Jacobian of a finite homogeneous basic invariant system is the product
  $`\prod_{\alpha \in \Phi^+} \alpha^\vee` of the positive coroots; it is nonzero at $`x \in M`
  precisely when $`x` is a regular weight, and at any regular eigenvector of $`w` with unit
  eigenvalue $`c`, the characteristic polynomial of $`w` on $`M` is
  $`\prod_k \left(X - (c^{-1})^{d(k) - 1}\right)`.

## References

* C. Chevalley, _Invariants of finite groups generated by reflections_, Amer. J. Math. *77*
  (1955), 778–782.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Ch. V, §5, Theorems 3 and 4; §6,
  Proposition 3.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  §§3.5, 3.7, 3.9, 3.13, and 3.17.
* T. A. Springer, _Regular elements of finite reflection groups_, Invent. Math. *25* (1974),
  159–198, §4.
-/

public section

open SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra

namespace RootPairing

section Domain

variable {ι R M N κ : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- *Every algebraically independent homogeneous invariant of a root system has degree at least
$`2`*, over an integral domain with $`2 \ne 0`, so every basic-invariant exponent {lean}`d k - 1` is
positive. -/
theorem two_le_of_injective_aeval_weylGroupRootRep_dual
    [P.IsRootSystem]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra R (Module.Dual R M)) ∈
      homogeneousSubmodule R (Module.Dual R M) (d k))
    (hinj : Function.Injective (MvPolynomial.aeval (R := R) f)) (k : κ) :
    2 ≤ d k :=
  P.weylGroupRootRep.dual.two_le_of_injective_aeval_symmetricAlgebraInvariants
    (by rw [P.invariants_weylGroupRootRep_dual, rootSpan, IsRootSystem.span_root_eq_top,
      Submodule.dualAnnihilator_top])
    hf hinj k

/-- Over an integral domain with $`2 \ne 0`, when the roots span {lean}`M` ({lean}`P.IsRootSystem`),
no algebraically independent homogeneous invariant of $`\operatorname{Sym}(M^*)^W` has degree $`1`.
-/
theorem card_filter_eq_one_eq_zero_of_injective_aeval_weylGroupRootRep_dual
    [P.IsRootSystem] [Fintype κ]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra R (Module.Dual R M)) ∈
      homogeneousSubmodule R (Module.Dual R M) (d k))
    (hinj : Function.Injective (MvPolynomial.aeval (R := R) f)) :
    Finset.card {k : κ | d k = 1} = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
    have := P.two_le_of_injective_aeval_weylGroupRootRep_dual hf hinj k
    omega

end Domain

section Field

variable {ι K M N κ : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

/-- Membership in the inertia group of the ideal $`(\iota(\operatorname{coroot}'(P, \alpha)))` of
$`\operatorname{Sym}(M^*)` in {lean}`P.weylGroup`: over a field with $`2 \ne 0` when {lean}`P.flip`
is reduced, its elements are $`1` and {lean}`weylGroup.ofIdx P α`. -/
theorem mem_dual_inertia_coroot'_iff [NeZero (2 : K)] [P.flip.IsReduced]
    (α : ι) (w : P.weylGroup) :
    letI := P.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
    w ∈ (Ideal.span {SymmetricAlgebra.ι K (Module.Dual K M) (P.coroot' α)}).inertia P.weylGroup ↔
      w = 1 ∨ w = weylGroup.ofIdx P α := by
  let _ := P.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
  exact P.weylGroupRootRep.mem_dual_inertia_span_singleton_ι_iff_le_fixedSubmodule.trans
    P.ker_coroot'_le_fixedSubmodule_weylGroupRootRep_iff

/-- *The inertia group of a coroot hyperplane ideal in {lean}`P.weylGroup` has order $`2`*, over a
field with $`2 \ne 0` when {lean}`P.flip` is reduced. -/
theorem natCard_inertia_coroot'_weylGroup [NeZero (2 : K)] [P.flip.IsReduced] (α : ι) :
    letI := P.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
    Nat.card
      ((Ideal.span {SymmetricAlgebra.ι K (Module.Dual K M) (P.coroot' α)}).inertia P.weylGroup) =
      2 := by
  let _ := P.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
  have hset : ((Ideal.span {SymmetricAlgebra.ι K (Module.Dual K M) (P.coroot' α)}).inertia
      P.weylGroup : Set P.weylGroup) = {1, weylGroup.ofIdx P α} :=
    Set.ext (P.mem_dual_inertia_coroot'_iff α)
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset,
    Set.ncard_pair (weylGroup.ofIdx_ne_one P α).symm]

/-- *Chevalley's theorem for the Weyl group.* If $`2 \ne 0` in {lean}`K`, {lean}`M` is
finite-dimensional, and {lean}`Nat.card P.weylGroup` is nonzero in {lean}`K` (so {lean}`P.weylGroup`
is finite), then the $`W`-invariant polynomial functions $`\operatorname{Sym}(M^*)^W` form a
polynomial algebra on $`\operatorname{finrank}(K, M)` homogeneous invariants of positive degree. -/
theorem exists_bijective_aeval_weylGroupRootRep_dual
    [NeZero (2 : K)] [FiniteDimensional K M] (hcard : (Nat.card P.weylGroup : K) ≠ 0) :
    ∃ f : Fin (Module.finrank K M) → P.weylGroupRootRep.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d, 0 < d ∧
        (f i : SymmetricAlgebra K (Module.Dual K M)) ∈
          homogeneousSubmodule K (Module.Dual K M) d) ∧
        Function.Bijective (MvPolynomial.aeval (R := K) f) := by
  have : Finite P.weylGroup := Nat.finite_of_card_ne_zero fun h ↦ hcard (by simp [h])
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  have hcard' : (Fintype.card P.weylGroup : K) ≠ 0 := by
    rwa [← Nat.card_eq_fintype_card]
  let _ : Invertible (Fintype.card P.weylGroup : K) := invertibleOfNonzero hcard'
  exact P.weylGroupRootRep
    |>.exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_eq_top
      P.pseudoreflectionSubgroup_weylGroupRootRep_eq_top

/-- *Chevalley's theorem in characteristic zero* for a finite reduced crystallographic root
pairing on a finite-dimensional space {lean}`M` with a base. -/
theorem exists_bijective_aeval_weylGroupRootRep_dual_of_base
    [CharZero K] [FiniteDimensional K M] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) :
    ∃ f : Fin (Module.finrank K M) → P.weylGroupRootRep.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d, 0 < d ∧
        (f i : SymmetricAlgebra K (Module.Dual K M)) ∈
          homogeneousSubmodule K (Module.Dual K M) d) ∧
        Function.Bijective (MvPolynomial.aeval (R := K) f) := by
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  exact P.exists_bijective_aeval_weylGroupRootRep_dual
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- *Number of basic invariants of a Weyl group:* for a finite Weyl group over a field, any
polynomial generating system of $`\operatorname{Sym}(M^*)^W` has $`\operatorname{finrank}(K, M)`
members. -/
theorem natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual
    [Finite P.weylGroup]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants}
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Nat.card κ = Module.finrank K M :=
  (P.weylGroupRootRep.dual.card_eq_finrank_of_bijective_aeval_symmetricAlgebraInvariants hbij).trans
    Subspace.dual_finrank_eq

/-- *Number of degree-one basic invariants of a Weyl group:* over a field with $`2 \ne 0` and
finite-dimensional {lean}`M`, in any finite homogeneous basic invariant system of
$`\operatorname{Sym}(M^*)^W`, the number of generators of degree $`1` equals the codimension
$`\operatorname{finrank}(K, M) - \operatorname{finrank}(K, \operatorname{rootSpan}(P, K))` of the
root span. -/
theorem card_filter_eq_one_of_bijective_aeval_weylGroupRootRep_dual
    [NeZero (2 : K)] [FiniteDimensional K M] [Fintype κ]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    Finset.card {k : κ | d k = 1} = Module.finrank K M - Module.finrank K (P.rootSpan K) := by
  rw [P.weylGroupRootRep.dual.card_filter_eq_one_of_bijective_aeval_symmetricAlgebraInvariants
      hf hbij, P.invariants_weylGroupRootRep_dual]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (P.rootSpan K)
  omega

end Field

section CharZero

variable {ι K M N κ : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

/-- *Product of the invariant degrees of a Weyl group:* in characteristic zero on a
finite-dimensional space {lean}`M`, for a finite Weyl group, the product of the degrees of any
finite homogeneous basic invariant system of $`\operatorname{Sym}(M^*)^W` equals the order of
{lean}`P.weylGroup`. -/
theorem prod_eq_natCard_weylGroup_of_bijective_aeval_weylGroupRootRep_dual
    [Finite P.weylGroup] [Fintype κ]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    ∏ k, d k = Nat.card P.weylGroup := by
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  rw [Nat.card_eq_fintype_card]
  exact P.weylGroupRootRep.dual.prod_eq_card_of_bijective_aeval_symmetricAlgebraInvariants
    (P.weylGroupRootRep.dual_injective_iff.mpr P.weylGroupRootRep_injective) hf hbij

section Base

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- *Sum of the exponents of a Weyl group:* for a base {lean}`b` of a finite reduced
crystallographic root pairing on a finite-dimensional space {lean}`M` in characteristic zero, the
sum of the exponents $`d(k) - 1` of any finite homogeneous basic invariant system of
$`\operatorname{Sym}(M^*)^W` equals the number of positive roots {lean}`(posRoots P b).ncard`. -/
theorem sum_sub_one_eq_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual
    [Fintype κ] (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    ∑ k, (d k - 1) = (posRoots P b).ncard := by
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  rw [P.weylGroupRootRep.sum_sub_one_eq_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
      P.weylGroupRootRep_injective hf hbij,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    P.natCard_pseudoreflections_weylGroupRootRep b]

/-- *Sum of the invariant degrees of a Weyl group:* for a base {lean}`b` of a finite reduced
crystallographic root pairing on a finite-dimensional space {lean}`M` in characteristic zero,
$`\sum_k d(k) = \operatorname{finrank}(K, M) + |\Phi^+|`. -/
theorem sum_eq_finrank_add_ncard_posRoots_of_bijective_aeval_weylGroupRootRep_dual
    [Fintype κ] (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    ∑ k, d k = Module.finrank K M + (posRoots P b).ncard := by
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  rw [P.weylGroupRootRep.sum_eq_finrank_add_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
      P.weylGroupRootRep_injective hf hbij,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    P.natCard_pseudoreflections_weylGroupRootRep b]

/-- *Exact Weyl Jacobian formula:* for a base {lean}`b` of a finite reduced crystallographic root
pairing on a finite-dimensional space {lean}`M` in characteristic zero, up to a nonzero scalar in
{lean}`K`, the Jacobian of any finite homogeneous basic invariant system of
$`\operatorname{Sym}(M^*)^W` is the product of the positive coroots
$`\prod_{\alpha \in \operatorname{posRootsFinset}(P, b)} \iota(\operatorname{coroot}'(P, \alpha))`.
-/
theorem exists_jacobian_eq_algebraMap_mul_prod_posRootsFinset
    [Fintype κ] [DecidableEq κ] (b : P.Base) (B : Module.Basis κ K (Module.Dual K M))
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) :
    ∃ c : K, c ≠ 0 ∧
      jacobian B (fun k ↦ (f k : SymmetricAlgebra K (Module.Dual K M))) =
        algebraMap K _ c *
          ∏ α ∈ posRootsFinset P b, SymmetricAlgebra.ι K (Module.Dual K M) (P.coroot' α) := by
  classical
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  let _ := P.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
  let e := P.posRootsEquivReflectingHyperplanes b
  let ℓ (H : P.weylGroupRootRep.reflectingHyperplanes) : Module.Dual K M := P.coroot' (e.symm H).val
  have hker (H : P.weylGroupRootRep.reflectingHyperplanes) : LinearMap.ker (ℓ H) = H.val :=
    (P.coe_posRootsEquivReflectingHyperplanes b (e.symm H)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply H))
  obtain ⟨c, hc, hJ⟩ :=
    P.weylGroupRootRep.exists_jacobian_eq_algebraMap_mul_prod_dual_inertia_sub_one
      P.weylGroupRootRep_injective B ℓ hker hf hbij
  refine ⟨c, hc, hJ.trans (congrArg (algebraMap K _ c * ·) ?_)⟩
  let g (α : ι) := SymmetricAlgebra.ι K (Module.Dual K M) (P.coroot' α)
  have hpow : (∏ H : P.weylGroupRootRep.reflectingHyperplanes,
      SymmetricAlgebra.ι K (Module.Dual K M) (ℓ H) ^
        (Nat.card ((Ideal.span {SymmetricAlgebra.ι K (Module.Dual K M) (ℓ H)}).inertia
          P.weylGroup) - 1)) = ∏ H : P.weylGroupRootRep.reflectingHyperplanes, g (e.symm H).val :=
    Finset.prod_congr rfl fun H _ ↦ by
      dsimp only [ℓ]
      rw [P.natCard_inertia_coroot'_weylGroup (e.symm H).val, pow_one]
  let eFin : ↥(posRootsFinset P b) ≃ posRoots P b :=
    Equiv.subtypeEquivRight (mem_posRootsFinset P b)
  let _ : Fintype (posRoots P b) := Fintype.ofEquiv _ eFin
  rw [hpow, ← e.prod_comp]
  simp only [e.symm_apply_apply]
  exact (eFin.prod_comp _).symm.trans (Finset.prod_coe_sort (posRootsFinset P b) g)

/-- For a base {lean}`b` of a finite reduced crystallographic root pairing on a finite-dimensional
space {lean}`M` in characteristic zero, the Jacobian of finite homogeneous basic invariants of
$`\operatorname{Sym}(M^*)^W` vanishes at $`x \in M` precisely when {lean}`x` is not a regular weight
(that is, {lean}`x` lies on at least one root hyperplane). -/
theorem lift_jacobian_eq_zero_iff_not_isRegularWeight
    [Fintype κ] [DecidableEq κ] (b : P.Base) (B : Module.Basis κ K (Module.Dual K M))
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) (x : M) :
    lift (Module.Dual.eval K M x)
        (jacobian B (fun k ↦ (f k : SymmetricAlgebra K (Module.Dual K M)))) = 0 ↔
      ¬ P.IsRegularWeight x := by
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  exact (P.weylGroupRootRep.lift_jacobian_eq_zero_iff_exists_mem_reflectingHyperplanes
    P.weylGroupRootRep_injective B hf hbij x).trans
    (P.exists_mem_reflectingHyperplanes_weylGroupRootRep_iff b x)

/-- For a base {lean}`b` of a finite reduced crystallographic root pairing on a finite-dimensional
space {lean}`M` in characteristic zero, the Jacobian of finite homogeneous basic invariants of
$`\operatorname{Sym}(M^*)^W` is nonzero at $`x \in M` precisely when {lean}`x` is a regular weight.
-/
theorem lift_jacobian_ne_zero_iff_isRegularWeight
    [Fintype κ] [DecidableEq κ] (b : P.Base) (B : Module.Basis κ K (Module.Dual K M))
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f)) (x : M) :
    lift (Module.Dual.eval K M x)
        (jacobian B (fun k ↦ (f k : SymmetricAlgebra K (Module.Dual K M)))) ≠ 0 ↔
      P.IsRegularWeight x := by
  rw [ne_eq, P.lift_jacobian_eq_zero_iff_not_isRegularWeight b B hf hbij x, not_not]

/-- *Characteristic polynomial at a regular Weyl eigenvector (Springer).* For a base {lean}`b` of a
finite reduced crystallographic root pairing on a finite-dimensional space {lean}`M` in
characteristic zero, if $`x \in M` is a regular weight and $`w \cdot x = c \cdot x` for a unit
$`c : K^x`, then the characteristic polynomial of {lean}`w` acting on {lean}`M` is
$`\prod_k \left(X - (c^{-1})^{d(k) - 1}\right)`, where $`d(k)` are the degrees of any finite
homogeneous basic invariant system of $`\operatorname{Sym}(M^*)^W`. -/
theorem charpoly_weylGroupRootRep_of_isRegularWeight_of_smul_eq
    [Fintype κ] (b : P.Base)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f))
    {w : P.weylGroup} {x : M} {c : Kˣ} (hx : P.IsRegularWeight x)
    (hw : w • x = (c : K) • x) :
    (P.weylGroupRootRep w).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C ((↑(c⁻¹) : K) ^ (d k - 1))) := by
  classical
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  have hcard : Fintype.card κ = Module.finrank K (Module.Dual K M) := by
    rw [← Nat.card_eq_fintype_card,
      P.natCard_eq_finrank_of_bijective_aeval_weylGroupRootRep_dual hbij, Subspace.dual_finrank_eq]
  let B : Module.Basis κ K (Module.Dual K M) :=
    (Module.finBasis K (Module.Dual K M)).reindex (Fintype.equivFinOfCardEq hcard).symm
  exact P.weylGroupRootRep.charpoly_eq_prod_of_eigenvector_of_jacobian_ne_zero
    B d hf (fun k ↦ (f k).property) w x c hw
    ((P.lift_jacobian_ne_zero_iff_isRegularWeight b B hf hbij x).2 hx)

end Base

end CharZero

end RootPairing
