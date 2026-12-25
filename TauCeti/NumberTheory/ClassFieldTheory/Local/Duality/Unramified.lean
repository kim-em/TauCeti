/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology

import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified local Tate duality

Let $`K` be a nonarchimedean local field, $`M` a finite discrete $`G_K`-module killed by $`n`, and
$`M' = \operatorname{Hom}(M, \mu_n)` its Kummer dual
($`\operatorname{InternalHom}(\operatorname{AbsoluteGaloisGroup}(K), M, \operatorname{KummerCoeff}(K, n))`).
Over any nonarchimedean local field and for any discrete continuous $`G_K`-module $`P` with
$`H^2(G_K / I_K, P^{I_K}) = 0` (in particular whenever the inertia invariants $`P^{I_K}` are
finite), the unramified subgroups $`\operatorname{unramifiedH1}(K, M)` and
$`\operatorname{unramifiedH1}(K, \operatorname{Hom}(M, P))` are orthogonal under the degree-one
cup-product map {name}`TauCeti.ContCohomology.dualityMap1`: their cup product inflates from
$`H^2(G_K / I_K, P^{I_K}) = 0`
({forward}`TauCeti.ClassFieldTheory.dualityMap1_eq_zero_of_mem_unramifiedH1`). Full local Tate
duality (perfection of {name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1`) holds
whenever $`n` is invertible in $`K`, even if the residue characteristic divides $`n`; the
prime-to-$`p` hypothesis $`p \nmid \#M` below is needed only for exact annihilation of the
unramified subgroups (when $`\operatorname{char} K \mid n`,
{name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` itself need not be nondegenerate).

When $`K` is a finite extension of $`\mathbb{Q}_p` ({name}`TauCeti.FinitePadicExtension` for $`K`
and $`p`) and $`p \nmid \#M`, Tate's local Euler characteristic formula
({name}`TauCeti.ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd`) gives
$`\#H^1(G_K, M) = \#H^0(G_K, M) \cdot \#H^2(G_K, M)`. For $`n \ne 0`, combining the procyclic
unramified count $`\#\operatorname{unramifiedH1}(K, X) = \#H^0(G_K, X)`
({name}`TauCeti.natCard_unramifiedH1_eq_natCard_H0`) for $`M` and $`M'` with
$`\#H^2(G_K, M) = \#H^0(G_K, M')`
({name}`TauCeti.ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom`) yields

```
#unramifiedH1 K M · #unramifiedH1 K M' = #H¹(G_K, M),
```

which upgrades orthogonality to *Milne's unramified local duality theorem*:
$`\operatorname{unramifiedH1}(K, M)` and $`\operatorname{unramifiedH1}(K, M')` are exact mutual
annihilators under local Tate duality. Only the order of $`M` has to be prime to $`p`, not $`n`:
$`p \nmid n` implies $`p \nmid \#M` by Cauchy's theorem, as $`n \cdot M = 0`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.dualityMap1_eq_zero_of_mem_unramifiedH1`: unramified classes in
  $`H^1(G_K, M)` and $`H^1(G_K, \operatorname{Hom}(M, P))` pair to zero under
  {name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` over any nonarchimedean local
  field when $`H^2(G_K / I_K, P^{I_K}) = 0` (e.g. when $`P^{I_K}` is finite).
* {forward (full := TauCeti.ClassFieldTheory.natCard_unramifiedH1_mul_natCard_unramifiedH1_internalHom_eq_natCard_H1)}`natCard_unramifiedH1_mul_natCard_unramifiedH1_internalHom_eq_natCard_H1`:
  $`\#\operatorname{unramifiedH1}(K, M) \cdot \#\operatorname{unramifiedH1}(K, \operatorname{Hom}(M, \mu_n)) = \#H^1(G_K, M)`
  when $`n \ne 0` and $`p \nmid \#M`.
* {forward}`TauCeti.ClassFieldTheory.unramifiedH1_eq_ker_compl₂_dualityMap1`,
  {forward (full := TauCeti.ClassFieldTheory.unramifiedH1_internalHom_eq_ker_flip_compl₂_dualityMap1)}`unramifiedH1_internalHom_eq_ker_flip_compl₂_dualityMap1`,
  {forward (full := TauCeti.ClassFieldTheory.mem_unramifiedH1_iff_forall_dualityMap1_eq_zero)}`mem_unramifiedH1_iff_forall_dualityMap1_eq_zero`,
  and
  {forward (full := TauCeti.ClassFieldTheory.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero)}`mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero`:
  $`\operatorname{unramifiedH1}(K, M)` and
  $`\operatorname{unramifiedH1}(K, \operatorname{Hom}(M, \mu_n))` are exact mutual annihilators
  under {name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` when $`n \ne 0` and
  $`p \nmid \#M`.
* {forward}`TauCeti.ClassFieldTheory.mem_unramifiedH1_iff_forall_pairing_eq_zero` and
  {forward}`TauCeti.ClassFieldTheory.mem_unramifiedH1_right_iff_forall_pairing_eq_zero`: over a
  finite extension $`K` of $`\mathbb{Q}_p`, for a finite discrete $`G_K`-module $`M` of order prime
  to $`p` killed by $`n \ne 0`, transport of the left and right pointwise exact-annihilation
  criteria along an equivariant duality isomorphism
  $`N \simeq_{+}[G_K] \operatorname{Hom}(M, \mu_n)` and an injective target homomorphism
  $`H^2(G_K, \mu_n) \to_{+} C`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Theorem 2.6.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.2.15).
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

/-! ### Orthogonality over a general nonarchimedean local field -/

section General

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- *Cup-product orthogonality of unramified cohomology.* Over any nonarchimedean local field
{lean}`K`, for a finite discrete $`G_K`-module {lean}`M` and a discrete continuous $`G_K`-module
{lean}`P` with $`H^2(G_K / I_K, P^{I_K}) = 0` (in particular whenever the inertia invariants
$`P^{I_K}` are finite), unramified classes in $`H^1(G_K, M)` and
$`H^1(G_K, \operatorname{Hom}(M, P))` pair to zero under the cup-product map {name}`dualityMap1`. In
particular, for $`P = \mu_n` with $`n \ne 0`, no assumption that $`n` is invertible in {lean}`K` or
prime to the residue characteristic is needed (full local Tate duality holds whenever $`n` is
invertible in {lean}`K`, whereas exact annihilation of the unramified subgroups below additionally
assumes that $`p` does not divide the order of {lean}`M`; when $`\operatorname{char} K \mid n`,
{name}`dualityMap1` itself need not be nondegenerate). -/
theorem dualityMap1_eq_zero_of_mem_unramifiedH1
    {M P : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M]
    [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    [Subsingleton (H2 (AbsoluteGaloisGroup K ⧸ separableClosureInertiaSubgroup K)
      (FixedPoints.addSubgroup (separableClosureInertiaSubgroup K) P))]
    {x : H1 (AbsoluteGaloisGroup K) M} (hx : x ∈ unramifiedH1 K M)
    {y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M P)}
    (hy : y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M P)) :
    dualityMap1 (AbsoluteGaloisGroup K) M P x y = 0 := by
  rw [dualityMap1_eq_neg_explicitDualityPairing11, explicitDualityPairing11_def,
    AddMonoidHom.explicitCup11_eq_zero_of_mem_unramifiedH1 _ _ _ hy hx, neg_zero]

end General

/-! ### Unramified exact annihilators over finite extensions of $`\mathbb{Q}_p` -/

section Padic

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  {n : ℕ} [NeZero n]

/-- *Order product of unramified $`H^1` and its Kummer dual.* For a finite discrete $`G_K`-module
{lean}`M` over a finite extension {lean}`K` of $`\mathbb{Q}_p`, of order prime to {lean}`p` and
killed by $`n \ne 0`,
$`\#H^1_{\mathrm{ur}}(G_K, M) \cdot \#H^1_{\mathrm{ur}}(G_K, \operatorname{Hom}(M, \mu_n)) = \#H^1(G_K, M)`.
-/
theorem natCard_unramifiedH1_mul_natCard_unramifiedH1_internalHom_eq_natCard_H1
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0) :
    Nat.card (unramifiedH1 K M) *
        Nat.card (unramifiedH1 K
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) =
      Nat.card (H1 (AbsoluteGaloisGroup K) M) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_unramifiedH1_eq_natCard_H0, natCard_unramifiedH1_eq_natCard_H0,
    ← natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (n : K)).isUnit M hM,
    natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd p M hpM]

/-- *Unramified local Tate duality (Milne, _ADT_ I, Theorem 2.6; NSW (7.2.15)).* Let {lean}`K` be a
finite extension of $`\mathbb{Q}_p` and {lean}`M` a finite discrete $`G_K`-module of order prime to
{lean}`p`, killed by $`n \ne 0`. Then $`H^1_{\mathrm{ur}}(G_K, M)` is the exact left annihilator of
$`H^1_{\mathrm{ur}}(G_K, \operatorname{Hom}(M, \mu_n))` under {name}`dualityMap1`. -/
theorem unramifiedH1_eq_ker_compl₂_dualityMap1
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0) :
    unramifiedH1 K M =
      ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂
        (unramifiedH1 K
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))).subtype).ker := by
  have := FinitePadicExtension.charZero K p
  have hn : IsUnit (n : K) := (NeZero.ne (n : K)).isUnit
  have : Finite (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :=
    finite_H1_of_nsmul_eq_zero hn.ne_zero _ (InternalHom.nsmul_eq_zero_of_domain hM)
  rw [(dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
    ).eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_of_addEquiv_zmod
      (explicitH2MuEquivZMod K hn)
      (dualityMap1_kummerCoeff_bijective hn M hM)
      (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM))]
  exact ⟨fun _ hx _ hy ↦ dualityMap1_eq_zero_of_mem_unramifiedH1 hx hy,
    natCard_unramifiedH1_mul_natCard_unramifiedH1_internalHom_eq_natCard_H1 p M hpM hM⟩

/-- *Dual form of unramified local Tate duality.* Over a finite extension {lean}`K` of
$`\mathbb{Q}_p`, for a finite discrete $`G_K`-module {lean}`M` of order prime to {lean}`p` killed by
$`n \ne 0`, $`H^1_{\mathrm{ur}}(G_K, \operatorname{Hom}(M, \mu_n))` is the exact right annihilator
of $`H^1_{\mathrm{ur}}(G_K, M)` under {name}`dualityMap1`. -/
theorem unramifiedH1_internalHom_eq_ker_flip_compl₂_dualityMap1
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0) :
    unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)) =
      ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).flip.compl₂
        (unramifiedH1 K M).subtype).ker := by
  have := FinitePadicExtension.charZero K p
  have hn : IsUnit (n : K) := (NeZero.ne (n : K)).isUnit
  have : Finite (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :=
    finite_H1_of_nsmul_eq_zero hn.ne_zero _ (InternalHom.nsmul_eq_zero_of_domain hM)
  rw [unramifiedH1_eq_ker_compl₂_dualityMap1 p M hpM hM,
    (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
      ).ker_flip_compl₂_subtype_ker_compl₂_subtype_of_addEquiv_zmod
      (explicitH2MuEquivZMod K hn)
      (dualityMap1_kummerCoeff_bijective hn M hM)
      (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM))]

/-- *Pointwise criterion for unramified classes in $`H^1(G_K, M)`.* Over a finite extension
{lean}`K` of $`\mathbb{Q}_p`, for {lean}`M` finite discrete of order prime to {lean}`p` and killed
by $`n \ne 0`, a class in $`H^1(G_K, M)` is unramified if and only if it pairs to zero with every
unramified class in $`H^1(G_K, \operatorname{Hom}(M, \mu_n))`. -/
theorem mem_unramifiedH1_iff_forall_dualityMap1_eq_zero
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0)
    (x : H1 (AbsoluteGaloisGroup K) M) :
    x ∈ unramifiedH1 K M ↔
      ∀ y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)),
        dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0 := by
  conv_lhs => rw [unramifiedH1_eq_ker_compl₂_dualityMap1 p M hpM hM]
  exact AddMonoidHom.mem_ker_compl₂_subtype_iff _ _

/-- *Pointwise criterion for unramified classes in $`H^1(G_K, \operatorname{Hom}(M, \mu_n))`.* Over
a finite extension {lean}`K` of $`\mathbb{Q}_p`, for {lean}`M` finite discrete of order prime to
{lean}`p` and killed by $`n \ne 0`, a class in $`H^1(G_K, \operatorname{Hom}(M, \mu_n))` is
unramified if and only if every unramified class in $`H^1(G_K, M)` pairs to zero with it. -/
theorem mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0)
    (y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :
    y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)) ↔
      ∀ x ∈ unramifiedH1 K M,
        dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0 := by
  conv_lhs => rw [unramifiedH1_internalHom_eq_ker_flip_compl₂_dualityMap1 p M hpM hM]
  simp only [AddMonoidHom.mem_ker_compl₂_subtype_iff, AddMonoidHom.flip_apply]

/-- *Transported left-hand pointwise criterion for unramified cohomology.* Over a finite extension
{lean}`K` of $`\mathbb{Q}_p`, for a finite discrete $`G_K`-module {lean}`M` of order prime to
{lean}`p` killed by $`n \ne 0`, given a bijective $`G_K`-equivariant duality map
$`d \colon N \to_{+}[G_K] \operatorname{Hom}(M, \mu_n)` and a pairing $`P`, an additive map from
$`H^1(G_K, M)` to the additive maps from $`H^1(G_K, N)` to $`C`, factoring through
{name}`dualityMap1` via an injective additive homomorphism $`\mathit{iC}` from $`H^2(G_K, \mu_n)`
to $`C`, a class in $`H^1(G_K, M)` is unramified if and only if it pairs to zero
with every unramified class in $`H^1(G_K, N)`. -/
theorem mem_unramifiedH1_iff_forall_pairing_eq_zero
    {M N C : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0)
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    [AddCommGroup C]
    (d : N →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))
    (hd : Function.Bijective d)
    (iC : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n) →+ C) (hiC : Function.Injective iC)
    (P : H1 (AbsoluteGaloisGroup K) M →+ H1 (AbsoluteGaloisGroup K) N →+ C)
    (hP : ∀ a b, P a b =
      iC (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) a
        (explicitCoeff1 (AbsoluteGaloisGroup K) N d continuous_of_discreteTopology b)))
    (a : H1 (AbsoluteGaloisGroup K) M) :
    a ∈ unramifiedH1 K M ↔ ∀ b ∈ unramifiedH1 K N, P a b = 0 := by
  rw [mem_unramifiedH1_iff_forall_dualityMap1_eq_zero p hpM hM a,
    (explicitCoeff1_bijective (AbsoluteGaloisGroup K) N hd).surjective.forall]
  refine forall_congr' fun b ↦ ?_
  rw [d.explicitCoeff1_mem_unramifiedH1_iff hd, hP a b, map_eq_zero_iff iC hiC]

/-- *Transported right-hand pointwise criterion for unramified cohomology.* Over a finite extension
{lean}`K` of $`\mathbb{Q}_p`, for a finite discrete $`G_K`-module {lean}`M` of order prime to
{lean}`p` killed by $`n \ne 0`, under the same duality dictionary {lean}`d` and injective target
homomorphism {lean}`iC`, a class in $`H^1(G_K, N)` is unramified if and only if every unramified
class in $`H^1(G_K, M)` pairs to zero with it. -/
theorem mem_unramifiedH1_right_iff_forall_pairing_eq_zero
    {M N C : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    [Finite M] (hpM : ¬ p ∣ Nat.card M) (hM : ∀ x : M, n • x = 0)
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    [AddCommGroup C]
    (d : N →+[AbsoluteGaloisGroup K] InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))
    (hd : Function.Bijective d)
    (iC : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n) →+ C) (hiC : Function.Injective iC)
    (P : H1 (AbsoluteGaloisGroup K) M →+ H1 (AbsoluteGaloisGroup K) N →+ C)
    (hP : ∀ a b, P a b =
      iC (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) a
        (explicitCoeff1 (AbsoluteGaloisGroup K) N d continuous_of_discreteTopology b)))
    (b : H1 (AbsoluteGaloisGroup K) N) :
    b ∈ unramifiedH1 K N ↔ ∀ a ∈ unramifiedH1 K M, P a b = 0 := by
  rw [← d.explicitCoeff1_mem_unramifiedH1_iff hd (c := b),
    mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero p hpM hM _]
  refine forall₂_congr fun a _ ↦ ?_
  rw [hP a b, map_eq_zero_iff iC hiC]

end Padic

end TauCeti.ClassFieldTheory
