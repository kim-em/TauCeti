/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Annihilators under local Tate duality

Let $`K` be a finite extension of $`\mathbb{Q}_p` ({name}`TauCeti.FinitePadicExtension` $`K` $`p`),
$`n \ne 0`, $`M` a finite discrete $`G_K`-module killed by $`n`, and
$`M' = \operatorname{Hom}(M, \mu_n)` its Kummer dual ({name}`TauCeti.InternalHom` of
{name}`TauCeti.AbsoluteGaloisGroup` $`K`, $`M` and {name}`TauCeti.KummerCoeff` $`K` $`n`). Local
Tate duality in degree one ({name}`TauCeti.ClassFieldTheory.dualityMap1_kummerCoeff_bijective`)
identifies $`H^1(G_K, M)` with the characters of $`H^1(G_K, M')` valued in
$`H^2(G_K, \mu_n) \simeq \mathbb{Z}/n`. So the annihilator in $`H^1(G_K, M)` of a subgroup
$`Y \le H^1(G_K, M')` has order $`\#H^1(G_K, M) / \#Y`.

Tate's local Euler characteristic formula ({name}`TauCeti.ClassFieldTheory.natCard_H1_eq_mul`) and
$`\#H^2(G_K, M) = \#H^0(G_K, M')`
({name}`TauCeti.ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom`) express the order of
$`H^1(G_K, M)` through invariants:

```
#H¹(G_K, M) = #H⁰(G_K, M) · #H⁰(G_K, M') · p ^ ([K : ℚ_p] · v_p(#M)).
```

For $`M = L/\mathcal{l}^m L` with $`L` free of rank $`d` over $`\mathbb{Z}_{\mathcal{l}}` and
$`\mathcal{l} = p` the residue characteristic of $`K`, the last factor is
$`p^{m d [K : \mathbb{Q}_p]}`. For a prime $`\mathcal{l} \ne p`, $`\#M` is prime to $`p` and the
last factor is $`1`.

The three statements that do not mention the Euler characteristic,
{forward (full := TauCeti.ClassFieldTheory.natCard_ker_compl₂_dualityMap1_mul_natCard)}`natCard_ker_compl₂_dualityMap1_mul_natCard`,
{forward (full := TauCeti.ClassFieldTheory.eq_ker_compl₂_dualityMap1_iff)}`eq_ker_compl₂_dualityMap1_iff`
and
{forward (full := TauCeti.ClassFieldTheory.natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero)}`natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero`,
hold over every nonarchimedean local field in which $`n` is invertible, of any characteristic.

## Main results

* {forward}`TauCeti.ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul`: the
  order of $`H^1(G_K, M)` through the invariants of $`M` and $`M'`.
* {forward}`TauCeti.ClassFieldTheory.natCard_ker_compl₂_dualityMap1_mul_natCard`: for every subgroup
  $`Y \le H^1(G_K, M')`, $`\#Y^{\perp} \cdot \#Y = \#H^1(G_K, M)`, where
  $`Y^{\perp} \le H^1(G_K, M)` is its annihilator under {name}`TauCeti.ContCohomology.dualityMap1`;
  {forward (full := TauCeti.ClassFieldTheory.natCard_ker_compl₂_dualityMap1_mul_natCard_eq_mul)}`natCard_ker_compl₂_dualityMap1_mul_natCard_eq_mul`
  combines it with the Euler characteristic.
* {forward}`TauCeti.ClassFieldTheory.natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero`:
  orthogonal subgroups $`U \le H^1(G_K, M)` and $`Y \le H^1(G_K, M')` satisfy
  $`\#U \cdot \#Y \le \#H^1(G_K, M)`;
  {forward (full := TauCeti.ClassFieldTheory.natCard_mul_natCard_le_of_forall_dualityMap1_eq_zero)}`natCard_mul_natCard_le_of_forall_dualityMap1_eq_zero`
  combines it with the Euler characteristic,
  $`\#U \cdot \#Y \le \#H^0(G_K, M) \cdot \#H^0(G_K, M') \cdot p^{[K : \mathbb{Q}_p] \cdot v_p(\#M)}`.
* {forward}`TauCeti.ClassFieldTheory.eq_ker_compl₂_dualityMap1_iff`: $`U` is the exact annihilator
  of $`Y` if and only if $`U` is orthogonal to $`Y` and $`\#U \cdot \#Y = \#H^1(G_K, M)`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, Corollary 2.3 and Theorem 2.8.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.2.6) and
  (7.3.1).
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M]

/-! ### Annihilators over a nonarchimedean local field in which $`n` is invertible -/

section General

/-- *Exact annihilators under local Tate duality, by counting.* Over a nonarchimedean local field
{lean}`K` in which {lean}`n` is invertible, for a finite discrete $`G_K`-module {lean}`M` killed by
{lean}`n`, a subgroup $`U \le H^1(G_K, M)` is the annihilator of
$`Y \le H^1(G_K, \operatorname{Hom}(M, \mu_n))` under {name}`dualityMap1` if and only if {lean}`U`
is orthogonal to {lean}`Y` and $`\#U \cdot \#Y = \#H^1(G_K, M)`. -/
theorem eq_ker_compl₂_dualityMap1_iff (hn : IsUnit (n : K)) (hM : ∀ x : M, n • x = 0)
    (U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M))
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    U = ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker ↔
      (∀ x ∈ U, ∀ y ∈ Y, dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) ∧
        Nat.card U * Nat.card Y = Nat.card (H1 (AbsoluteGaloisGroup K) M) := by
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  have : Finite (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :=
    finite_H1_of_nsmul_eq_zero hn.ne_zero _ (InternalHom.nsmul_eq_zero_of_domain hM)
  exact (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
    ).eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_of_addEquiv_zmod
      (explicitH2MuEquivZMod K hn) (dualityMap1_kummerCoeff_bijective hn M hM)
      (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM)) U Y

/-- *Order of an annihilator under local Tate duality.* Over a nonarchimedean local field {lean}`K`
in which {lean}`n` is invertible, for a finite discrete $`G_K`-module {lean}`M` killed by {lean}`n`
and every subgroup {lean}`Y` of $`H^1(G_K, \operatorname{Hom}(M, \mu_n))`, the annihilator
$`Y^{\perp} \le H^1(G_K, M)` of {lean}`Y` under {name}`dualityMap1` satisfies
$`\#Y^{\perp} \cdot \#Y = \#H^1(G_K, M)`. -/
theorem natCard_ker_compl₂_dualityMap1_mul_natCard (hn : IsUnit (n : K))
    (hM : ∀ x : M, n • x = 0)
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    Nat.card ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker *
        Nat.card Y =
      Nat.card (H1 (AbsoluteGaloisGroup K) M) :=
  ((eq_ker_compl₂_dualityMap1_iff M hn hM _ Y).mp rfl).2

/-- *Orthogonal subgroups under local Tate duality.* Over a nonarchimedean local field {lean}`K` in
which {lean}`n` is invertible, for a finite discrete $`G_K`-module {lean}`M` killed by {lean}`n`,
subgroups $`U \le H^1(G_K, M)` and $`Y \le H^1(G_K, \operatorname{Hom}(M, \mu_n))` orthogonal under
{name}`dualityMap1` satisfy $`\#U \cdot \#Y \le \#H^1(G_K, M)`. -/
theorem natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero (hn : IsUnit (n : K))
    (hM : ∀ x : M, n • x = 0) {U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M)}
    {Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))}
    (horth : ∀ x ∈ U, ∀ y ∈ Y,
      dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) :
    Nat.card U * Nat.card Y ≤ Nat.card (H1 (AbsoluteGaloisGroup K) M) := by
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  have : Finite (H1 (AbsoluteGaloisGroup K) M) := finite_H1_of_nsmul_eq_zero hn.ne_zero M hM
  let eC := explicitH2MuEquivZMod K hn
  let d := dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
  exact (d.compr₂ eC.toAddMonoidHom).natCard_mul_natCard_le_zmod
    (eC.addMonoidHomCongrRight.bijective.comp (dualityMap1_kummerCoeff_bijective hn M hM))
    (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM))
    fun x hx y hy ↦ by simp [d, horth x hx y hy]

end General

/-! ### The Euler characteristic form over finite extensions of $`\mathbb{Q}_p` -/

section Padic

variable [FinitePadicExtension K p] [NeZero n]

/-- *Order of $`H^1` through invariants.* Over a finite extension {lean}`K` of $`\mathbb{Q}_p`, for
a finite discrete $`G_K`-module {lean}`M` killed by $`n \ne 0`,
$`\#H^1(G_K, M) = \#H^0(G_K, M) \cdot \#H^0(G_K, \operatorname{Hom}(M, \mu_n)) \cdot p^{[K : \mathbb{Q}_p] \cdot v_p(\#M)}`.
-/
theorem natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul (hM : ∀ x : M, n • x = 0) :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) =
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_H1_eq_mul p K M,
    natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (n : K)).isUnit M hM]

/-- *Order of an annihilator under local Tate duality, through invariants.* Over a finite extension
{lean}`K` of $`\mathbb{Q}_p`, for a finite discrete $`G_K`-module {lean}`M` killed by $`n \ne 0` and
every subgroup {lean}`Y` of $`H^1(G_K, \operatorname{Hom}(M, \mu_n))`, the annihilator
$`Y^{\perp} \le H^1(G_K, M)` of {lean}`Y` under {name}`dualityMap1` satisfies
$`\#Y^{\perp} \cdot \#Y = \#H^0(G_K, M) \cdot \#H^0(G_K, \operatorname{Hom}(M, \mu_n)) \cdot p^{[K : \mathbb{Q}_p] \cdot v_p(\#M)}`.
-/
theorem natCard_ker_compl₂_dualityMap1_mul_natCard_eq_mul (hM : ∀ x : M, n • x = 0)
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    Nat.card ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker *
        Nat.card Y =
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_ker_compl₂_dualityMap1_mul_natCard M (NeZero.ne (n : K)).isUnit hM Y,
    natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul p M hM]

/-- *Orthogonal subgroups under local Tate duality.* Over a finite extension {lean}`K` of
$`\mathbb{Q}_p`, for a finite discrete $`G_K`-module {lean}`M` killed by $`n \ne 0`, subgroups
$`U \le H^1(G_K, M)` and $`Y \le H^1(G_K, \operatorname{Hom}(M, \mu_n))` orthogonal under
{name}`dualityMap1` satisfy
$`\#U \cdot \#Y \le \#H^0(G_K, M) \cdot \#H^0(G_K, \operatorname{Hom}(M, \mu_n)) \cdot p^{[K : \mathbb{Q}_p] \cdot v_p(\#M)}`.
-/
theorem natCard_mul_natCard_le_of_forall_dualityMap1_eq_zero (hM : ∀ x : M, n • x = 0)
    {U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M)}
    {Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))}
    (horth : ∀ x ∈ U, ∀ y ∈ Y,
      dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) :
    Nat.card U * Nat.card Y ≤
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [← natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul p M hM]
  exact natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero M
    (NeZero.ne (n : K)).isUnit hM horth

end Padic

end TauCeti.ClassFieldTheory
