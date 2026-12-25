/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspace projectors for finite-order endomorphisms over roots of unity

Given a natural number $`n` invertible in a commutative ring $`R`, a unit $`\zeta : R^x`, and an
endomorphism $`T : \operatorname{End}_R(M)`, $`\operatorname{cyclicEigenProj}(T, n, \zeta)` is the
averaging operator $`(n : R)^{-1} \cdot \sum_{k < n} (\zeta^{-1} \cdot T)^k`. When $`T^n = 1` and
$`\zeta^n = 1`, it is an idempotent projector with range $`\operatorname{eigenspace}(T, \zeta)`, and
over a ring without zero divisors it annihilates $`\operatorname{eigenspace}(T, \mu)` for every
other $`n`-th root of unity $`\mu \ne \zeta` (so distinct projectors are pairwise orthogonal). Over
an integral domain, if $`\zeta` is a primitive $`n`-th root of unity then the projectors
$`\operatorname{cyclicEigenProj}(T, n, \zeta^j)` for $`j < n` sum to $`1`; if moreover $`T^n = 1`,
the eigenspaces $`\operatorname{eigenspace}(T, \zeta^j)` span $`M`.

As corollaries, for a finite group $`\iota` with $`|\iota|` invertible in an integral domain $`R`
and an injective homomorphism $`\chi` from $`\iota` to $`R^x`, $`\iota` is cyclic and the projectors
$`\operatorname{cyclicEigenProj}(T, |\iota|, \chi(i))` sum to $`1`; if moreover $`T^{|\iota|} = 1`,
the eigenspaces $`\operatorname{eigenspace}(T, \chi(i))` span $`M`.

## Main definitions

* {forward}`Module.End.cyclicEigenProj`: the averaging operator
  $`(n : R)^{-1} \cdot \sum_{k < n} (\zeta^{-1} \cdot T)^k`.

## Main results

* {forward}`Module.End.cyclicEigenProj_def`: unfolding formula for
  {forward (full := Module.End.cyclicEigenProj)}`cyclicEigenProj`.
* {forward}`Module.End.cyclicEigenProj_apply_mem_eigenspace`,
  {forward}`Module.End.cyclicEigenProj_apply_of_mem_eigenspace`,
  {forward}`Module.End.cyclicEigenProj_apply_eq_self_iff`,
  {forward}`Module.End.range_cyclicEigenProj`,
  {forward}`Module.End.isIdempotentElem_cyclicEigenProj`,
  {forward}`Module.End.cyclicEigenProj_mul_self`: when $`T^n = 1` and $`\zeta^n = 1`,
  $`\operatorname{cyclicEigenProj}(T, n, \zeta)` is an idempotent projector onto
  $`\operatorname{eigenspace}(T, \zeta)`.
* {forward}`Module.End.cyclicEigenProj_apply_of_mem_eigenspace_ne`,
  {forward}`Module.End.cyclicEigenProj_mul_eq_zero`: over a ring without zero divisors, distinct
  $`n`-th root projectors annihilate each other's eigenspaces and (when $`T^n = 1`) multiply to
  $`0`.
* {forward}`Module.End.sum_cyclicEigenProj`,
  {forward}`Module.End.iSup_eigenspace_pow_eq_top_of_pow_eq_one`: partition of unity and spanning of
  eigenspaces for a primitive $`n`-th root of unity.
* {forward}`Module.End.map_cyclicEigenProj`: semilinear equivariance under an intertwining
  semilinear map.
* {forward}`Module.End.sum_cyclicEigenProj_units`,
  {forward}`Module.End.iSup_eigenspace_units_eq_top_of_pow_eq_one`: corollaries indexed by an
  injective homomorphism $`\chi : \iota \to^* R^\times` from a finite group $`\iota`.

## Attribution

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
({url}`https://github.com/lsernau/grh-lean` at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/Modules.lean][Modules] (letterOp, letterPart, letterProj,
letterProj\_mem\_letterPart, mem\_letterPart\_iff\_letterProj, sum\_letterProj,
Hom.wittMap\_letterProj, smul\_letterProj, gal\_smul\_letterProj), generalized from
$`W(C^\flat) \otimes L` and Teichmüller lifts of $`(\mathbb{F}_{p^f})^x` to arbitrary modules over
commutative rings.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Modules]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Modules.lean
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The averaging operator $`(n : R)^{-1} \cdot \sum_{k < n} (\zeta^{-1} \cdot T)^k` associated to a
natural number {lean}`n` invertible in {lean}`R` and a unit $`\zeta : R^x`. When $`T^n = 1` and
$`\zeta^n = 1`, this projects {lean}`M` onto {lean}`T.eigenspace (ζ : R)`. -/
def cyclicEigenProj (T : Module.End R M) (n : ℕ) [Invertible (n : R)] (ζ : Rˣ) :
    Module.End R M :=
  (⅟(n : R)) • ∑ k ∈ Finset.range n, ((↑ζ⁻¹ : R) • T) ^ k

/-- Unfolding formula for {name}`Module.End.cyclicEigenProj`. -/
theorem cyclicEigenProj_def (T : Module.End R M) (n : ℕ) [Invertible (n : R)] (ζ : Rˣ) :
    T.cyclicEigenProj n ζ = (⅟(n : R)) • ∑ k ∈ Finset.range n, ((↑ζ⁻¹ : R) • T) ^ k :=
  (rfl)

/-- When $`T^n = 1` and $`\zeta^n = 1`, {lean}`T.cyclicEigenProj n ζ` maps every vector into
{lean}`T.eigenspace (ζ : R)`. -/
theorem cyclicEigenProj_apply_mem_eigenspace {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) (x : M) :
    T.cyclicEigenProj n ζ x ∈ T.eigenspace (ζ : R) := by
  have hmul : (((↑ζ⁻¹ : R) • T) - 1) * T.cyclicEigenProj n ζ = 0 := by
    rw [cyclicEigenProj_def, mul_smul_comm, mul_geom_sum, inv_smul_pow_eq_one hT hζ,
      sub_self, smul_zero]
  have hfix : (↑ζ⁻¹ : R) • T (T.cyclicEigenProj n ζ x) = T.cyclicEigenProj n ζ x :=
    sub_eq_zero.mp (LinearMap.congr_fun hmul x)
  rw [mem_eigenspace_iff]
  calc
    T (T.cyclicEigenProj n ζ x) = (ζ : R) • ((↑ζ⁻¹ : R) • T (T.cyclicEigenProj n ζ x)) := by
      rw [smul_smul, Units.mul_inv, one_smul]
    _ = (ζ : R) • T.cyclicEigenProj n ζ x := by rw [hfix]

/-- {lean}`T.cyclicEigenProj n ζ` fixes every vector in {lean}`T.eigenspace (ζ : R)`. -/
@[simp]
theorem cyclicEigenProj_apply_of_mem_eigenspace {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} {x : M} (hx : x ∈ T.eigenspace (ζ : R)) :
    T.cyclicEigenProj n ζ x = x := by
  have hstep : ((↑ζ⁻¹ : R) • T) x = (1 : R) • x := by
    rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, Units.inv_mul]
  have hpow (k : ℕ) : (((↑ζ⁻¹ : R) • T) ^ k) x = x := by
    simpa using pow_apply_of_eq_smul hstep k
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, hpow,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]

/-- When $`T^n = 1` and $`\zeta^n = 1`, {lean}`T.cyclicEigenProj n ζ x = x` iff
{lean}`x ∈ T.eigenspace (ζ : R)`. -/
theorem cyclicEigenProj_apply_eq_self_iff {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) {x : M} :
    T.cyclicEigenProj n ζ x = x ↔ x ∈ T.eigenspace (ζ : R) :=
  ⟨fun hfix ↦ hfix ▸ cyclicEigenProj_apply_mem_eigenspace hT hζ x,
    cyclicEigenProj_apply_of_mem_eigenspace⟩

/-- When $`T^n = 1` and $`\zeta^n = 1`, the range of {lean}`T.cyclicEigenProj n ζ` is
{lean}`T.eigenspace (ζ : R)`. -/
theorem range_cyclicEigenProj {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    LinearMap.range (T.cyclicEigenProj n ζ) = T.eigenspace (ζ : R) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ cyclicEigenProj_apply_mem_eigenspace hT hζ y,
    fun hx ↦ ⟨x, cyclicEigenProj_apply_of_mem_eigenspace hx⟩⟩

/-- When $`T^n = 1` and $`\zeta^n = 1`, {lean}`T.cyclicEigenProj n ζ` is idempotent. -/
theorem isIdempotentElem_cyclicEigenProj {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    IsIdempotentElem (T.cyclicEigenProj n ζ) :=
  TauCeti.isIdempotentElem_invOf_smul_geom_sum R (inv_smul_pow_eq_one hT hζ)

/-- When $`T^n = 1` and $`\zeta^n = 1`, {lean}`T.cyclicEigenProj n ζ` satisfies $`e \cdot e = e`. -/
@[simp]
theorem cyclicEigenProj_mul_self {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    T.cyclicEigenProj n ζ * T.cyclicEigenProj n ζ = T.cyclicEigenProj n ζ :=
  (isIdempotentElem_cyclicEigenProj hT hζ).eq

/-- Over a ring without zero divisors, if {lean}`ζ` and {lean}`μ` are distinct {lean}`n`-th roots of
unity in $`R^x`, then {lean}`T.cyclicEigenProj n ζ` annihilates {lean}`T.eigenspace (μ : R)`. -/
theorem cyclicEigenProj_apply_of_mem_eigenspace_ne [NoZeroDivisors R] {T : Module.End R M}
    {n : ℕ} [Invertible (n : R)] {ζ μ : Rˣ} (hζ : ζ ^ n = 1) (hμ : μ ^ n = 1) (hne : ζ ≠ μ)
    {x : M} (hx : x ∈ T.eigenspace (μ : R)) :
    T.cyclicEigenProj n ζ x = 0 := by
  have hstep : ((↑ζ⁻¹ : R) • T) x = ((ζ⁻¹ * μ : Rˣ) : R) • x := by
    rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, Units.val_mul]
  have hpow (k : ℕ) : (((↑ζ⁻¹ : R) • T) ^ k) x = ((ζ⁻¹ * μ : Rˣ) : R) ^ k • x :=
    pow_apply_of_eq_smul hstep k
  have hne1 : ((ζ⁻¹ * μ : Rˣ) : R) ≠ 1 := fun h1 ↦
    hne (inv_mul_eq_one.mp (Units.ext (by simpa using h1)))
  have hpow1 : ((ζ⁻¹ * μ : Rˣ) : R) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hζ, hμ, inv_one, one_mul, Units.val_one]
  have hgeom : ∑ k ∈ Finset.range n, ((ζ⁻¹ * μ : Rˣ) : R) ^ k = 0 :=
    (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hne1 n).mpr hpow1
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, hpow,
    ← Finset.sum_smul, hgeom, zero_smul, smul_zero]

/-- Over a ring without zero divisors, if $`T^n = 1` and $`\zeta, \mu` are distinct {lean}`n`-th
roots of unity in $`R^x`, then {lean}`T.cyclicEigenProj n ζ` and {lean}`T.cyclicEigenProj n μ` are
orthogonal. -/
@[simp]
theorem cyclicEigenProj_mul_eq_zero [NoZeroDivisors R] {T : Module.End R M} {n : ℕ}
    [Invertible (n : R)] {ζ μ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) (hμ : μ ^ n = 1)
    (hne : ζ ≠ μ) :
    T.cyclicEigenProj n ζ * T.cyclicEigenProj n μ = 0 :=
  LinearMap.ext fun x ↦
    cyclicEigenProj_apply_of_mem_eigenspace_ne hζ hμ hne
      (cyclicEigenProj_apply_mem_eigenspace hT hμ x)

/-- Over an integral domain with a primitive {lean}`n`-th root of unity $`\zeta : R^x` and {lean}`n`
invertible, the projectors $`\operatorname{cyclicEigenProj}(T, n, \zeta^j)` for $`j < n` sum to
$`1`. -/
theorem sum_cyclicEigenProj [IsDomain R] (T : Module.End R M) {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) :
    ∑ j ∈ Finset.range n, T.cyclicEigenProj n (ζ ^ j) = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦
    Invertible.ne_zero (n : R) (by simp [hn0])
  have hζ_inv : IsPrimitiveRoot (↑ζ⁻¹ : R) n :=
    ((hζ.of_map_of_injective (f := Units.coeHom R) Units.val_injective).inv).map_of_injective
      (f := Units.coeHom R) Units.val_injective
  have h_orth (k : ℕ) (hk0 : k ≠ 0) (hk : k < n) :
      ∑ j ∈ Finset.range n, (↑(ζ ^ j)⁻¹ : R) ^ k = 0 := by
    have hterm (j : ℕ) : (↑(ζ ^ j)⁻¹ : R) ^ k = ((↑ζ⁻¹ : R) ^ k) ^ j := by
      rw [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
    simp_rw [hterm, ← Fin.sum_univ_eq_sum_range]
    rw [hζ_inv.sum_pow_pow_eq k,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk)]
  simp_rw [cyclicEigenProj_def, smul_pow]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [← Nat.cast_smul_eq_nsmul R]
  · intro k hk hk0
    rw [← Finset.sum_smul, h_orth k hk0 (Finset.mem_range.mp hk), zero_smul]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0

/-- Over an integral domain with a primitive {lean}`n`-th root of unity $`\zeta : R^x` and {lean}`n`
invertible, if $`T^n = 1` then the eigenspaces $`\operatorname{eigenspace}(T, \zeta^j)` for $`j < n`
span {lean}`M`. See also
{name (scope := "TauCeti.LinearAlgebra.Eigenspace.Split")}`Module.End.iSup_eigenspace_eq_top_of_pow_eq_one`
in {module -checked}`TauCeti.LinearAlgebra.Eigenspace.Split` for the field version over all scalars.
-/
theorem iSup_eigenspace_pow_eq_top_of_pow_eq_one [IsDomain R] {T : Module.End R M} {n : ℕ}
    [Invertible (n : R)] {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) (hT : T ^ n = 1) :
    ⨆ j : Fin n, T.eigenspace ((ζ : R) ^ (j : ℕ)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsum : ∑ j ∈ Finset.range n, T.cyclicEigenProj n (ζ ^ j) x = x := by
    simpa using LinearMap.congr_fun (sum_cyclicEigenProj T hζ) x
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ?_
  have hpow : (ζ ^ (j : ℕ)) ^ n = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow, Units.val_one]
  simpa [Units.val_pow_eq_pow_val] using cyclicEigenProj_apply_mem_eigenspace hT hpow x

/-- Semilinear equivariance of {name}`cyclicEigenProj`: if {lean}`f : M →ₛₗ[σ] M'` intertwines
{lean}`T` and {lean}`T'` and {lean}`σ (ζ : R) = (ζ' : R')`, then {lean}`f` intertwines
{lean}`T.cyclicEigenProj n ζ` and {lean}`T'.cyclicEigenProj n ζ'`. -/
theorem map_cyclicEigenProj {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    {n : ℕ} [Invertible (n : R)] [Invertible (n : R')] {σ : R →+* R'} (f : M →ₛₗ[σ] M')
    {T : Module.End R M} {T' : Module.End R' M'} (hcomm : ∀ x, f (T x) = T' (f x))
    {ζ : Rˣ} {ζ' : R'ˣ} (hσ : σ (ζ : R) = (ζ' : R')) (x : M) :
    f (T.cyclicEigenProj n ζ x) = T'.cyclicEigenProj n ζ' (f x) := by
  have hσinv : σ (↑ζ⁻¹ : R) = (↑ζ'⁻¹ : R') := by
    have hζmap : Units.map σ.toMonoidHom ζ = ζ' := Units.ext hσ
    simpa [Units.coe_map_inv] using congrArg (fun u : R'ˣ ↦ (↑u⁻¹ : R')) hζmap
  have hcomp : f.comp ((↑ζ⁻¹ : R) • T) = ((↑ζ'⁻¹ : R') • T').comp f :=
    LinearMap.ext fun y ↦ by
      simp [LinearMap.comp_apply, map_smulₛₗ, hσinv, hcomm]
  have hinv : σ (⅟(n : R)) = ⅟(n : R') := by
    let : Invertible (σ (n : R)) := (map_natCast σ n).symm ▸ ‹Invertible (n : R')›
    rw [map_invOf σ (n : R)]
    simp only [map_natCast]
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ,
    map_sum, ← pow_apply_of_comp_eq hcomp, hinv]

/-- Over an integral domain with injective {lean}`χ : ι →* Rˣ` and $`|\iota|` invertible, the
projectors $`\operatorname{cyclicEigenProj}(T, |\iota|, \chi(i))` sum to $`1`. -/
theorem sum_cyclicEigenProj_units [IsDomain R] {ι : Type*} [Fintype ι] [Group ι]
    [Invertible (Fintype.card ι : R)] (T : Module.End R M) {χ : ι →* Rˣ}
    (hχ : Function.Injective χ) :
    ∑ i : ι, T.cyclicEigenProj (Fintype.card ι) (χ i) = 1 := by
  have : IsCyclic ι :=
    isCyclic_of_injective_ringHom ((Units.coeHom R).comp χ) (Units.val_injective.comp hχ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ι)
  have hord : orderOf g = Fintype.card ι := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hζ : IsPrimitiveRoot (χ g : R) (Fintype.card ι) := by
    rw [← hord, ← orderOf_injective χ hχ g,
      ← orderOf_injective (Units.coeHom R) Units.val_injective]
    exact IsPrimitiveRoot.orderOf (χ g : R)
  have hinj : Function.Injective (fun j : Fin (Fintype.card ι) ↦ g ^ (j : ℕ)) := by
    intro j₁ j₂ hj
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hord]; exact j₁.isLt)
      (by rw [Set.mem_Iio, hord]; exact j₂.isLt) hj)
  let e : Fin (Fintype.card ι) ≃ ι :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  rw [← Equiv.sum_comp e]
  simpa [e, map_pow, ← Fin.sum_univ_eq_sum_range] using sum_cyclicEigenProj T hζ

/-- Over an integral domain with injective {lean}`χ : ι →* Rˣ` and $`|\iota|` invertible, if
$`T^{|\iota|} = 1` then the eigenspaces $`\operatorname{eigenspace}(T, \chi(i))` span {lean}`M`. See
also
{name (scope := "TauCeti.LinearAlgebra.Eigenspace.Split")}`Module.End.iSup_eigenspace_eq_top_of_pow_eq_one`
in {module -checked}`TauCeti.LinearAlgebra.Eigenspace.Split` for the field version over all scalars.
-/
theorem iSup_eigenspace_units_eq_top_of_pow_eq_one [IsDomain R] {ι : Type*} [Fintype ι]
    [Group ι] [Invertible (Fintype.card ι : R)] {T : Module.End R M}
    (hT : T ^ Fintype.card ι = 1) {χ : ι →* Rˣ} (hχ : Function.Injective χ) :
    ⨆ i : ι, T.eigenspace (χ i : R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsum : ∑ i : ι, T.cyclicEigenProj (Fintype.card ι) (χ i) x = x := by
    simpa using LinearMap.congr_fun (sum_cyclicEigenProj_units T hχ) x
  rw [← hsum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
  exact cyclicEigenProj_apply_mem_eigenspace hT
    (by rw [← map_pow, pow_card_eq_one, map_one]) x

end Module.End
