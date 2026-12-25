/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The parity of a coweight

Let $`P` be a reduced root datum, with character lattice $`M` and cocharacter lattice $`N`, and let
$`b` be a base of $`P`, with sum of positive roots $`2\rho \in M` ({name}`TauCeti.twoWeylVector`).
For a dominant coweight $`\mu \in N` the integer $`\langle2\rho, \mu\rangle` is the dimension of the
affine Schubert cell $`\operatorname{Gr}_\mu`. Its reduction modulo $`2` is the *parity* of $`\mu`,

```
ε(μ) = ⟨2ρ, μ⟩ mod 2 ∈ ℤ/2,
```

an additive map $`N \to \mathbb{Z}/2` ({forward}`RootPairing.coweightParity`). Since
$`\langle 2\rho, \alpha^\vee\rangle = 2 \operatorname{ht}(\alpha^\vee)` is even for every coroot
$`\alpha^\vee` ({name}`TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip`), the parity vanishes
on the coroot lattice $`Q^\vee`, the span {name}`RootPairing.corootSpan` of $`P` over $`\mathbb{Z}`,
so it factors through $`\pi_1 = N / Q^\vee`, the group indexing the connected components of the
affine Grassmannian. In particular two coweights comparable in the coroot order, whose difference is
a natural sum of simple coroots, have the same parity, and so do the coweights of one Weyl group
orbit.

For a tuple $`\mu\cdot` of coweights indexed by a finite set of legs, the parity
$`\varepsilon(\mu\cdot) = \sum_i \varepsilon(\mu_i) = \varepsilon(\sum_i \mu_i)` is additive, so it
is unchanged when legs collide and their coweights are added, and it is the sum of the parities of
the two parts of a disjoint union of legs ({name}`Fintype.sum_sum_type`). Comparable tuples have the
same parity ({forward}`RootPairing.sum_coweightParity_eq_of_forall_rootLE`). This is the parity by
which the local Hecke stack splits into an even and an odd part, and by which the commutativity
constraint of the fusion product of geometric Satake is corrected with the sign
$`(-1)^{\varepsilon(A) \varepsilon(B)}` (Mathlib's $`(-1 : \mathbb{Z}^x)^{e \cdot f}` for $`e, f` in
{lean}`ZMod 2`, whose bicharacter laws are {name}`uzpow_add`, {name}`uzpow_zero` and
{name}`uzpow_one`).

Reducedness is needed: in the non-reduced root system $`BC_1`, with positive roots $`\alpha` and
$`2\alpha`, $`2\rho = 3\alpha` pairs to $`3` with the coroot $`(2\alpha)^\vee = \alpha^\vee / 2`.

## Main definitions

* {forward}`RootPairing.coweightParity` of $`P` and $`b`: the parity
  $`\mu \mapsto \langle 2\rho, \mu\rangle \bmod 2`, an additive map an additive monoid homomorphism
  from $`N` to {lean}`ZMod 2`.

## Main results

* {forward}`RootPairing.coweightParity_coroot`: every coroot has parity $`0`.
* {forward}`RootPairing.corootSpan_le_ker_coweightParity`: the parity vanishes on the coroot
  lattice, so it descends to $`N / Q^\vee`.
* {forward}`RootPairing.coweightParity_eq_of_sub_mem_corootSpan`: coweights in the same class modulo
  the coroot lattice have the same parity.
* {forward}`RootPairing.coweightParity_eq_of_rootLE`: coweights comparable in the coroot order have
  the same parity.
* {forward}`RootPairing.coweightParity_smul`: the parity is invariant under the Weyl group, acting
  on coweights through the dual root datum.
* {forward}`RootPairing.sum_coweightParity_eq_of_forall_rootLE`: legwise comparable tuples of
  coweights have the same total parity.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_, Section VI.9,
  for the parity and the modified commutativity constraint of the fusion product.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite ι]
  (P : RootPairing ι ℤ M N) (b : P.Base)

/-- *The parity of a coweight*: $`\mu \mapsto \langle 2\rho, \mu\rangle \bmod 2`, where $`2\rho` is
the sum of the positive roots of the base {lean}`b`. For a dominant coweight $`\mu`,
$`\langle2\rho, \mu\rangle` is the dimension of the affine Schubert cell of $`\mu`. -/
noncomputable def coweightParity : N →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (P.toLinearMap (twoWeylVector P b)).toAddMonoidHom

/-- The parity of {lean}`μ` is the reduction modulo $`2` of the pairing $`\langle2\rho, \mu\rangle`.
-/
theorem coweightParity_apply (μ : N) :
    P.coweightParity b μ = ((P.toLinearMap (twoWeylVector P b) μ : ℤ) : ZMod 2) :=
  (rfl)

/-- A coweight and its negative have the same parity. -/
@[simp]
theorem coweightParity_neg (μ : N) : P.coweightParity b (-μ) = P.coweightParity b μ := by
  rw [map_neg, ZMod.neg_eq_self_mod_two]

variable [P.IsReduced]

/-- *Every coroot has parity $`0`*:
$`\langle 2\rho, \alpha^\vee\rangle = 2 \operatorname{ht}(\alpha^\vee)` is even. -/
@[simp]
theorem coweightParity_coroot (i : ι) : P.coweightParity b (P.coroot i) = 0 := by
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b i
  rw [coroot', LinearMap.flip_apply] at h
  rw [coweightParity_apply, h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_mul_right _ _

/-- *The parity vanishes on the coroot lattice*, so it descends to the quotient $`N / Q^\vee`, the
group $`\pi_1` indexing the connected components of the affine Grassmannian. -/
theorem corootSpan_le_ker_coweightParity :
    (P.corootSpan ℤ).toAddSubgroup ≤ (P.coweightParity b).ker := by
  rw [corootSpan, Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact P.coweightParity_coroot b i

/-- A coweight in the coroot lattice has parity $`0`. -/
theorem coweightParity_eq_zero_of_mem_corootSpan {μ : N} (hμ : μ ∈ P.corootSpan ℤ) :
    P.coweightParity b μ = 0 :=
  P.corootSpan_le_ker_coweightParity b hμ

/-- *Coweights in the same class modulo the coroot lattice have the same parity*: the parity is
constant on each connected component of the affine Grassmannian. -/
theorem coweightParity_eq_of_sub_mem_corootSpan {μ ν : N} (h : μ - ν ∈ P.corootSpan ℤ) :
    P.coweightParity b μ = P.coweightParity b ν := by
  rw [← sub_eq_zero, ← map_sub]
  exact P.coweightParity_eq_zero_of_mem_corootSpan b h

/-- *Coweights comparable in the coroot order have the same parity*: if $`\mu - \nu` is a natural
sum of simple coroots, then $`\varepsilon(\nu) = \varepsilon(\mu)`. In particular all the Schubert
cells in the closure of $`\operatorname{Gr}_\mu` have the parity of {lean}`μ`. -/
theorem coweightParity_eq_of_rootLE {ν μ : N} (h : P.flip.rootLE b.flip ν μ) :
    P.coweightParity b ν = P.coweightParity b μ :=
  (P.coweightParity_eq_of_sub_mem_corootSpan b (P.flip.sub_mem_rootSpan_of_rootLE b.flip h)).symm

/-- *The parity is invariant under the Weyl group*, acting on the coweights as the Weyl group
of the dual root datum. -/
@[simp]
theorem coweightParity_smul (w : P.flip.weylGroup) (μ : N) :
    P.coweightParity b (w • μ) = P.coweightParity b μ :=
  P.coweightParity_eq_of_sub_mem_corootSpan b (weylGroup.smul_sub_mem_rootSpan w μ)

/-- The parity is invariant under the reflection
$`\mu \mapsto \mu - \langle\alpha, \mu\rangle \alpha^\vee` in a coroot. -/
@[simp]
theorem coweightParity_coreflection (i : ι) (μ : N) :
    P.coweightParity b (P.coreflection i μ) = P.coweightParity b μ := by
  rw [coreflection_apply, map_sub, map_zsmul, coweightParity_coroot, smul_zero, sub_zero]

/-- *Legwise comparable tuples of coweights have the same parity*: if $`\nu_i \le \mu_i` in the
coroot order for every leg $`i`, then $`\sum_i \varepsilon(\nu_i) = \sum_i \varepsilon(\mu_i)`. -/
theorem sum_coweightParity_eq_of_forall_rootLE {I : Type*} [Fintype I] {ν μ : I → N}
    (h : ∀ i, P.flip.rootLE b.flip (ν i) (μ i)) :
    ∑ i, P.coweightParity b (ν i) = ∑ i, P.coweightParity b (μ i) :=
  Finset.sum_congr rfl fun i _ ↦ P.coweightParity_eq_of_rootLE b (h i)

end RootPairing
