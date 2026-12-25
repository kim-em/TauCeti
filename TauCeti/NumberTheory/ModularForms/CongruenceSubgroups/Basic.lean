/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.RationalVector
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence subgroups and the arithmetic of their levels

Foundational results about the pair $`\Gamma_1(N) \le \Gamma_0(N)` beyond Mathlib's
{module}`Mathlib.NumberTheory.ModularForms.CongruenceSubgroups`: $`\Gamma_0(N)` normalizes
$`\Gamma_1(N)` (also after mapping to $`\operatorname{GL}_2(S)`, over any commutative ring $`S`),
the ratio of two $`\Gamma_0(N)`-elements with equal lower-right entry lies in $`\Gamma_1(N)`, the
lower-right-entry map monoid homomorphism from $`\Gamma_0(N)` to $`(\mathbb{Z}/N\mathbb{Z})^\times`
is surjective, and the location of $`-I`: it always lies in $`\Gamma_0(N)`, with lower-right entry
the unit $`-1`, and it lies in $`\Gamma_1(N)` exactly when $`N \mid 2`; and every power of the
translation matrix $`T` lies in $`\Gamma_1(N)`, at every level. The prime-power counts and the index
formula for $`\Gamma_0(N)` are in
{module -checked}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index`.

A final section records how the _principal_ congruence subgroups compose with the arithmetic of the
level: $`\Gamma` is antitone in the level like the other two families, it sits inside those two at
the same level along the chain $`\Gamma(N) \le \Gamma_1(N) \le \Gamma_0(N)`, and the join of two of
them is the principal congruence subgroup of the gcd,
$`\Gamma(\gcd a b) = \Gamma(a) \sqcup \Gamma(b)`. That identity is Shimura's Lemma 3.28; it is the
Chinese remainder theorem for $`\operatorname{SL}_2`, and it is what lets a Hecke operator at level
$`ab` be analysed one prime at a time. It passes to $`\Gamma_1` as a product decomposition: every
matrix of $`\Gamma_1(\gcd a b)` is a product of one of $`\Gamma_1(a)` and one of $`\Gamma_1(b)`,
while $`\Gamma_1(\operatorname{lcm}(a, b)) = \Gamma_1(a) \sqcap \Gamma_1(b)`. Together these match
the cosets of $`\Gamma_1(\operatorname{lcm}(a, b))` in $`\Gamma_1(a)` with those of $`\Gamma_1(b)`
in $`\Gamma_1(\gcd a b)`, which is how forms of two levels neither of which divides the other are
compared.

Ported from the AINTLIB LeanModularForms project
(LeanModularForms/HeckeRIngs/GL2/Gamma1Pair.lean, for the level-antitonicity
lemmas LeanModularForms/HeckeRIngs/GL2/LevelEmbed.lean, and for the gcd decomposition
LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/Foundation.lean, all Chris Birkbeck,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), extracted from
{module -checked}`TauCeti.NumberTheory.ModularForms.DiamondOperators` as congruence-subgroup
infrastructure independent of the diamond operators.

## Main results

* {forward}`CongruenceSubgroup.Gamma1_le_Gamma1_of_dvd`,
  {forward}`CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd`,
  {forward}`CongruenceSubgroup.Gamma_le_Gamma_of_dvd`: all three families are antitone in the level,
  $`\Gamma(N) \le \Gamma(M)` whenever $`M \mid N`.
* {forward}`CongruenceSubgroup.quotientGammaEquiv`,
  {forward}`CongruenceSubgroup.quotientGammaEquiv_mk`, {forward}`CongruenceSubgroup.index_Gamma`:
  $`\operatorname{SL}_2(\mathbb{Z}) / \Gamma(N) \simeq_{*} \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})`
  and hence
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma(N)] = |\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})|`;
  in particular {forward}`CongruenceSubgroup.index_Gamma_two`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma(2)] = 6` and
  {forward}`CongruenceSubgroup.index_Gamma_three`:
  $`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma(3)] = 24`.
* {forward}`CongruenceSubgroup.ker_map_intCast_zmod`,
  {forward}`CongruenceSubgroup.map_eq_one_of_mem_Gamma`,
  {forward}`CongruenceSubgroup.mem_Gamma_iff_dvd`: $`\Gamma(N)` is the kernel of reduction modulo
  $`N`, and its membership is equivalent to four entrywise integer divisibilities (valid at $`N = 0`
  as well).
* {forward}`CongruenceSubgroup.mk'_comp_map_intCast_zmod_surjective`,
  {forward}`CongruenceSubgroup.ker_mk'_comp_map_intCast_zmod`: the reduction
  $`\operatorname{SL}_2(\mathbb{Z}) \to \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \langle -1 \rangle`
  is surjective, with kernel $`\Gamma(N) \sqcup \langle-1\rangle`.
* {forward}`CongruenceSubgroup.instNormalGamma`: Mathlib's {name}`CongruenceSubgroup.Gamma_normal`
  as an instance, so quotients by $`\Gamma(N)` and by its intersections with subgroups are groups.
* {forward}`CongruenceSubgroup.sq_dvd_two_sub_trace_of_mem_Gamma`,
  {forward}`CongruenceSubgroup.sq_sub_two_le_abs_trace_of_mem_Gamma`: the trace of an element of
  $`\Gamma(N)` is congruent to $`2` modulo $`N^2`, so a trace other than $`2` has absolute value at
  least $`N^2 - 2`.
* {forward}`CongruenceSubgroup.mem_Gamma0_iff_dvd`: $`\Gamma_0(N)` membership read as the integer
  divisibility $`(N : \mathbb{Z}) \mid A 1 0` rather than as a {forward_lean}`ZMod N` congruence,
  for a proof that wants to name the quotient. Valid at every level, $`N = 0` included.
* {forward}`CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0`: a matrix in $`\Gamma_0(L)` has
  lower-left entry $`M^2c`, with $`N \mid Mc`, whenever $`NM \mid L` and $`M^2 \mid L`.
* {forward}`CongruenceSubgroup.mem_Gamma1_iff`: $`\Gamma_1(N)` is cut out inside $`\Gamma_0(N)` by
  the single congruence $`d \equiv 1`.
* {forward}`CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow`: $`\Gamma_1(N)` membership read as the
  two integer divisibilities $`(N : \mathbb{Z}) \mid c` and $`(N : \mathbb{Z}) \mid d - 1` on the
  lower row, the $`\Gamma_1` counterpart of
  {forward (full := CongruenceSubgroup.mem_Gamma0_iff_dvd)}`mem_Gamma0_iff_dvd`.
* {forward}`CongruenceSubgroup.mul_inv_mem_Gamma1_iff_dvd_sub`: two matrices of
  $`\operatorname{SL}(2, \mathbb{Z})` lie in one right coset of $`\Gamma_1(N)` exactly when their
  lower rows agree modulo $`N`.
* {forward}`CongruenceSubgroup.mem_Gamma1_of_mul_eq`: a matrix of
  $`\operatorname{SL}(2, \mathbb{Z})` carrying an integral matrix that is
  $`\begin{pmatrix} 1 & * \\ 0 & * \end{pmatrix}` modulo $`N` to another such matrix lies in
  $`\Gamma_1(N)`.
* {forward}`CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0`,
  {forward}`CongruenceSubgroup.isUnit_intCast_apply_one_one_of_mem_Gamma0`,
  {forward}`CongruenceSubgroup.isCoprime_apply_one_one_of_mem_Gamma0`, and
  {forward}`CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0`: a $`\Gamma_0(N)` matrix has unit
  diagonal entries modulo $`N`, lower-right entry coprime to $`N`, and odd lower-right entry when
  $`N` is even.
* {forward}`CongruenceSubgroup.intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0`: modulo its
  level, a $`\Gamma_0(N)` matrix has mutually inverse diagonal entries.
* {forward}`CongruenceSubgroup.intCast_add_natCast_mul_of_mem_Gamma0` and
  {forward}`CongruenceSubgroup.isUnit_intCast_add_natCast_mul_of_mem_Gamma0`:
  shearing the first column by a natural-number multiple of the lower-left entry changes nothing
  modulo the level, so the sheared entry is a unit too.
* {forward}`CongruenceSubgroup.Gamma0Map_apply`: the value of Mathlib's
  {forward_lean (ns := CongruenceSubgroup.Gamma0)}`Gamma0Map`, the lower-right entry reduced modulo
  $`N`, as a named rewrite rule.
* {forward}`CongruenceSubgroup.mul_inv_mem_Gamma1_iff_Gamma0Map_eq`: two elements of $`\Gamma_0(N)`
  have lower-right entries that agree modulo $`N` exactly when their ratio lies in $`\Gamma_1(N)`.
* {forward}`CongruenceSubgroup.mem_Gamma1_iff_toHomUnits_eq_one`: inside $`\Gamma_0(N)`,
  $`\Gamma_1(N)` is the kernel of the unit-valued lower-right entry.
* {forward}`CongruenceSubgroup.Gamma0_normalizes_Gamma1` and
  {forward}`CongruenceSubgroup.Gamma0_le_normalizer_Gamma1`: conjugation by $`\Gamma_0(N)` preserves
  $`\Gamma_1(N)`.
* {forward}`CongruenceSubgroup.Gamma1_map_le_Gamma0_map`: the inclusion
  $`\Gamma_1(N) \le \Gamma_0(N)` after mapping to $`\operatorname{GL}_2(\mathbb{R})`.
* {forward}`CongruenceSubgroup.Gamma1_map_le_Gamma1_map_of_dvd`: the antitonicity
  $`\Gamma_1(N) \le \Gamma_1(M)` for $`M \mid N`, after mapping to
  $`\operatorname{GL}_2(\mathbb{R})`.
* {forward}`CongruenceSubgroup.instIsFiniteRelIndexMapMapGL`: a finite-index subgroup of
  $`\operatorname{SL}(2, \mathbb{Z})` has finite index in every subgroup of
  $`\operatorname{SL}(2, \mathbb{Z})` after mapping to $`\operatorname{GL}_2(\mathbb{R})`.
* {forward}`TauCeti.Gamma1_one_map_eq_SL`: at level one, the image of $`\Gamma_1(1)` in
  $`\operatorname{GL}_2(\mathbb{R})` is the full modular group $`\mathcal{S}\mathcal{L}`.
* {forward}`TauCeti.conjJ_mem_Gamma0`, {forward}`TauCeti.conjJ_mem_Gamma1`: conjugation by
  $`\operatorname{diag}(-1, 1)` ({name}`Matrix.SpecialLinearGroup.conjJ`) preserves $`\Gamma_0(N)`
  and $`\Gamma_1(N)`.
* {forward}`CongruenceSubgroup.conjJ_mem_Gamma_iff`,
  {forward}`CongruenceSubgroup.comap_conjJMulAut_Gamma`,
  {forward}`MonoidHom.Gamma_le_ker_comp_conjJ_iff`: the same reflection preserves $`\Gamma(N)` at
  every level, including zero, so precomposing a representation with it preserves which principal
  congruence subgroups lie in its kernel; this transports congruence levels between conventions that
  invert both modular generators.
* {forward}`MonoidHom.apply_eq_of_Gamma_le_ker`: a representation annihilating $`\Gamma(N)` takes
  equal values on matrices with equal reductions modulo $`N`.
* {forward}`CongruenceSubgroup.mapGL_mem_normalizer_Gamma1_map` and
  {forward}`CongruenceSubgroup.Gamma1_map_inv_conjAct_eq`: the image of $`\Gamma_1(N)` in
  $`\operatorname{GL}_2(S)` is invariant under conjugation by $`\Gamma_0(N)` elements in
  $`\operatorname{GL}_2(S)`, over any commutative ring $`S`, stated as normalizer membership and —
  over $`\mathbb{R}` — as a pointwise conjugation.
  {forward}`CongruenceSubgroup.conjAct_mapGL_mul_smul_Gamma1` is the corresponding level-transfer
  rule after multiplying an arbitrary real matrix on the left.
* {forward}`CongruenceSubgroup.Gamma_map_inv_conjAct_eq`:
  {forward_lean (ns := CongruenceSubgroup)}`(Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)` is
  invariant under conjugation by every element of $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`CongruenceSubgroup.Gamma0Map_toHomUnits_surjective`: every unit of
  {forward_lean}`ZMod N` is the lower-right entry of a matrix in $`\Gamma_0(N)` (via strong
  approximation for $`\operatorname{SL}_2`).
* {forward}`CongruenceSubgroup.exists_mem_Gamma_map_intCast_zmod_eq`: *strong approximation along a
  coprime level* — for coprime $`d` and $`d'`, $`\Gamma(d')` still surjects onto
  $`\operatorname{SL}_2(\mathbb{Z}/d\mathbb{Z})`.
* {forward}`CongruenceSubgroup.exists_map_mul_diagonal_eq`: integral partners for conjugation by
  $`\operatorname{diag}(1, d)` modulo $`M`, preserving $`\Gamma(N)` for every divisor $`N` of $`M`.
* {forward}`CongruenceSubgroup.exists_mem_Gamma0_mul_diagonal_eq`: the partner of
  $`\gamma \in \Gamma_0(N)` for conjugation by $`\operatorname{diag}(1, d)` modulo $`N` lies in
  $`\Gamma_0(N)` and has the same lower right entry.
* {forward}`CongruenceSubgroup.gamma0Twist`: an explicit $`\Gamma_0(N)` element whose lower-right
  entry is any natural number coprime to $`N`.
* {forward}`CongruenceSubgroup.gamma0TwistOfUnit` and
  {forward}`CongruenceSubgroup.Gamma0Map_toHomUnits_gamma0TwistOfUnit`: the Bézout twist taken at a
  representative of a unit $`u` is a $`\Gamma_0(N)` element whose nebentypus label is exactly $`u` —
  the constructive counterpart of
  {forward (full := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective)}`Gamma0Map_toHomUnits_surjective`,
  which gives no control over the entries. Its bottom row is {forward_lean}`(N, (u : ZMod N).val)`,
  by {forward}`CongruenceSubgroup.gamma0TwistOfUnit_apply_one_zero` and
  {forward}`CongruenceSubgroup.gamma0TwistOfUnit_apply_one_one`.
* {forward}`CongruenceSubgroup.neg_one_mem_Gamma0` and
  {forward}`CongruenceSubgroup.Gamma0Map_toHomUnits_negOne`: $`-I \in \Gamma_0(N)`, with lower-right
  entry the unit $`-1`; {forward}`CongruenceSubgroup.Gamma0.negOne` packages $`-I` as an element of
  $`\Gamma_0(N)`, with the simp lemmas {forward}`CongruenceSubgroup.Gamma0.coe_negOne`,
  {forward}`CongruenceSubgroup.Gamma0.negOne_inv` and
  {forward}`CongruenceSubgroup.Gamma0Map_negOne`;
  {forward}`CongruenceSubgroup.neg_one_mem_Gamma1_iff`:
  $`-I \in \Gamma_1(N) \leftrightarrow N \mid 2`, so
  {forward}`CongruenceSubgroup.neg_one_notMem_Gamma1`: $`-I \notin \Gamma_1(N)` for $`N \ge 3`, and
  {forward}`CongruenceSubgroup.neg_one_mem_Gamma_iff`: $`-I \in \Gamma(N) \leftrightarrow N \mid 2`.
* {forward}`CongruenceSubgroup.T_zpow_mem_Gamma1`: every integer power of the translation matrix
  $`T` lies in $`\Gamma_1(N)`, at every level.
* {forward}`CongruenceSubgroup.T_mem_Gamma0`: the translation matrix $`T` lies in $`\Gamma_0(N)`, at
  every level.
* {forward}`CongruenceSubgroup.withCenter_le_Gamma0`: adjoining the centre of
  $`\operatorname{SL}_2(\mathbb{Z})` to a subgroup of $`\Gamma_0(N)` keeps it inside $`\Gamma_0(N)`,
  since $`\Gamma_0(N)` already contains $`-I`; in particular
  {forward}`CongruenceSubgroup.Gamma0_withCenter`: $`\Gamma_0(N)` is unchanged by it.
* {forward}`CongruenceSubgroup.Gamma0_zero_index`: $`\Gamma_0(0)` has index $`0`, the value
  recording an infinite index.
* {forward}`CongruenceSubgroup.Gamma0_one_top`: $`\Gamma_0(1)` is the whole group.
* {forward}`CongruenceSubgroup.Gamma_gcd_eq_sup`: $`\Gamma(\gcd a b) = \Gamma(a) \sqcup \Gamma(b)` —
  Shimura's Lemma 3.28, the Chinese remainder theorem for $`\operatorname{SL}_2`.
* {forward}`CongruenceSubgroup.intCast_mul_apply_one_zero_eq_zero_of_mem_Gamma0_div` and
  {forward}`CongruenceSubgroup.intCast_apply_one_one_eq_of_mem_Gamma0_of_eq`: entry congruences for
  elements of $`\Gamma_0`, the shapes the descent factorisations produce.
* {forward}`CongruenceSubgroup.Gamma_lcm_eq_inf`:
  $`\Gamma(\operatorname{lcm}(a, b)) = \Gamma(a) \sqcap \Gamma(b)`, with the coprime case
  {forward}`CongruenceSubgroup.Gamma_mul_eq_inf_of_coprime`;
  {forward}`CongruenceSubgroup.Gamma0_lcm_eq_inf` and
  {forward}`CongruenceSubgroup.Gamma0_mul_eq_inf_of_coprime` are the same for $`\Gamma_0`, and
  {forward}`CongruenceSubgroup.Gamma1_lcm_eq_inf` for $`\Gamma_1`.
* {forward}`CongruenceSubgroup.exists_mul_eq_of_mem_Gamma1_gcd`: every matrix of
  $`\Gamma_1(\gcd a b)` is a product of one of $`\Gamma_1(a)` and one of $`\Gamma_1(b)`; in
  particular $`\Gamma_1(\gcd a b) = \Gamma_1(a) \sqcup \Gamma_1(b)`
  ({forward}`CongruenceSubgroup.Gamma1_gcd_eq_sup`).
* {forward}`CongruenceSubgroup.normalClosure_T_pow_le_Gamma`: the normal closure of $`T^N` lies in
  $`\Gamma(N)`.
* {forward}`CongruenceSubgroup.isCongruenceSubgroup_top`,
  {forward}`CongruenceSubgroup.not_isCongruenceSubgroup_bot`,
  {forward}`CongruenceSubgroup.isCongruenceSubgroup_Gamma_iff`,
  {forward}`CongruenceSubgroup.isCongruenceSubgroup_Gamma0_iff`,
  {forward}`CongruenceSubgroup.isCongruenceSubgroup_Gamma1_iff`,
  {forward}`CongruenceSubgroup.IsCongruenceSubgroup.inf`,
  {forward}`CongruenceSubgroup.IsCongruenceSubgroup.withCenter`,
  {forward}`CongruenceSubgroup.isCongruenceSubgroup_normalCore_iff`,
  {forward}`CongruenceSubgroup.iInf_Gamma_ne_zero_eq_bot`,
  {forward}`CongruenceSubgroup.iInf_Gamma0_ne_zero_eq_Gamma0_zero`,
  {forward}`CongruenceSubgroup.iInf_Gamma1_ne_zero_eq_Gamma1_zero`: elementary lattice and level
  properties of congruence subgroups, and intersections of $`\Gamma(N)`, $`\Gamma_0(N)` and
  $`\Gamma_1(N)` over $`N \ne 0`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Lemma 3.28.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups Pointwise

variable {N : ℕ}

namespace CongruenceSubgroup

/-- $`\Gamma_1` is antitone in the level: if $`M \mid N` then $`\Gamma_1(N) \le \Gamma_1(M)`, since
reducing the congruences $`a \equiv d \equiv 1`, $`c \equiv 0` modulo {lean}`N` along
{lean}`ZMod N → ZMod M` gives them modulo {lean}`M`. -/
theorem Gamma1_le_Gamma1_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  exact ⟨by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.2⟩

/-- $`\Gamma` is antitone in the level: if $`M \mid N` then $`\Gamma(N) \le \Gamma(M)`. Reduction
modulo {lean}`M` factors through reduction modulo {lean}`N`, so a matrix congruent to the identity
modulo {lean}`N` is congruent to the identity modulo {lean}`M`.
{name}`CongruenceSubgroup.Gamma1_le_Gamma1_of_dvd` and
{forward}`CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd` are the corresponding statements for the other
two families. -/
theorem Gamma_le_Gamma_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma N ≤ Gamma M := fun A hA ↦
  Gamma_mem'.mpr <| by
    -- `ℤ` is initial, so reduction mod `M` *is* reduction mod `N` followed by `ZMod N → ZMod M`
    rw [show (Int.castRingHom (ZMod M) : ℤ →+* ZMod M) =
        (ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)) from Subsingleton.elim _ _,
      ← Matrix.SpecialLinearGroup.map_comp_map, MonoidHom.comp_apply, Gamma_mem'.mp hA, map_one]

/-- A matrix of $`\Gamma(N)` reduces to the identity matrix modulo {lean}`N`. -/
theorem map_eq_one_of_mem_Gamma {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
    RingHom.mapMatrix_apply] using congrArg Subtype.val (Gamma_mem'.mp hγ)

/-- The principal congruence subgroup $`\Gamma(N)` is the kernel of entrywise reduction modulo
{lean}`N`. -/
theorem ker_map_intCast_zmod (N : ℕ) :
    (map (Int.castRingHom (ZMod N)) : SL(2, ℤ) →* SL(2, ZMod N)).ker = Gamma N := (rfl)

/-- The principal congruence subgroup $`\Gamma(N)` is normal in $`\operatorname{SL}(2, \mathbb{Z})`,
being the kernel of reduction modulo {lean}`N`; as an instance, it makes
$`\Gamma / (\Gamma \cap \Gamma(N))` a group for every subgroup $`\Gamma`. -/
instance instNormalGamma (N : ℕ) : (Gamma N).Normal :=
  Gamma_normal N

/-- *Membership in $`\Gamma(N)` as four integer divisibilities*, the principal-subgroup counterpart
of {forward}`mem_Gamma0_iff_dvd` and {forward}`mem_Gamma1_iff_dvd_lowerRow`. Valid at every
{lean}`N`, $`N = 0` included. -/
theorem mem_Gamma_iff_dvd {N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ Gamma N ↔
      (N : ℤ) ∣ γ 0 0 - 1 ∧ (N : ℤ) ∣ γ 0 1 ∧ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1 := by
  rw [Gamma_mem]
  simp only [eq_comm (b := (1 : ZMod N)), ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

section

attribute [local instance] Gamma_normal

/-- *Canonical isomorphism {lean}`(SL(2, ℤ) ⧸ Γ(N)) ≃* SL(2, ZMod N)`* induced by entrywise
reduction modulo {lean}`N` and strong approximation
({name}`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`). -/
noncomputable def quotientGammaEquiv (N : ℕ) :
    (SL(2, ℤ) ⧸ Gamma N) ≃* SL(2, ZMod N) :=
  QuotientGroup.liftEquiv (Gamma N)
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    (ker_map_intCast_zmod N).symm

/-- {lean}`quotientGammaEquiv N` evaluates on coset representatives by entrywise reduction modulo
{lean}`N`. -/
@[simp]
theorem quotientGammaEquiv_mk (N : ℕ) (γ : SL(2, ℤ)) :
    quotientGammaEquiv N (QuotientGroup.mk γ) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :=
  QuotientGroup.liftEquiv_mk _ _ _ γ

end

/-- *The index of the principal congruence subgroup* is the order of
$`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})`: $`\Gamma(N)` is the kernel of reduction modulo
{lean}`N`, which is surjective by strong approximation
({name}`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`). At $`N = 0` both sides are $`0`. -/
theorem index_Gamma (N : ℕ) : (Gamma N).index = Nat.card SL(2, ZMod N) := by
  let := Gamma_normal N
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientGammaEquiv N).toEquiv]

/-- Reduction
$`\operatorname{SL}_2(\mathbb{Z}) \to \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \langle -1 \rangle`
is surjective. -/
theorem mk'_comp_map_intCast_zmod_surjective :
    Function.Surjective ((QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod N)))).comp
      (map (Int.castRingHom (ZMod N)))) :=
  (QuotientGroup.mk'_surjective _).comp map_intCast_zmod_surjective

/-- The kernel of the reduction
$`\operatorname{SL}_2(\mathbb{Z}) \to \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \langle -1 \rangle`
is $`\Gamma(N) \sqcup \langle-1\rangle`.
-/
theorem ker_mk'_comp_map_intCast_zmod :
    ((QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod N)))).comp
      (map (Int.castRingHom (ZMod N)))).ker = Gamma N ⊔ Subgroup.zpowers (-1) := by
  have hneg : map (Int.castRingHom (ZMod N)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j
    simp
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hneg, ← MonoidHom.map_zpowers,
    Subgroup.comap_map_eq, ker_map_intCast_zmod, sup_comm]

/-- $`\Gamma(2)` has index $`6 = |\operatorname{SL}_2(\mathbb{F}_2)|` in
$`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem index_Gamma_two : (Gamma 2).index = 6 := by
  rw [index_Gamma, Matrix.card_SL_field]
  simp [Fin.prod_univ_two, ZMod.card]

/-- $`\Gamma(3)` has index $`24 = |\operatorname{SL}_2(\mathbb{F}_3)|` in
$`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem index_Gamma_three : (Gamma 3).index = 24 := by
  rw [index_Gamma, Matrix.card_SL_field]
  simp [Fin.prod_univ_two, ZMod.card]

/-- *$`\Gamma_0(N)` membership as an integer divisibility.* {name}`CongruenceSubgroup.Gamma0_mem`
states it as a congruence in {lean}`ZMod N`; this is the same fact with the congruence already
discharged into {lean}`(N : ℤ) ∣ A 1 0`, which is the form a proof needs whenever it wants to name
the quotient.

It holds at every level, $`N = 0` included, where both sides say {lean}`A 1 0 = 0`. -/
theorem mem_Gamma0_iff_dvd {N : ℕ} {A : SL(2, ℤ)} : A ∈ Gamma0 N ↔ (N : ℤ) ∣ A 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ N)

/-- A matrix of $`\Gamma_0(L)`, for $`N \cdot M \mid L` and $`M \cdot M \mid L`, has lower-left
entry $`M \cdot M \cdot c` with $`N \mid M \cdot c`.

It holds for every {lean}`M`, $`M = 0` included, where $`M \cdot M \mid L` forces $`L = 0`. -/
theorem exists_eq_mul_mul_of_mem_Gamma0 {M N L : ℕ} (hNL : N * M ∣ L)
    (hML : M * M ∣ L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    ∃ c : ℤ, γ 1 0 = M * M * c ∧ (N : ℤ) ∣ M * c := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨y, rfl⟩ := hML
  refine ⟨y * x, by rw [hx]; push_cast; ring, ?_⟩
  have hNy : N ∣ M * y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    have : M * N ∣ M * (M * y) := by simpa [mul_comm N M, mul_assoc] using hNL
    exact (Nat.mul_dvd_mul_iff_left hM).mp this
  have := (Int.natCast_dvd_natCast.mpr hNy).mul_right x
  push_cast at this
  simpa [mul_assoc] using this

/-- $`\Gamma_0` is antitone in the level: if $`M \mid N` then $`\Gamma_0(N) \le \Gamma_0(M)`. -/
theorem Gamma0_le_Gamma0_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA

/-- *$`\Gamma_1(N)` is the fibre of {name}`Gamma0Map` over $`1`.* A matrix lies in $`\Gamma_1(N)`
exactly when it lies in $`\Gamma_0(N)` and its lower-right entry is $`1` modulo {lean}`N`; the
congruence $`a \equiv 1` that {name}`CongruenceSubgroup.Gamma1_mem` also asks for is then forced by
the determinant. This is the form in which membership is checked whenever a construction produces a
$`\Gamma_0(N)` matrix and controls only its lower-right entry. -/
theorem mem_Gamma1_iff {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ γ ∈ Gamma0 N ∧ ((γ 1 1 : ℤ) : ZMod N) = 1 :=
  ⟨fun h ↦ ⟨Gamma1_le_Gamma0 N h, (Gamma1_mem N γ).mp h |>.2.1⟩,
    fun ⟨h₀, h₁⟩ ↦ (Gamma1_mem N γ).mpr ((Gamma1_to_Gamma0_mem ⟨γ, h₀⟩).mp h₁)⟩

/-- *$`\Gamma_1(N)` membership is exactly two divisibilities on the lower row*,
$`(N : \mathbb{Z}) \mid c` and $`(N : \mathbb{Z}) \mid d - 1`: {name}`mem_Gamma1_iff` with both
conditions read in $`\mathbb{Z}`, as {name}`mem_Gamma0_iff_dvd` reads {name}`Gamma0_mem`. The
congruence $`a \equiv 1` is forced by the determinant, so it is omitted. Integer divisibilities are
the form an explicitly constructed matrix has; {forward}`mem_Gamma1_of_dvd_lowerRow` is the
unbundled {name}`Iff.mpr`. -/
theorem mem_Gamma1_iff_dvd_lowerRow {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1 :=
  mem_Gamma1_iff.trans <| mem_Gamma0_iff_dvd.and <| eq_comm.trans <| by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one]

/-- *$`\Gamma_1(N)` membership from two divisibilities on the lower row*, the {name}`Iff.mpr`
direction of {name}`mem_Gamma1_iff_dvd_lowerRow` with the conjunction unbundled — the shape a
construction that has just built an explicit matrix wants to apply. When the two divisibilities
arrive as one conjunction, pass it to {lean}`mem_Gamma1_iff_dvd_lowerRow.mpr` directly rather than
destructuring it. -/
theorem mem_Gamma1_of_dvd_lowerRow {γ : SL(2, ℤ)} (h10 : (N : ℤ) ∣ γ 1 0)
    (h11 : (N : ℤ) ∣ γ 1 1 - 1) : γ ∈ Gamma1 N :=
  mem_Gamma1_iff_dvd_lowerRow.mpr ⟨h10, h11⟩

/-- *Two matrices lie in one right coset of $`\Gamma_1(N)` exactly when their lower rows agree
modulo {lean}`N`*: $`A \cdot B^{-1} \in \Gamma_1(N)` if and only if
$`(N : \mathbb{Z}) \mid c_A - c_B` and $`(N : \mathbb{Z}) \mid d_A - d_B`. So the right cosets
$`\Gamma_1(N) \backslash \operatorname{SL}(2, \mathbb{Z})` are read off from lower rows modulo
{lean}`N`; at $`B = 1` this is {name}`mem_Gamma1_iff_dvd_lowerRow`. -/
theorem mul_inv_mem_Gamma1_iff_dvd_sub {A B : SL(2, ℤ)} :
    A * B⁻¹ ∈ Gamma1 N ↔ (N : ℤ) ∣ A 1 0 - B 1 0 ∧ (N : ℤ) ∣ A 1 1 - B 1 1 := by
  have hB := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one B
  have h10 : (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  have h11 : (A * B⁻¹) 1 1 = -(A 1 0 * B 0 1) + A 1 1 * B 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  rw [mem_Gamma1_iff_dvd_lowerRow, h10, h11]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 0 0 + y * B 1 0, ?_⟩, ⟨x * B 0 1 + y * B 1 1, ?_⟩⟩
    · linear_combination B 0 0 * hx + B 1 0 * hy - A 1 0 * hB
    · linear_combination B 0 1 * hx + B 1 1 * hy - A 1 1 * hB
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 1 1 - y * B 1 0, ?_⟩, ⟨y * B 0 0 - x * B 0 1, ?_⟩⟩
    · linear_combination B 1 1 * hx - B 1 0 * hy
    · linear_combination B 0 0 * hy - B 0 1 * hx + hB

/-- If $`\sigma \in \operatorname{SL}_2(\mathbb{Z})` carries an integral matrix that is
$`\begin{pmatrix} 1 & * \\ 0 & * \end{pmatrix}` modulo {lean}`N` to another such matrix, then
$`\sigma \in \Gamma_1(N)`: the first column of $`\sigma B = B'` gives $`\sigma_{00} \equiv 1` and
$`\sigma_{10} \equiv 0`, and the determinant then gives $`\sigma_{11} \equiv 1`. -/
theorem mem_Gamma1_of_mul_eq {σ : SL(2, ℤ)} {B B' : Matrix (Fin 2) (Fin 2) ℤ}
    (hσB : (σ : Matrix (Fin 2) (Fin 2) ℤ) * B = B')
    (hB00 : ((B 0 0 : ℤ) : ZMod N) = 1) (hB10 : ((B 1 0 : ℤ) : ZMod N) = 0)
    (hB'00 : ((B' 0 0 : ℤ) : ZMod N) = 1) (hB'10 : ((B' 1 0 : ℤ) : ZMod N) = 0) :
    σ ∈ Gamma1 N := by
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 0 0 : ℤ) : ZMod N)) hσB
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 1 0 : ℤ) : ZMod N)) hσB
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  push_cast at e00 e10
  rw [hB00, hB10, hB'00] at e00
  rw [hB00, hB10, hB'10] at e10
  have hσdet := congrArg (Int.cast : ℤ → ZMod N) σ.fin_two_mul_sub_mul_eq_one
  push_cast at hσdet
  have hσ00 : ((σ 0 0 : ℤ) : ZMod N) = 1 := by simpa using e00
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := by simpa using e10
  exact (Gamma1_mem N σ).mpr ⟨hσ00, by simpa [hσ00, hσ10] using hσdet, hσ10⟩

/-- *The diagonal entries of a $`\Gamma_0(M)` matrix are mutually inverse modulo {lean}`M`*: the
determinant identity $`ad - bc = 1` with the $`bc` term killed by $`M \mid c`. It refines
{forward}`CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0` by naming the inverse. -/
theorem intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 {M : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    ((γ 0 0 : ℤ) : ZMod M) * ((γ 1 1 : ℤ) : ZMod M) = 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have h := congrArg (Int.cast : ℤ → ZMod M) hdet
  push_cast at h
  rw [Gamma0_mem.mp hγ] at h
  linear_combination h

/-- The upper-left entry of a $`\Gamma_0(N)` matrix is a unit modulo {lean}`N`: the determinant is
one and the lower-left entry vanishes modulo {lean}`N`, so $`ad \equiv 1`. -/
theorem isUnit_intCast_apply_zero_zero_of_mem_Gamma0 {N : ℕ} {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N) :
    IsUnit ((σ.val 0 0 : ℤ) : ZMod N) := by
  have h10 : ((σ.val 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hσ
  have hdet : σ.val 0 0 * σ.val 1 1 - σ.val 0 1 * σ.val 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one σ
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod N)) hdet
  push_cast at hcast
  rw [h10, mul_zero, sub_zero] at hcast
  exact IsUnit.of_mul_eq_one _ hcast

/-- The lower-right entry of a $`\Gamma_0(N)` matrix is a unit modulo {lean}`N`, with inverse the
upper-left entry ({name}`intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0`). -/
theorem isUnit_intCast_apply_one_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsUnit ((γ 1 1 : ℤ) : ZMod N) :=
  IsUnit.of_mul_eq_one_right _ (intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ)

/-- The lower-right entry of a $`\Gamma_0(N)` matrix is coprime to {lean}`N`: the determinant
identity $`ad - bc = 1` combined with $`(N : \mathbb{Z}) \mid c` gives a Bézout relation for $`d`
and {lean}`N`. -/
theorem isCoprime_apply_one_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsCoprime (γ 1 1) (N : ℤ) := by
  obtain ⟨q, hq⟩ := mem_Gamma0_iff_dvd.mp hγ
  exact ⟨γ 0 0, -(γ 0 1 * q),
    by linear_combination Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ + γ 0 1 * hq⟩

/-- The lower-right entry of a $`\Gamma_0(N)` matrix at an even level {lean}`N` is odd. -/
theorem odd_apply_one_one_of_mem_Gamma0 {N : ℕ} (hN : Even N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : Odd (γ 1 1) :=
  γ.odd_apply_one_of_even_apply_zero
    (even_iff_two_dvd.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hN))
      (mem_Gamma0_iff_dvd.mp hγ)))

/-- *The first column of a $`\Gamma_0(N)` matrix collapses under a natural-number shear*:
$`a + j c \equiv a` modulo {lean}`N` for every $`j : \mathbb{N}`, because $`c \equiv 0`. Stated with
the casts already distributed, since that — not the cast of the sum — is the {tactic}`simp` normal
form. -/
@[simp] theorem intCast_add_natCast_mul_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    ((γ 0 0 : ℤ) : ZMod N) + (j : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
  rw [Gamma0_mem.mp hγ, mul_zero, add_zero]

/-- *The sheared entry is still a unit*, for every $`j : \mathbb{N}`: it _is_ the upper-left entry
modulo {lean}`N`, which {name}`isUnit_intCast_apply_zero_zero_of_mem_Gamma0` knows to be a unit. -/
theorem isUnit_intCast_add_natCast_mul_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    IsUnit (((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N)) := by
  have h : ((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
    push_cast
    exact intCast_add_natCast_mul_of_mem_Gamma0 hγ j
  rw [h]
  exact isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hγ

/-- Conjugation by a {lean}`Gamma0 N` element preserves {lean}`Gamma1 N`.
This is the foundation for the diamond operator $`\langle d\rangle` on modular forms. -/
theorem Gamma0_normalizes_Gamma1 (g : ↥(Gamma0 N)) (h : SL(2, ℤ)) (hh : h ∈ Gamma1 N) :
    (g : SL(2, ℤ)) * h * (g : SL(2, ℤ))⁻¹ ∈ Gamma1 N :=
  (Gamma1_mem _ _).mpr <| (Gamma1_to_Gamma0_mem _).mp <|
    (Gamma0Map N).normal_ker.conj_mem ⟨h, Gamma1_le_Gamma0 N hh⟩
      ((Gamma1_to_Gamma0_mem _).mpr ((Gamma1_mem _ _).mp hh)) g

/-- $`\Gamma_0(N)` lies in the normaliser of $`\Gamma_1(N)`: the statement of
{name}`Gamma0_normalizes_Gamma1` in the form the coset combinatorics of the Petersson product
consumes. -/
theorem Gamma0_le_normalizer_Gamma1 (N : ℕ) :
    Gamma0 N ≤ Subgroup.normalizer (Gamma1 N : Set SL(2, ℤ)) := fun g hg ↦
  Subgroup.mem_normalizer_iff.mpr fun h ↦
    ⟨Gamma0_normalizes_Gamma1 ⟨g, hg⟩ h, fun hh ↦ by
      simpa [mul_assoc] using
        Gamma0_normalizes_Gamma1 ⟨g⁻¹, (Gamma0 N).inv_mem hg⟩ _ hh⟩

/-- The inclusion $`\Gamma_1(N) \le \Gamma_0(N)`, transported to $`\operatorname{GL}_2(\mathbb{R})`.
-/
theorem Gamma1_map_le_Gamma0_map (N : ℕ) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma0 N).map (mapGL ℝ) :=
  Subgroup.map_mono (Gamma1_le_Gamma0 N)

/-- The antitonicity $`\Gamma_1(N) \le \Gamma_1(M)` for $`M \mid N`, transported to
$`\operatorname{GL}_2(\mathbb{R})`. This is the inclusion along which a form of level {lean}`M` is
read as a form of level {lean}`N`. -/
theorem Gamma1_map_le_Gamma1_map_of_dvd {M N : ℕ} (h : M ∣ N) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma1 M).map (mapGL ℝ) :=
  Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h)

/-- The index of a subgroup of $`\operatorname{SL}(2, \mathbb{Z})` equals the number of cosets of
its real matrix image in {lean}`𝒮ℒ`. -/
theorem _root_.Subgroup.card_quotient_mapGL_eq_index (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ) = Γ.index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]

/-- A finite-index subgroup of $`\operatorname{SL}(2, \mathbb{Z})` has finite index in every
subgroup of $`\operatorname{SL}(2, \mathbb{Z})` after mapping to $`\operatorname{GL}_2(\mathbb{R})`,
so the trace between the two images is defined. This covers, for instance, $`\Gamma(N)` in
$`\Gamma_1(N)` and $`\Gamma_1(N)` in $`\Gamma_0(N)`. -/
instance instIsFiniteRelIndexMapMapGL (H K : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (H.map (mapGL ℝ)).IsFiniteRelIndex (K.map (mapGL ℝ)) :=
  Subgroup.IsFiniteRelIndex.map (mapGL ℝ) Subgroup.isFiniteRelIndex_of_finiteIndex

/-- *$`\Gamma_0(N)` normalizes $`\Gamma_1(N)` after mapping to $`\operatorname{GL}_2(S)`*, for any
commutative ring {lean}`S`. This is {name}`Gamma0_normalizes_Gamma1` transported along the monoid
homomorphism $`\operatorname{mapGL}(S)`: the conjugate of an integral witness is again one.

The ring is arbitrary because both rings occur: the slash action of a modular form lives over
$`\mathbb{R}`, while the Hecke triples of $`\Gamma_0(N)` and $`\Gamma_1(N)` live over $`\mathbb{Q}`.
-/
theorem mapGL_mem_normalizer_Gamma1_map (S : Type*) [CommRing S] (g : ↥(Gamma0 N)) :
    mapGL S (g : SL(2, ℤ)) ∈
      Subgroup.normalizer (((Gamma1 N).map (mapGL S) : Subgroup (GL (Fin 2) S)) :
        Set (GL (Fin 2) S)) := by
  exact Subgroup.le_normalizer_map (H := Gamma1 N) (mapGL S)
    (Subgroup.mem_map.mpr ⟨g, Gamma0_le_normalizer_Gamma1 N g.property, rfl⟩)

/-- {lean}`(Gamma1 N).map (mapGL ℝ)` is invariant under conjugation by {lean}`Gamma0 N` elements in
$`\operatorname{GL}_2(\mathbb{R})`: the pointwise-conjugation form of
{name}`mapGL_mem_normalizer_Gamma1_map`. -/
theorem Gamma1_map_inv_conjAct_eq (g : ↥(Gamma0 N)) :
    ConjAct.toConjAct (mapGL ℝ (g : SL(2, ℤ)))⁻¹ •
    (Gamma1 N).map (mapGL ℝ) = (Gamma1 N).map (mapGL ℝ) :=
  Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.inv_mem _ (mapGL_mem_normalizer_Gamma1_map ℝ g))

/-- The real image of $`\Gamma(N)` is invariant under conjugation by every integral determinant-one
matrix, since $`\Gamma(N)` is normal in $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem Gamma_map_inv_conjAct_eq (N : ℕ) (γ : SL(2, ℤ)) :
    ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Gamma N).map (mapGL ℝ) =
      (Gamma N).map (mapGL ℝ) := by
  apply Subgroup.conjAct_pointwise_smul_eq_self
  apply Subgroup.inv_mem
  exact Subgroup.le_normalizer_map (H := Gamma N) (mapGL ℝ)
    (Subgroup.mem_map.mpr ⟨γ, by simp [Subgroup.normalizer_eq_top], rfl⟩)

/-- Left multiplication by an element of $`\Gamma_0(N)` does not change the conjugated real
$`\Gamma_1(N)`-level. -/
theorem conjAct_mapGL_mul_smul_Gamma1 {A : SL(2, ℤ)} (hA : A ∈ Gamma0 N)
    (x : GL (Fin 2) ℝ) :
    ConjAct.toConjAct (mapGL ℝ A * x)⁻¹ • (Gamma1 N).map (mapGL ℝ) =
      ConjAct.toConjAct x⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
  rw [_root_.mul_inv_rev, map_mul, mul_smul, Gamma1_map_inv_conjAct_eq ⟨A, hA⟩]

/-- If two $`\Gamma_0(N)` elements have equal image under {name}`Gamma0Map`, their ratio
$`g_1 \cdot g_2^{-1}` lies in $`\Gamma_1(N)` (as an $`\operatorname{SL}_2(\mathbb{Z})` element). -/
lemma mul_inv_mem_Gamma1_of_Gamma0Map_eq (g₁ g₂ : ↥(Gamma0 N))
    (heq : Gamma0Map N g₁ = Gamma0Map N g₂) :
    ((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))⁻¹) ∈ Gamma1 N := by
  have hker : g₁ * g₂⁻¹ ∈ (Gamma0Map N).ker := by
    rw [← div_eq_mul_inv]
    exact (MonoidHom.div_mem_ker_iff (Gamma0Map N)).mpr heq
  exact (Gamma1_mem _ _).mpr <| (Gamma1_to_Gamma0_mem _).mp hker

/-- *Two $`\Gamma_0(N)` elements have lower-right entries that agree modulo {lean}`N` exactly when
their ratio lies in $`\Gamma_1(N)`.* The {name}`Iff.mpr` direction is
{name}`mul_inv_mem_Gamma1_of_Gamma0Map_eq`; the converse reads the membership back through
{name}`Gamma1_mem'`, which says that {lean}`Gamma0Map N` is trivial on $`\Gamma_1(N)`. -/
lemma mul_inv_mem_Gamma1_iff_Gamma0Map_eq (g₁ g₂ : ↥(Gamma0 N)) :
    ((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))⁻¹) ∈ Gamma1 N ↔ Gamma0Map N g₁ = Gamma0Map N g₂ := by
  refine ⟨fun hmem ↦ ?_, mul_inv_mem_Gamma1_of_Gamma0Map_eq g₁ g₂⟩
  have hcoe : ((g₁ * g₂⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)) ∈ Gamma1 N := by
    rwa [Subgroup.coe_mul, Subgroup.coe_inv]
  have hker : (g₁ * g₂⁻¹ : ↥(Gamma0 N)) ∈ (Gamma0Map N).ker :=
    Gamma1_mem'.mp ((Gamma1_to_Gamma0_mem _).mpr ((Gamma1_mem _ _).mp hcoe))
  rw [← div_eq_mul_inv] at hker
  exact (MonoidHom.div_mem_ker_iff (Gamma0Map N)).mp hker

/-- *The value of Mathlib's {name}`Gamma0Map`*: the lower-right entry of the matrix, reduced mod
{lean}`N`.

{name}`Gamma0Map` is a bare {name}`MonoidHom.mk`, so this holds definitionally; naming it keeps that
one definitional step out of the {tactic}`simp` sets that consume it, and gives downstream files a
lemma to rewrite with instead of unfolding the definition. -/
theorem Gamma0Map_apply (g : ↥(Gamma0 N)) :
    Gamma0Map N g = (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) := (rfl)

/-- *An element of $`\Gamma_0(N)` lies in $`\Gamma_1(N)` exactly when its diamond label is $`1`*:
{name}`mem_Gamma1_iff` read through the unit-valued lower-right entry
{lean}`(Gamma0Map N).toHomUnits`. -/
theorem mem_Gamma1_iff_toHomUnits_eq_one (g : ↥(Gamma0 N)) :
    (g : SL(2, ℤ)) ∈ Gamma1 N ↔ (Gamma0Map N).toHomUnits g = 1 := by
  rw [mem_Gamma1_iff, Units.ext_iff, MonoidHom.coe_toHomUnits, Gamma0Map_apply, Units.val_one]
  exact and_iff_right g.property

/-- {lean}`(Gamma0Map N).toHomUnits` is surjective: every unit
$`u \in (\mathbb{Z}/N\mathbb{Z})^\times` is realized as the lower-right entry of some
{forward_lean}`g ∈ Gamma0 N`, by strong approximation for $`\operatorname{SL}_2`. -/
theorem Gamma0Map_toHomUnits_surjective :
    Function.Surjective ((Gamma0Map N).toHomUnits) := fun u ↦ by
  -- the unit diagonal `diag(u⁻¹, u)` of `SL₂(ZMod N)` lifts to `SL₂(ℤ)`
  let D := Matrix.SpecialLinearGroup.diag2nUnit (one_ne_zero : (1 : Fin 2) ≠ 0) u
  obtain ⟨g, hg⟩ := map_intCast_zmod_surjective D
  have hentry : ∀ i j, ((g i j : ℤ) : ZMod N) = D.val i j := fun i j => by
    have h := congrArg
      (fun A : SpecialLinearGroup (Fin 2) (ZMod N) => (A : Matrix (Fin 2) (Fin 2) (ZMod N)) i j)
      hg
    simpa only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      using h
  have h10 : ((g 1 0 : ℤ) : ZMod N) = 0 := by rw [hentry]; simp [D]
  have h11 : ((g 1 1 : ℤ) : ZMod N) = u := by rw [hentry]; simp [D]
  exact ⟨⟨g, Gamma0_mem.mpr h10⟩, Units.ext (by simpa [Gamma0Map] using h11)⟩

/-- The index of $`\Gamma_1(N)` is the index of $`\Gamma_0(N)` multiplied by the number of units
modulo {lean}`N`. This includes level zero, using the natural-cardinality convention for infinite
indices. -/
theorem Gamma1_index (N : ℕ) :
    (Gamma1 N).index = Nat.card (ZMod N)ˣ * (Gamma0 N).index := by
  have hker : (Gamma1 N).subgroupOf (Gamma0 N) = (Gamma0Map N).toHomUnits.ker := by
    ext g
    exact mem_Gamma1_iff_toHomUnits_eq_one g
  rw [← Subgroup.relIndex_mul_index (Gamma1_le_Gamma0 N), Subgroup.relIndex, hker,
    Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _
      Gamma0Map_toHomUnits_surjective, Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- A Bézout matrix with bottom row $`(N, p)`, for {lean}`p` coprime to {lean}`N`. -/
noncomputable def gamma0Twist (N p : ℕ) (h : Nat.Coprime p N) : SL(2, ℤ) :=
  ((Nat.isCoprime_iff_coprime.mpr h.symm : IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose

/-- The lower-left entry of the Bézout twist is {lean}`N`. -/
@[simp] lemma gamma0Twist_apply_one_zero {p : ℕ} (h : Nat.Coprime p N) :
    gamma0Twist N p h 1 0 = (N : ℤ) := by
  exact ((Nat.isCoprime_iff_coprime.mpr h.symm :
    IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose_spec.1

/-- The lower-right entry of the Bézout twist is {lean}`p`. -/
@[simp] lemma gamma0Twist_apply_one_one {p : ℕ} (h : Nat.Coprime p N) :
    gamma0Twist N p h 1 1 = (p : ℤ) := by
  exact ((Nat.isCoprime_iff_coprime.mpr h.symm :
    IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose_spec.2

/-- The Bézout twist lies in $`\Gamma_0(N)`. -/
lemma gamma0Twist_mem_Gamma0 {p : ℕ} (h : Nat.Coprime p N) : gamma0Twist N p h ∈ Gamma0 N := by
  rw [Gamma0_mem, gamma0Twist_apply_one_zero h]
  simp

/-- The unit-valued lower-right entry of the Bézout twist is the residue class of {lean}`p`. -/
lemma Gamma0Map_toHomUnits_gamma0Twist {p : ℕ} (h : Nat.Coprime p N) :
    (Gamma0Map N).toHomUnits ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩ =
      ZMod.unitOfCoprime p h :=
  Units.ext (by simp [Gamma0Map_apply, gamma0Twist_apply_one_one h])

/-- The Bézout twist at a representative of a unit: {name}`gamma0Twist` at
{forward_lean}`p = (u : ZMod N).val`. Its bottom row is {lean}`(N, (u : ZMod N).val)`, which is what
{forward}`gamma0TwistOfUnit_apply_one_zero` and {forward}`gamma0TwistOfUnit_apply_one_one` record.
-/
noncomputable def gamma0TwistOfUnit (u : (ZMod N)ˣ) : SL(2, ℤ) :=
  gamma0Twist N (u : ZMod N).val (ZMod.val_coe_unit_coprime u)

/-- The lower-left entry of the Bézout twist at a unit is {lean}`N`. -/
@[simp] lemma gamma0TwistOfUnit_apply_one_zero (u : (ZMod N)ˣ) :
    gamma0TwistOfUnit u 1 0 = (N : ℤ) := by
  rw [gamma0TwistOfUnit, gamma0Twist_apply_one_zero]

/-- The lower-right entry of the Bézout twist at a unit is the chosen representative of {lean}`u`.
-/
@[simp] lemma gamma0TwistOfUnit_apply_one_one (u : (ZMod N)ˣ) :
    gamma0TwistOfUnit u 1 1 = ((u : ZMod N).val : ℤ) := by
  rw [gamma0TwistOfUnit, gamma0Twist_apply_one_one]

/-- The Bézout twist at a unit lies in $`\Gamma_0(N)`. -/
lemma gamma0TwistOfUnit_mem_Gamma0 (u : (ZMod N)ˣ) : gamma0TwistOfUnit u ∈ Gamma0 N := by
  rw [Gamma0_mem, gamma0TwistOfUnit_apply_one_zero]
  simp

/-- *The Bézout twist at a representative of {lean}`u` lifts {lean}`u`.* The nebentypus reads the
lower-right entry, and there that entry is {lean}`(u : ZMod N).val`.

This is the constructive form of {name}`Gamma0Map_toHomUnits_surjective`: that lemma produces _some_
preimage of {lean}`u`, whereas this one names an explicit matrix whose bottom row is
{lean}`(N, u.val)`, which is what an argument comparing the entries of two lifts needs. -/
@[simp] lemma Gamma0Map_toHomUnits_gamma0TwistOfUnit [NeZero N] (u : (ZMod N)ˣ) :
    (Gamma0Map N).toHomUnits ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ = u :=
  Units.ext <| by
    rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply, gamma0TwistOfUnit_apply_one_one,
      Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]

/-- $`-I` lies in $`\Gamma_0(N)`: its lower-left entry is $`0`. -/
theorem neg_one_mem_Gamma0 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  simp

/-- *Adjoining the centre keeps a subgroup of $`\Gamma_0(N)` inside $`\Gamma_0(N)`.* The central
factor is absorbed: the centre of $`\operatorname{SL}_2(\mathbb{Z})` is $`\{\pm I\}`, and $`-I`
already lies in $`\Gamma_0(N)`.

{name}`Subgroup.withCenter` is the enlargement that makes "this subgroup contains $`-I`" true,
which matters because $`\Gamma_1(N)` does not contain $`-I` once $`N \nmid 2`; this lemma says the
enlargement is free as far as $`\Gamma_0(N)` is concerned. -/
theorem withCenter_le_Gamma0 {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma0 N) :
    H.withCenter ≤ Gamma0 N :=
  Subgroup.withCenter_le_iff.mpr ⟨hH, fun _ hγ ↦ by
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hγ with rfl | rfl
    · exact one_mem _
    · exact neg_one_mem_Gamma0⟩

/-- $`\Gamma_0(N)` already contains the centre $`\{\pm I\}` of $`\operatorname{SL}_2(\mathbb{Z})`,
so adjoining it changes nothing. -/
@[simp]
theorem Gamma0_withCenter : (Gamma0 N).withCenter = Gamma0 N :=
  le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 N).le_withCenter

/-- $`-I \in \Gamma_0(N)`, packaged as an element of the subgroup. It is the representative through
which the diamond operator at $`-1` is computed. -/
def Gamma0.negOne (N : ℕ) : ↥(Gamma0 N) := ⟨-1, neg_one_mem_Gamma0⟩

@[simp]
lemma Gamma0.coe_negOne (N : ℕ) : (Gamma0.negOne N : SL(2, ℤ)) = -1 := (rfl)

/-- $`-I \in \Gamma_0(N)` is an involution. -/
@[simp]
lemma Gamma0.negOne_inv (N : ℕ) : (Gamma0.negOne N)⁻¹ = Gamma0.negOne N :=
  Subtype.ext <| by simp

/-- The lower-right entry of $`-I \in \Gamma_0(N)` is $`-1`. -/
@[simp]
theorem Gamma0Map_negOne : Gamma0Map N (Gamma0.negOne N) = -1 := by
  simp [Gamma0Map_apply, Gamma0.coe_negOne]

/-- The unit-valued lower-right entry of $`-I \in \Gamma_0(N)` is the unit $`-1`. -/
@[simp]
theorem Gamma0Map_toHomUnits_negOne :
    (Gamma0Map N).toHomUnits (Gamma0.negOne N) = -1 :=
  Units.ext (by simp)

/-- $`-I` lies in $`\Gamma_1(N)` exactly when $`N \mid 2`, i.e. for $`N \in \{1, 2\}`. This is the
degenerate range in which $`\Gamma_1(N)` contains $`-I`, so that all odd-weight forms for it vanish.
-/
theorem neg_one_mem_Gamma1_iff : (-1 : SL(2, ℤ)) ∈ Gamma1 N ↔ N ∣ 2 := by
  simp [Gamma1_mem, ZMod.neg_one_eq_one_iff, Nat.dvd_prime Nat.prime_two]

/-- $`-I \notin \Gamma_1(N)` once $`N \ge 3`. -/
theorem neg_one_notMem_Gamma1 (hN : 3 ≤ N) : (-1 : SL(2, ℤ)) ∉ Gamma1 N := fun h ↦ by
  have := Nat.le_of_dvd two_pos (neg_one_mem_Gamma1_iff.mp h)
  omega

/-- $`-I` lies in $`\Gamma(N)` exactly when $`N \mid 2`, i.e. for $`N \in \{1, 2\}`: $`-I \equiv I`
modulo {lean}`N` exactly when $`N \mid 2`. -/
theorem neg_one_mem_Gamma_iff : (-1 : SL(2, ℤ)) ∈ Gamma N ↔ N ∣ 2 := by
  simp [Gamma_mem, ZMod.neg_one_eq_one_iff, Nat.dvd_prime Nat.prime_two]

/-- The trace of an element of $`\Gamma_1(N)` is congruent to $`2` modulo {lean}`N`. -/
theorem dvd_two_sub_trace_of_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    (N : ℤ) ∣ 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  obtain ⟨ha, hd, -⟩ := (Gamma1_mem N γ).mp hγ
  simp only [Matrix.trace_fin_two, Int.cast_sub, Int.cast_add, Int.cast_ofNat, ha, hd]
  ring

/-- If a conjugate $`\gamma g \gamma^{-1}` lies in $`\Gamma_1(N)`, then the trace of {lean}`g` is
congruent to $`2` modulo {lean}`N`, as conjugation preserves the trace. -/
theorem dvd_two_sub_trace_of_conj_mem_Gamma1 {γ g : SL(2, ℤ)} (h : γ * g * γ⁻¹ ∈ Gamma1 N) :
    (N : ℤ) ∣ 2 - (g : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  simpa only [Matrix.SpecialLinearGroup.trace_mul_mul_inv] using dvd_two_sub_trace_of_mem_Gamma1 h

/-- The trace of an element of $`\Gamma(N)` is congruent to $`2` modulo $`N^2`. -/
theorem sq_dvd_two_sub_trace_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (N : ℤ) ^ 2 ∣ 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  obtain ⟨A, hA⟩ := Matrix.exists_eq_one_add_smul_of_map_eq_one _ (map_eq_one_of_mem_Gamma hγ)
  refine ⟨A.det, ?_⟩
  rw [← Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one γ.det_coe, hA, sub_add_cancel_left]
  rw [Matrix.det_neg, Matrix.det_smul, Fintype.card_fin]
  ring

/-- *A trace other than $`2` in $`\Gamma(N)` is at least $`N^2 - 2` in absolute value.* The trace is
$`2 - k N^2` for an integer $`k` ({name}`sq_dvd_two_sub_trace_of_mem_Gamma`), and $`k \ne 0` unless
the trace is $`2`. In particular every hyperbolic element of $`\Gamma(N)` has $`|tr| \ge N^2 - 2`.
-/
theorem sq_sub_two_le_abs_trace_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (htr : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 2) :
    (N : ℤ) ^ 2 - 2 ≤ |(γ : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  obtain ⟨k, hk⟩ := sq_dvd_two_sub_trace_of_mem_Gamma hγ
  have hk₀ : k ≠ 0 := by
    rintro rfl
    exact htr (by linarith)
  have hN : 0 ≤ (N : ℤ) ^ 2 := sq_nonneg _
  rcases lt_or_gt_of_ne hk₀ with hk' | hk'
  · -- `k ≤ -1`: the trace is at least `2 + N²`
    have : (N : ℤ) ^ 2 * 1 ≤ (N : ℤ) ^ 2 * -k := mul_le_mul_of_nonneg_left (by omega) hN
    exact le_abs.mpr (.inl (by linarith))
  · -- `k ≥ 1`: the trace is at most `2 - N²`
    have : (N : ℤ) ^ 2 * 1 ≤ (N : ℤ) ^ 2 * k := mul_le_mul_of_nonneg_left (by omega) hN
    exact le_abs.mpr (.inr (by linarith))

/-- If a conjugate $`\gamma g \gamma^{-1}` lies in $`\Gamma(N)`, then {lean}`N` divides the
lower-left entry of {lean}`g`: as $`\Gamma(N)` is normal, {lean}`g` itself lies in $`\Gamma(N)`. -/
theorem dvd_apply_one_zero_of_conj_mem_Gamma {γ g : SL(2, ℤ)} (h : γ * g * γ⁻¹ ∈ Gamma N) :
    (N : ℤ) ∣ g 1 0 := by
  have hg : g ∈ Gamma N := by simpa [mul_assoc] using (Gamma_normal N).conj_mem _ h γ⁻¹
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma_mem.mp hg).2.2.1

/-- *Every power of the translation matrix lies in $`\Gamma_1(N)`, at every level.* $`T^n` has
diagonal $`(1, 1)` and vanishing lower-left entry, so the three congruences of {name}`Gamma1_mem`
hold with no condition on {lean}`n` or {lean}`N`. (In particular the width of the cusp $`\infty` for
$`\Gamma_1(N)` is $`1`.) -/
theorem T_zpow_mem_Gamma1 (N : ℕ) (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  simp [Gamma1_mem, ModularGroup.coe_T_zpow]

/-- *The translation matrix $`T` lies in $`\Gamma_0(N)`, at every level*: its lower-left entry
vanishes. -/
theorem T_mem_Gamma0 (N : ℕ) : ModularGroup.T ∈ Gamma0 N := by
  simp [ModularGroup.coe_T]

/-- The normal closure of $`T^N` in $`\operatorname{SL}(2, \mathbb{Z})` is contained in $`\Gamma(N)`
for every $`N : \mathbb{N}`. -/
theorem normalClosure_T_pow_le_Gamma (N : ℕ) :
    Subgroup.normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ)) ≤ Gamma N :=
  Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl))

/-! ### The Chinese-remainder decomposition $`\Gamma(\gcd a b) = \Gamma(a) \sqcup \Gamma(b)` -/

/-- Entries of a $`\Gamma(N)` matrix agree with the identity's modulo {lean}`N`. -/
private lemma intCast_apply_modEq_one_of_mem_Gamma (N : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma N) (i j : Fin 2) :
    ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD (N : ℤ)] := by
  rw [Gamma_mem'] at hγ
  have h := congr_fun₂ (congr_arg Subtype.val hγ) i j
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one, Int.coe_castRingHom] at h
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [Matrix.one_apply] using h.symm

/-- A lift chosen modulo {lean}`lcm a b` reduces correctly modulo any divisor of it. -/
private lemma map_apply_of_dvd_lcm {a b : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℤ) (β : SL(2, ℤ))
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    {m : ℕ} (hm : m ∣ Nat.lcm a b) (i j : Fin 2) :
    (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) β) :
        Matrix (Fin 2) (Fin 2) (ZMod m)) i j = ((M i j : ℤ) : ZMod m) := by
  have hentry : (((β : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (Nat.lcm a b)) =
      ((M i j : ℤ) : ZMod (Nat.lcm a b)) := by
    have := congr_fun₂ hβ i j
    simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom] using this
  have := congr_arg (ZMod.castHom hm (ZMod m)) hentry
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, map_intCast] using this

/-- *A $`2 \times 2` integer matrix congruent to the identity modulo {lean}`a` and to a matrix of
$`\operatorname{SL}(2, \mathbb{Z})` modulo {lean}`b` has determinant congruent to $`1` modulo
{lean}`lcm a b`.* -/
private lemma det_fin_two_modEq_one_lcm {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {γ : SL(2, ℤ)}
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD ↑(Nat.lcm a b)] := by
  -- reduction is a ring map, so it carries determinants to determinants (`RingHom.map_det`),
  -- and every matrix of `SL(2, ℤ)` has determinant `1`; the two moduli then differ only in
  -- which matrix `M` is compared against
  have key : ∀ (n : ℕ) (g : SL(2, ℤ)), (∀ i j, M i j ≡ (g i j : ℤ) [ZMOD (n : ℤ)]) →
      M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD (n : ℤ)] := by
    intro n g hM
    have hmap : (Int.castRingHom (ZMod n)).mapMatrix M =
        (Int.castRingHom (ZMod n)).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hM i j)
    have hdet := congr_arg Matrix.det hmap
    rw [← RingHom.map_det, ← RingHom.map_det, g.prop] at hdet
    rw [← ZMod.intCast_eq_intCast_iff, ← Matrix.det_fin_two]
    simpa using hdet
  -- `Int.modEq_and_modEq_iff_modEq_lcm` is stated for `Int.lcm`, so the `Nat.lcm` modulus
  -- has to be renamed before it applies.
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨key a 1 hMa, key b γ hMb⟩

/-- *A lift realising {lean}`M` modulo {lean}`lcm a b` splits {lean}`γ` across the two levels.* If
{lean}`β` reduces to {lean}`M` modulo {lean}`lcm a b`, and {lean}`M` is congruent to the identity
modulo {lean}`a` and to {lean}`γ` modulo {lean}`b`, then $`\beta \in \Gamma(a)` and
$`\beta^{-1}\gamma \in \Gamma(b)`. -/
private lemma mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq {a b : ℕ}
    {M : Matrix (Fin 2) (Fin 2) ℤ} {β γ : SL(2, ℤ)}
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    β ∈ Gamma a ∧ β⁻¹ * γ ∈ Gamma b := by
  have hzM : ∀ i j : Fin 2,
      (M i j : ZMod a) = ((1 : SL(2, ℤ)) i j : ZMod a) ∧
      (M i j : ZMod b) = (γ i j : ZMod b) := fun i j =>
    ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMa i j),
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMb i j)⟩
  refine ⟨?_, ?_⟩
  · rw [Gamma_mem']
    ext i j
    rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_left a b) i j, (hzM i j).1]
    simp [Matrix.one_apply]
  · rw [Gamma_mem', map_mul, map_inv]
    have hβ_b : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) β =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) γ := by
      ext i j
      rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_right a b) i j, (hzM i j).2]
      simp
    rw [hβ_b]
    exact inv_mul_cancel _

/-- *The Chinese remainder theorem lifts a matrix of {lean}`Γ(gcd a b)` simultaneously.* For
{lean}`γ ∈ Γ(gcd a b)` there is an integer matrix congruent to the identity modulo {lean}`a` and to
{lean}`γ` modulo {lean}`b`. -/
private lemma exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd {a b : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma (Nat.gcd a b)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)]) ∧
        ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)] := by
  have hcompat : ∀ i j : Fin 2,
      ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD ↑(Int.gcd (a : ℤ) (b : ℤ))] := by
    -- `Int.gcd` of two casts is the `Nat.gcd` of the naturals; the two spellings of the
    -- modulus are equal but not syntactically interchangeable.
    have hgcd : (↑(Int.gcd (a : ℤ) (b : ℤ)) : ℤ) = ↑(Nat.gcd a b) := by simp [Int.gcd]
    rw [hgcd]
    exact intCast_apply_modEq_one_of_mem_Gamma _ γ hγ
  choose z hza hzb using fun i j => Int.exists_modEq_and_modEq_of_modEq_gcd (hcompat i j)
  exact ⟨Matrix.of z, hza, hzb⟩

/-- *Shimura, Lemma 3.28.* {lean}`Γ(gcd a b) = Γ(a) ⊔ Γ(b)`: the join of two principal congruence
subgroups is the principal congruence subgroup of the gcd.

The inclusion $`\supseteq` is antitonicity. For $`\subseteq`, lift $`\gamma \in \Gamma(\gcd a b)`
entrywise: its entries agree with the identity's modulo {lean}`gcd a b`, so the Chinese remainder
theorem supplies a matrix $`M` congruent to $`1` modulo {lean}`a` and to $`\gamma` modulo {lean}`b`.
Strong approximation ({name}`map_intCast_zmod_surjective`) realises
$`M \bmod \operatorname{lcm}(a, b)` by an actual $`\beta \in \operatorname{SL}_2(\mathbb{Z})`, and
then $`\beta \in \Gamma(a)` while $`\beta^{-1}\gamma \in \Gamma(b)`, so
$`\gamma = \beta \cdot (\beta^{-1}\gamma)`. -/
theorem Gamma_gcd_eq_sup (a b : ℕ) : Gamma (Nat.gcd a b) = Gamma a ⊔ Gamma b := by
  -- a zero level contributes `Γ(0) = ⊥` and drops out of both sides
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Gamma_zero_bot]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Gamma_zero_bot]
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  refine le_antisymm ?_ (sup_le (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_left a b))
    (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_right a b)))
  intro γ hγ
  rw [Subgroup.mem_sup_of_normal_left]
  obtain ⟨M, hMa, hMb⟩ := exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd hγ
  have hM_det : (M.map (Int.castRingHom (ZMod (Nat.lcm a b)))).det = 1 := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, Int.coe_castRingHom]
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (det_fin_two_modEq_one_lcm hMa hMb)
    push_cast at h ⊢
    exact_mod_cast h
  obtain ⟨β, hβ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    ⟨M.map (Int.castRingHom (ZMod (Nat.lcm a b))), hM_det⟩
  obtain ⟨hβ_a, hβ_b⟩ :=
    mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq (congr_arg Subtype.val hβ) hMa hMb
  exact ⟨β, hβ_a, β⁻¹ * γ, hβ_b, by group⟩

/-- *Strong approximation along a coprime level.* For coprime {lean}`d` and {lean}`d'`, the
principal congruence subgroup $`\Gamma(d')` still surjects onto
$`\operatorname{SL}_2(\mathbb{Z}/d\mathbb{Z})`: imposing a congruence condition at {lean}`d'` costs
nothing at {lean}`d`. -/
theorem exists_mem_Gamma_map_intCast_zmod_eq {d d' : ℕ} (hcop : Nat.Coprime d d')
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) :
    ∃ γ ∈ Gamma d', Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d)) γ = A := by
  -- the two-modulus lift at `(A, 1)`: the second component says exactly `γ ∈ Γ(d')`
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (A, 1)
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hγ
  exact ⟨γ, Gamma_mem'.mpr hγ.2, hγ.1⟩

/-- Every $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` has a partner $`\gamma'` with
$`\gamma' \operatorname{diag}(1, d) = \operatorname{diag}(1, d) \gamma` modulo {lean}`M`, which lies
in $`\Gamma(N)` when {lean}`γ` does, provided $`N \mid M`. -/
theorem exists_map_mul_diagonal_eq {M : ℕ} (hNM : N ∣ M) (d : (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    ∃ γ' : SL(2, ℤ), (γ ∈ Gamma N → γ' ∈ Gamma N) ∧
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ' :
        SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)) *
          Matrix.diagonal ![1, (d : ZMod M)] =
        Matrix.diagonal ![1, (d : ZMod M)] *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ) := by
  set red : SL(2, ℤ) →* SL(2, ZMod M) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M))
  obtain ⟨γ', hγ'⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := M)
    (Matrix.SpecialLinearGroup.conjDiagonal d (red γ))
  refine ⟨γ', fun hγ ↦ ?_, (Matrix.SpecialLinearGroup.conjDiagonal_eq_iff d).1 hγ'.symm⟩
  -- reducing modulo `N`, the conjugate of `γ ≡ 1` by `D` is `1`
  let ρ := ZMod.castHom hNM (ZMod N)
  apply Gamma_mem'.2
  calc
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ' =
        Matrix.SpecialLinearGroup.map ρ (red γ') :=
      (Matrix.SpecialLinearGroup.map_intCast_coe ρ γ').symm
    _ = Matrix.SpecialLinearGroup.conjDiagonal (Units.map (ρ : ZMod M →* ZMod N) d)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) := by
      rw [hγ', Matrix.SpecialLinearGroup.map_conjDiagonal,
        Matrix.SpecialLinearGroup.map_intCast_coe]
    _ = 1 := by rw [Gamma_mem'.1 hγ, map_one]

/-- The partner of $`\gamma \in \Gamma_0(N)` under conjugation by $`\operatorname{diag}(1, d)`
modulo {lean}`N`: an element $`\gamma'` of $`\Gamma_0(N)` with
$`\gamma' \operatorname{diag}(1, d) = \operatorname{diag}(1, d) \gamma` modulo {lean}`N` and the
same lower right entry modulo {lean}`N`. -/
theorem exists_mem_Gamma0_mul_diagonal_eq (d : (ZMod N)ˣ) (γ : Gamma0 N) :
    ∃ γ' : Gamma0 N, Gamma0Map N γ' = Gamma0Map N γ ∧
      (((γ' : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * ((γ : SL(2, ℤ)) : SL(2, ZMod N)) := by
  obtain ⟨γ', -, h⟩ := exists_map_mul_diagonal_eq (dvd_refl N) d γ
  -- the lower row of `γ' diag(1, d) = diag(1, d) γ` reads `(γ'₁₀, γ'₁₁ d) = (d γ₁₀, d γ₁₁)`
  have hij (i j : Fin 2) := congrFun (congrFun h i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have h₁₀ : ((γ' 1 0 : ℤ) : ZMod N) = d * ((γ : SL(2, ℤ)) 1 0 : ℤ) := by simpa using hij 1 0
  have h₁₁ : ((γ' 1 1 : ℤ) : ZMod N) * d = d * ((γ : SL(2, ℤ)) 1 1 : ℤ) := by
    simpa using hij 1 1
  rw [mul_comm, Units.mul_right_inj] at h₁₁
  refine ⟨⟨γ', Gamma0_mem.2 ?_⟩, h₁₁, h⟩
  rw [h₁₀, Gamma0_mem.1 γ.property, mul_zero]

/-! ### Entry congruences in $`\Gamma_0` -/

/-- *The level hypothesis of the factorisation at a divided level.* For
$`\delta \in \Gamma_0(N / p)` with $`p \mid N`, $`N = p(N / p)` divides $`p \delta_{10}`, because
$`N / p \mid \delta_{10}`. -/
theorem intCast_mul_apply_one_zero_eq_zero_of_mem_Gamma0_div {p N : ℕ} (hpN : p ∣ N) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma0 (N / p)) : (((p : ℤ) * δ 1 0 : ℤ) : ZMod N) = 0 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
  have hpNp : (N : ℤ) = (p : ℤ) * ((N / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpN).symm
  rw [hpNp]
  exact mul_dvd_mul_left _ (mem_Gamma0_iff_dvd.mp hδ)

/-- *The entry equation reads as a congruence at any level where $`c` vanishes.* If a factorisation
gives {lean}`α 1 1 = δ 1 1 - δ 1 0 * k`, then modulo a level {lean}`M` with
$`\delta \in \Gamma_0(M)` the lower-right entry of {lean}`α` is that of {lean}`δ`. -/
theorem intCast_apply_one_one_eq_of_mem_Gamma0_of_eq {M : ℕ} {δ α : SL(2, ℤ)} (hδ : δ ∈ Gamma0 M)
    {k : ℤ} (h : (α 1 1 : ℤ) = δ 1 1 - δ 1 0 * k) :
    ((α 1 1 : ℤ) : ZMod M) = ((δ 1 1 : ℤ) : ZMod M) := by
  rw [h]
  push_cast
  rw [Gamma0_mem.mp hδ]
  ring
/-- *{lean}`Γ(lcm a b) = Γ(a) ⊓ Γ(b)`*: a matrix is congruent to the identity modulo two levels
exactly when it is modulo their least common multiple. -/
theorem Gamma_lcm_eq_inf (a b : ℕ) : Gamma (Nat.lcm a b) = Gamma a ⊓ Gamma b := by
  ext γ
  simp only [Subgroup.mem_inf, Gamma_mem]
  simp only [← Int.cast_one (R := ZMod _), ← Int.cast_zero (R := ZMod _),
    ZMod.intCast_eq_intCast_lcm_iff]
  tauto

/-- *$`\Gamma(a b) = \Gamma(a) \sqcap \Gamma(b)` for coprime {lean}`a` and {lean}`b`*:
{name}`Gamma_lcm_eq_inf` at coprime levels. -/
theorem Gamma_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma (a * b) = Gamma a ⊓ Gamma b := by
  rw [← hab.lcm_eq_mul, Gamma_lcm_eq_inf]

/-- *$`\Gamma_0(\operatorname{lcm}(a, b)) = \Gamma_0(a) \sqcap \Gamma_0(b)`*: the lower-left entry
is divisible by {lean}`lcm a b` exactly when it is divisible by both {lean}`a` and {lean}`b`. -/
theorem Gamma0_lcm_eq_inf (a b : ℕ) : Gamma0 (Nat.lcm a b) = Gamma0 a ⊓ Gamma0 b := by
  ext γ
  simp only [Subgroup.mem_inf, mem_Gamma0_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- *$`\Gamma_0(a b) = \Gamma_0(a) \sqcap \Gamma_0(b)` for coprime {lean}`a` and {lean}`b`*:
{name}`Gamma0_lcm_eq_inf` at coprime levels. -/
theorem Gamma0_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma0 (a * b) = Gamma0 a ⊓ Gamma0 b := by
  rw [← hab.lcm_eq_mul, Gamma0_lcm_eq_inf]

/-- *$`\Gamma_1(\operatorname{lcm}(a, b)) = \Gamma_1(a) \sqcap \Gamma_1(b)`*: the three congruences
cutting out $`\Gamma_1` hold modulo {lean}`lcm a b` exactly when they hold modulo both {lean}`a` and
{lean}`b`. -/
theorem Gamma1_lcm_eq_inf (a b : ℕ) : Gamma1 (Nat.lcm a b) = Gamma1 a ⊓ Gamma1 b := by
  ext γ
  simp only [Subgroup.mem_inf, Gamma1_mem]
  simp only [← Int.cast_one (R := ZMod _), ← Int.cast_zero (R := ZMod _),
    ZMod.intCast_eq_intCast_lcm_iff]
  tauto

/-- *Every matrix of $`\Gamma_1(\gcd a b)` is a product of one of $`\Gamma_1(a)` and one of
$`\Gamma_1(b)`.* The subgroup $`\Gamma_1(a)` is not normal, so this product decomposition is
stronger than the equality of subgroups {forward}`Gamma1_gcd_eq_sup`; it is what identifies the
cosets of $`\Gamma_1(\operatorname{lcm}(a, b))` in $`\Gamma_1(a)` with those of $`\Gamma_1(b)` in
$`\Gamma_1(\gcd a b)`. -/
theorem exists_mul_eq_of_mem_Gamma1_gcd {a b : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 (Nat.gcd a b)) : ∃ α ∈ Gamma1 a, ∃ β ∈ Gamma1 b, α * β = γ := by
  -- dividing `γ` on the left by `Tⁿ`, `n` its upper-right entry, lands in
  -- `Γ(gcd a b) = Γ(a) ⊔ Γ(b)`, where `Γ(a)` is normal; and `Tⁿ` lies in every `Γ₁`
  have hδ : ModularGroup.T ^ (-(γ 0 1)) * γ ∈ Gamma (Nat.gcd a b) := by
    obtain ⟨h00, h11, h10⟩ := (Gamma1_mem _ _).mp hγ
    rw [Gamma_mem]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, h00, h11, h10]
  rw [Gamma_gcd_eq_sup, Subgroup.mem_sup_of_normal_left] at hδ
  obtain ⟨y, hy, z, hz, hyz⟩ := hδ
  refine ⟨ModularGroup.T ^ (γ 0 1) * y,
    mul_mem (T_zpow_mem_Gamma1 a _) (Gamma_le_Gamma1 a hy), z, Gamma_le_Gamma1 b hz, ?_⟩
  rw [mul_assoc, hyz, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, one_mul]

/-- *$`\Gamma_1(\gcd a b) = \Gamma_1(a) \sqcup \Gamma_1(b)`*, the $`\Gamma_1` counterpart of
{name}`Gamma_gcd_eq_sup`. -/
theorem Gamma1_gcd_eq_sup (a b : ℕ) : Gamma1 (Nat.gcd a b) = Gamma1 a ⊔ Gamma1 b := by
  refine le_antisymm (fun γ hγ ↦ ?_) (sup_le (Gamma1_le_Gamma1_of_dvd (Nat.gcd_dvd_left a b))
    (Gamma1_le_Gamma1_of_dvd (Nat.gcd_dvd_right a b)))
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_mul_eq_of_mem_Gamma1_gcd hγ
  exact mul_mem (Subgroup.mem_sup_left hα) (Subgroup.mem_sup_right hβ)

/-- At level one every matrix lies in $`\Gamma_0(1)`. -/
@[simp]
theorem Gamma0_one_top : Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun γ _ ↦ mem_Gamma0_iff_dvd.mpr (by simp)

/-- The upper-triangular subgroup $`\Gamma_0(0)` has infinite index, represented by zero in
$`\mathbb{N}`. -/
@[simp]
theorem Gamma0_zero_index : (Gamma0 0).index = 0 := by
  rw [Subgroup.index_eq_zero_iff_infinite]
  let u (j : ℤ) := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) j
  refine Infinite.of_injective (fun j : ℤ ↦ (QuotientGroup.mk (u j) : SL(2, ℤ) ⧸ Gamma0 0)) ?_
  intro i j hij
  rw [QuotientGroup.eq, mem_Gamma0_iff_dvd] at hij
  simpa [u, transvection_inv, ← transvection_add, neg_add_eq_zero] using hij

/-! ### Lattice and level properties of {name}`IsCongruenceSubgroup` -/

/-- $`\operatorname{SL}(2, \mathbb{Z})` is a congruence subgroup. -/
@[simp]
theorem isCongruenceSubgroup_top : IsCongruenceSubgroup ⊤ :=
  Gamma_one_top ▸ Gamma_is_cong_sub 1

/-- The trivial subgroup of $`\operatorname{SL}(2, \mathbb{Z})` is not a congruence subgroup. -/
@[simp]
theorem not_isCongruenceSubgroup_bot : ¬ IsCongruenceSubgroup ⊥ :=
  fun h ↦ (isCongruenceSubgroup_trans _ _ bot_le h).finiteIndex.index_ne_zero Gamma0_zero_index

/-- $`\Gamma(N)` is a congruence subgroup if and only if $`N \ne 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (isCongruenceSubgroup_trans _ _ (Gamma_le_Gamma0 0)
      (hN ▸ h)).finiteIndex.index_ne_zero Gamma0_zero_index,
    fun h ↦
      letI : NeZero N := ⟨h⟩
      Gamma_is_cong_sub N⟩

/-- $`\Gamma_0(N)` is a congruence subgroup if and only if $`N \ne 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma0_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma0 N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (hN ▸ h).finiteIndex.index_ne_zero Gamma0_zero_index, fun h ↦
    letI : NeZero N := ⟨h⟩
    Gamma0_is_congruence N⟩

/-- $`\Gamma_1(N)` is a congruence subgroup if and only if $`N \ne 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma1_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma1 N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (isCongruenceSubgroup_trans _ _ (Gamma1_le_Gamma0 0)
      (hN ▸ h)).finiteIndex.index_ne_zero Gamma0_zero_index,
    fun h ↦
      letI : NeZero N := ⟨h⟩
      Gamma1_is_congruence N⟩

/-- The intersection of two congruence subgroups is a congruence subgroup. -/
theorem IsCongruenceSubgroup.inf {Γ₁ Γ₂ : Subgroup SL(2, ℤ)}
    (h₁ : IsCongruenceSubgroup Γ₁) (h₂ : IsCongruenceSubgroup Γ₂) :
    IsCongruenceSubgroup (Γ₁ ⊓ Γ₂) := by
  obtain ⟨N₁, hN₁, hle₁⟩ := h₁
  obtain ⟨N₂, hN₂, hle₂⟩ := h₂
  exact ⟨Nat.lcm N₁ N₂, Nat.lcm_ne_zero hN₁ hN₂,
    Gamma_lcm_eq_inf N₁ N₂ ▸ inf_le_inf hle₁ hle₂⟩

/-- Adjoining $`\{\pm I\}` to a congruence subgroup produces a congruence subgroup. -/
theorem IsCongruenceSubgroup.withCenter {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : IsCongruenceSubgroup Γ.withCenter :=
  isCongruenceSubgroup_trans _ _ Γ.le_withCenter h

/-- A subgroup of $`\operatorname{SL}(2, \mathbb{Z})` is a congruence subgroup if and only if its
normal core is. -/
@[simp]
theorem isCongruenceSubgroup_normalCore_iff {Γ : Subgroup SL(2, ℤ)} :
    IsCongruenceSubgroup Γ.normalCore ↔ IsCongruenceSubgroup Γ :=
  ⟨isCongruenceSubgroup_trans _ _ Γ.normalCore_le, fun ⟨N, hN, hle⟩ ↦
    ⟨N, hN, Subgroup.normal_le_normalCore.mpr hle⟩⟩

/-- The intersection of all principal congruence subgroups $`\Gamma(N)` ($`N \ne 0`) is trivial:
$`\operatorname{SL}(2, \mathbb{Z})` is residually finite with respect to principal congruence
subgroups. -/
@[simp]
theorem iInf_Gamma_ne_zero_eq_bot : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma N) = ⊥ := by
  refine eq_bot_iff.mpr fun γ hγ ↦ ?_
  rw [Subgroup.mem_bot]
  ext i j
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - (if i = j then 1 else 0)
  have hmem : γ ∈ Gamma (d.natAbs + 1) :=
    Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ (d.natAbs + 1)) (Nat.succ_ne_zero _)
  rw [← ker_map_intCast_zmod] at hmem
  have hd0 : d = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mem_ker_map_intCast_zmod_iff.mp hmem) i j)
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  have h1 : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = j then 1 else 0 := by
    simp [Matrix.one_apply]
  linarith

/-- The intersection of $`\Gamma_0(N)` over all $`N \ne 0` is $`\Gamma_0(0)`. -/
@[simp]
theorem iInf_Gamma0_ne_zero_eq_Gamma0_zero : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma0 N) = Gamma0 0 := by
  refine le_antisymm (fun γ hγ ↦ ?_) (le_iInf₂ fun N _ ↦ Gamma0_le_Gamma0_of_dvd (dvd_zero N))
  rw [mem_Gamma0_iff_dvd, Nat.cast_zero, zero_dvd_iff]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (mem_Gamma0_iff_dvd.mp
      (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ ((γ 1 0).natAbs + 1)) (Nat.succ_ne_zero _)))
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)

/-- The intersection of $`\Gamma_1(N)` over all $`N \ne 0` is $`\Gamma_1(0)`. -/
@[simp]
theorem iInf_Gamma1_ne_zero_eq_Gamma1_zero : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma1 N) = Gamma1 0 := by
  refine le_antisymm (fun γ hγ ↦ ?_) (le_iInf₂ fun N _ ↦ Gamma1_le_Gamma1_of_dvd (dvd_zero N))
  rw [mem_Gamma1_iff_dvd_lowerRow, Nat.cast_zero, zero_dvd_iff, zero_dvd_iff]
  have h10 : γ 1 0 = 0 := by
    have h0 : γ ∈ Gamma0 0 := iInf_Gamma0_ne_zero_eq_Gamma0_zero ▸
      iInf₂_mono (fun N _ ↦ Gamma1_le_Gamma0 N) hγ
    simpa [mem_Gamma0_iff_dvd] using h0
  have h11 : γ 1 1 - 1 = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (mem_Gamma1_iff_dvd_lowerRow.mp
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ ((γ 1 1 - 1).natAbs + 1))
          (Nat.succ_ne_zero _))).2
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  exact ⟨h10, h11⟩

end CongruenceSubgroup

namespace TauCeti

/-- At level one, the real general-linear image of $`\Gamma_1(1)` is the full modular group. -/
@[simp]
theorem Gamma1_one_map_eq_SL : (CongruenceSubgroup.Gamma1 1).map (mapGL ℝ) = 𝒮ℒ := by
  have h : CongruenceSubgroup.Gamma1 1 = ⊤ :=
    top_unique (CongruenceSubgroup.Gamma_one_top ▸ CongruenceSubgroup.Gamma_le_Gamma1 1)
  simp [h, MonoidHom.range_eq_map]

/-- Conjugation by $`\operatorname{diag}(-1, 1)` negates the off-diagonal entries, so it preserves
$`\Gamma_0(N)`. -/
lemma conjJ_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    conjJ γ ∈ CongruenceSubgroup.Gamma0 N := by
  simpa [CongruenceSubgroup.Gamma0_mem] using hγ

/-- Conjugation by $`\operatorname{diag}(-1, 1)` negates the off-diagonal entries, so it preserves
$`\Gamma_1(N)`. -/
lemma conjJ_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    conjJ γ ∈ CongruenceSubgroup.Gamma1 N := by
  simpa [CongruenceSubgroup.Gamma1_mem] using hγ

end TauCeti

namespace CongruenceSubgroup

/-- Coordinate reflection preserves membership in the principal congruence subgroup.
This is prioritized before entrywise membership tests. -/
@[simp high] theorem conjJ_mem_Gamma_iff {n : ℕ} {g : SL(2, ℤ)} :
    conjJ g ∈ Gamma n ↔ g ∈ Gamma n := by
  simp [Gamma_mem]

/-- Every principal congruence subgroup is fixed by pullback along coordinate reflection. -/
@[simp] theorem comap_conjJMulAut_Gamma (n : ℕ) :
    (Gamma n).comap
      ((conjJMulAut : MulAut SL(2, ℤ)) : SL(2, ℤ) →* SL(2, ℤ)) = Gamma n := by
  ext g
  simp

end CongruenceSubgroup

namespace MonoidHom

/-- A representation annihilating $`\Gamma(n)` takes equal values on two matrices with equal
reductions modulo {lean}`n`. -/
theorem apply_eq_of_Gamma_le_ker {G : Type*} [Monoid G] (ρ : SL(2, ℤ) →* G) {n : ℕ}
    (hρ : CongruenceSubgroup.Gamma n ≤ ρ.ker) {x y : SL(2, ℤ)}
    (h : map (Int.castRingHom (ZMod n)) x = map (Int.castRingHom (ZMod n)) y) : ρ x = ρ y :=
  (MonoidHom.eq_iff ρ).mpr <| hρ <| CongruenceSubgroup.Gamma_mem'.mpr <| by
    rw [map_mul, map_inv, h, inv_mul_cancel]

/-- Inverting both modular generators by reflection preserves every congruence-kernel
containment, and hence preserves the exact congruence level whenever it exists. -/
theorem Gamma_le_ker_comp_conjJ_iff {G : Type*} [Monoid G] (ρ : SL(2, ℤ) →* G) (n : ℕ) :
    CongruenceSubgroup.Gamma n ≤
        (ρ.comp ((conjJMulAut : MulAut SL(2, ℤ)) : SL(2, ℤ) →* SL(2, ℤ))).ker ↔
      CongruenceSubgroup.Gamma n ≤ ρ.ker := by
  rw [← comap_ker]
  -- Rewrite only the left-hand `Γ(n)` as its own pullback along the reflection automorphism.
  nth_rw 1 [← CongruenceSubgroup.comap_conjJMulAut_Gamma n]
  exact Subgroup.comap_le_comap_of_surjective (MulEquiv.surjective _)

end MonoidHom
