/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Unimodular
public import TauCeti.NumberTheory.Modular.CosetTriple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
import TauCeti.Data.ZMod.GCD
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import scripts.DocRoles

set_option doc.verso true

/-!
# The cosets of $`\Gamma_0(N)` as the projective line $`\mathbb{P}^1(\mathbb{Z}/N)`

Reduction modulo $`N` lets $`\operatorname{SL}(2, \mathbb{Z})` act on the projective line
$`\mathbb{P}^1(\mathbb{Z}/N)`, the unimodular vectors $`(x, y)` of $`(\mathbb{Z}/N)^2` up to a unit
of $`\mathbb{Z}/N`, by matrix-vector multiplication. The matrix $`-1` acts as the unit $`-1`, so
this is an action of $`\operatorname{PSL}(2, \mathbb{Z})`. It is transitive, because
$`\operatorname{SL}(2, \mathbb{Z}/N)` acts transitively and reduction
$`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{SL}(2, \mathbb{Z}/N)` is surjective, and the
stabilizer of the point $`(1 : 0)` is the image
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N` of $`\Gamma_0(N)`: a matrix
fixes $`(1 : 0)` exactly when its lower-left entry vanishes modulo $`N`. By orbit-stabilizer,
$`g \cdot \operatorname{Gamma0Projective}(N) \mapsto g \cdot (1 : 0)` identifies the cosets of
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N` with
$`\mathbb{P}^1(\mathbb{Z}/N)`, equivariantly.

So the modular triple of {forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N` is
the triple of the action on $`\mathbb{P}^1(\mathbb{Z}/N)`, for any numbering of
$`\mathbb{P}^1(\mathbb{Z}/N)`:
* {name}`TauCeti.PermutationTriple.σinf`, the permutation of $`T`, is
  $`(x : y) \mapsto (x + y : y)`;
* {forward_lean}`σ1`, the permutation of $`S`, is $`(x : y) \mapsto (-y : x)`;
* {forward_lean}`σ0`, the permutation of $`U = S T^{-1}`, is $`(x : y) \mapsto (-y : x - y)`.

In this model the cusp widths of
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N` are read off the points: the
cycle of {name}`TauCeti.PermutationTriple.σinf` through $`(x : y)` has length
$`N / (d \cdot \gcd(d, N / d))` for $`d = \gcd(y, N)`.

## Main declarations

* {forward}`TauCeti.ModularGroup.instMulActionPSLOrbitQuotientUnimodularZMod`: the action of
  $`\operatorname{PSL}(2, \mathbb{Z})` on $`\mathbb{P}^1(\mathbb{Z}/N)` through reduction modulo
  $`N`, computed by {forward}`TauCeti.ModularGroup.coe_smul_orbitQuotient_unimodular_zmod`.
* {forward}`TauCeti.ModularGroup.stabilizer_mk_unimodularOneZero`: the stabilizer of $`(1 : 0)` is
  {forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N`.
* {forward}`TauCeti.ModularGroup.gamma0ProjectiveQuotientEquiv`: the equivariant bijection
  $`\operatorname{PSL}(2, \mathbb{Z}) / \operatorname{Gamma0Projective}(N) \simeq \mathbb{P}^1(\mathbb{Z}/N)`,
  $`g \cdot \operatorname{Gamma0Projective}(N) \mapsto g \cdot (1 : 0)`.
* {forward}`TauCeti.ModularGroup.permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans`:
  numbering the cosets through this bijection turns the coset representation into the representation
  on $`\mathbb{P}^1(\mathbb{Z}/N)`.
* {forward}`TauCeti.ModularGroup.modularTriple_Gamma0Projective_σinf_apply` and its companions for
  {forward_lean}`σ1` and {forward_lean}`σ0`: the modular triple of
  {forward_lean (ns := TauCeti.CongruenceSubgroup)}`Gamma0Projective N` acts on
  $`\mathbb{P}^1(\mathbb{Z}/N)` by $`T`, $`S` and $`U`, whose actions on coordinates are
  {name}`TauCeti.ModularGroup.map_T_smul`, {name}`TauCeti.ModularGroup.map_S_smul` and
  {name}`TauCeti.ModularGroup.map_U_smul` (in {module}`TauCeti.NumberTheory.Modular.Generators`).
* {forward}`TauCeti.ModularGroup.isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff`: $`T^j` fixes
  $`\sigma \cdot (1 : 0)` exactly when $`\sigma^{-1} T^j \sigma \in \Gamma_0(N)`.
* {forward}`TauCeti.ModularGroup.minimalPeriod_modularTriple_Gamma0Projective_σinf`: the length of
  the cycle of {name}`TauCeti.PermutationTriple.σinf` through $`(x : y)`.
* {forward}`TauCeti.ModularGroup.natCard_orbitQuotient_unimodular_zmod`:
  $`\mathbb{P}^1(\mathbb{Z}/N)` has $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]` points.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer 2005, §3.8.
* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press 1971, §1.6.
-/

open Matrix MulAction TauCeti.Module TauCeti.CongruenceSubgroup
open scoped MatrixGroups

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-! ### The action of $`\operatorname{PSL}(2, \mathbb{Z})` on $`\mathbb{P}^1(\mathbb{Z}/N)` -/

variable {N : ℕ}

/-- *$`\operatorname{PSL}(2, \mathbb{Z})` acts on $`\mathbb{P}^1(\mathbb{Z}/N)`* through reduction
modulo {lean}`N`: the matrix $`-1` acts as the unit $`-1`, hence trivially. -/
noncomputable instance instMulActionPSLOrbitQuotientUnimodularZMod :
    MulAction PSL(2, ℤ)
      (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) :=
  MulAction.compHom _ <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    ((MulAction.toPermHom SL(2, ZMod N)
        (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)))).comp
      (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))) fun g hg ↦ by
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
    · exact one_mem _
    · exact MonoidHom.mem_ker.mpr <| Equiv.ext fun x ↦ by simp

/-- The class in $`\operatorname{PSL}(2, \mathbb{Z})` of a matrix
$`A \in \operatorname{SL}(2, \mathbb{Z})` acts on $`\mathbb{P}^1(\mathbb{Z}/N)` as the reduction of
{lean}`A` modulo {lean}`N`. -/
@[simp]
theorem coe_smul_orbitQuotient_unimodular_zmod (A : SL(2, ℤ))
    (x : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) :
    (A : PSL(2, ℤ)) • x = SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A • x := by
  simp [MulAction.compHom_smul_def]

/-- $`\operatorname{PSL}(2, \mathbb{Z})` acts transitively on $`\mathbb{P}^1(\mathbb{Z}/N)`, since
reduction $`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{SL}(2, \mathbb{Z}/N)` is surjective.
-/
instance instIsPretransitivePSLOrbitQuotientUnimodularZMod :
    IsPretransitive PSL(2, ℤ)
      (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) where
  exists_smul_eq x y := by
    obtain ⟨B, hB⟩ := exists_smul_eq SL(2, ZMod N) x y
    obtain ⟨A, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective B
    exact ⟨A, by rw [coe_smul_orbitQuotient_unimodular_zmod, hB]⟩

variable (N) in
/-- *The stabilizer of $`(1 : 0)` in $`\operatorname{PSL}(2, \mathbb{Z})` is
{lean}`Gamma0Projective N`*: a matrix fixes $`(1 : 0)` exactly when its lower-left entry vanishes
modulo {lean}`N`. -/
theorem stabilizer_mk_unimodularOneZero :
    stabilizer PSL(2, ℤ)
        (Quotient.mk _ (unimodularOneZero (ZMod N)) :
          orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      Gamma0Projective N := by
  ext g
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [mem_stabilizer_iff, mem_Gamma0Projective_mk, CongruenceSubgroup.Gamma0_mem,
    coe_smul_orbitQuotient_unimodular_zmod, SpecialLinearGroup.smul_mk_unimodularOneZero_eq_iff]
  simp

/-- A matrix $`A \in \operatorname{SL}(2, \mathbb{Z})` fixes the point $`\sigma \cdot (1 : 0)` of
$`\mathbb{P}^1(\mathbb{Z}/N)` exactly when the conjugate $`\sigma^{-1} A \sigma` lies in
$`\Gamma_0(N)`. -/
theorem coe_smul_coe_smul_mk_unimodularOneZero_eq_iff (A σ : SL(2, ℤ)) :
    (A : PSL(2, ℤ)) • (σ : PSL(2, ℤ)) •
        (Quotient.mk _ (unimodularOneZero (ZMod N)) :
          orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)) ↔
      σ⁻¹ * A * σ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [← mem_Gamma0Projective_mk, ← stabilizer_mk_unimodularOneZero]
  simp [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

variable (N) in
/-- *The cosets of {lean}`Gamma0Projective N` are the points of $`\mathbb{P}^1(\mathbb{Z}/N)`*: the
coset of $`g` goes to $`g \cdot (1 : 0)`, the class of the first column of $`g` modulo {lean}`N`. -/
noncomputable def gamma0ProjectiveQuotientEquiv :
    PSL(2, ℤ) ⧸ Gamma0Projective N ≃
      orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) :=
  (Subgroup.quotientEquivOfEq (stabilizer_mk_unimodularOneZero N).symm).trans
    (quotientStabilizerEquiv PSL(2, ℤ) _)

variable (N) in
/-- The coset of {lean}`g` goes to $`g \cdot (1 : 0)`. -/
@[simp]
theorem gamma0ProjectiveQuotientEquiv_mk (g : PSL(2, ℤ)) :
    gamma0ProjectiveQuotientEquiv N g =
      g • Quotient.mk _ (unimodularOneZero (ZMod N)) := by
  rw [gamma0ProjectiveQuotientEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk]

variable (N) in
/-- The coset of the class of $`A \in \operatorname{SL}(2, \mathbb{Z})` goes to the class of its
first column modulo {lean}`N`. -/
theorem gamma0ProjectiveQuotientEquiv_coe (A : SL(2, ℤ)) :
    gamma0ProjectiveQuotientEquiv N ((A : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Gamma0Projective N) =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A •
        Quotient.mk _ (unimodularOneZero (ZMod N)) := by
  rw [gamma0ProjectiveQuotientEquiv_mk, coe_smul_orbitQuotient_unimodular_zmod]

/-- The bijection
$`\operatorname{PSL}(2, \mathbb{Z}) / \operatorname{Gamma0Projective}(N) \simeq \mathbb{P}^1(\mathbb{Z}/N)`
is $`\operatorname{PSL}(2, \mathbb{Z})`-equivariant. -/
@[simp]
theorem gamma0ProjectiveQuotientEquiv_smul (g : PSL(2, ℤ)) (q : PSL(2, ℤ) ⧸ Gamma0Projective N) :
    gamma0ProjectiveQuotientEquiv N (g • q) = g • gamma0ProjectiveQuotientEquiv N q := by
  induction q using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, gamma0ProjectiveQuotientEquiv_mk,
    gamma0ProjectiveQuotientEquiv_mk, smul_eq_mul, mul_smul]

/-- *The coset representation of {lean}`Gamma0Projective N` is the action on
$`\mathbb{P}^1(\mathbb{Z}/N)`.* Numbering the cosets of {lean}`Gamma0Projective N` by a numbering
{lean}`f` of $`\mathbb{P}^1(\mathbb{Z}/N)`, through {name}`gamma0ProjectiveQuotientEquiv`, the
permutation of every $`g \in \operatorname{PSL}(2, \mathbb{Z})` is the permutation by which $`g`
acts on $`\mathbb{P}^1(\mathbb{Z}/N)`, read through {lean}`f`. -/
@[simp]
theorem permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans {β : Type*}
    (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ β) :
    ((gamma0ProjectiveQuotientEquiv N).trans f).permutationRepresentation (G := PSL(2, ℤ)) =
      f.permutationRepresentation :=
  Equiv.permutationRepresentation_eq_of_map_smul _ fun g q ↦ by simp

/-- Read through {name}`gamma0ProjectiveQuotientEquiv` and a numbering {lean}`f` of
$`\mathbb{P}^1(\mathbb{Z}/N)`, the coset permutation of the class of
$`A \in \operatorname{SL}(2, \mathbb{Z})` sends the point $`(x : y)` to $`A(x, y)` reduced modulo
{lean}`N`. -/
theorem permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk {β : Type*}
    (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ β)
    (A : SL(2, ℤ)) (v : unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) :
    ((gamma0ProjectiveQuotientEquiv N).trans f).permutationRepresentation (A : PSL(2, ℤ))
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A • v)) := by
  rw [permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans,
    Equiv.permutationRepresentation_apply, Equiv.symm_apply_apply,
    coe_smul_orbitQuotient_unimodular_zmod, orbitRel.Quotient.smul_mk]

/-! ### The modular triple of {forward_lean}`Gamma0Projective N` -/

section ModularTriple

variable {n : ℕ}
  (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ Fin n)
  (v : unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))

/-- *{name}`TauCeti.PermutationTriple.σinf` of {lean}`Gamma0Projective N` on
$`\mathbb{P}^1(\mathbb{Z}/N)`* is the action of {name}`T`, $`(x : y) \mapsto (x + y : y)`
({name}`TauCeti.ModularGroup.map_T_smul`). -/
theorem modularTriple_Gamma0Projective_σinf_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) T • v)) := by
  rw [modularTriple_σinf, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- *{forward_lean}`σ1` of {lean}`Gamma0Projective N` on $`\mathbb{P}^1(\mathbb{Z}/N)`* is the
action of {name}`S`, $`(x : y) \mapsto (-y : x)` ({name}`TauCeti.ModularGroup.map_S_smul`). -/
theorem modularTriple_Gamma0Projective_σ1_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σ1
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) S • v)) := by
  rw [modularTriple_σ1, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- *{forward_lean}`σ0` of {lean}`Gamma0Projective N` on $`\mathbb{P}^1(\mathbb{Z}/N)`* is the
action of $`U = S T^{-1}`, $`(x : y) \mapsto (-y : x - y)`
({name}`TauCeti.ModularGroup.map_U_smul`). -/
theorem modularTriple_Gamma0Projective_σ0_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σ0
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) U • v)) := by
  rw [modularTriple_σ0, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- $`T^j` fixes the point $`\sigma \cdot (1 : 0)` of $`\mathbb{P}^1(\mathbb{Z}/N)`, that is, this
point is periodic of period {lean}`j` for {name}`TauCeti.PermutationTriple.σinf`, exactly when the
conjugate $`\sigma^{-1} T^j \sigma` lies in $`\Gamma_0(N)`. -/
theorem isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff (σ : SL(2, ℤ)) (j : ℕ) :
    Function.IsPeriodicPt
        (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf j
        (f ((σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)))) ↔
      σ⁻¹ * T ^ j * σ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [← coe_smul_coe_smul_mk_unimodularOneZero_eq_iff]
  simp [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, modularTriple_σinf,
    ← map_pow, Equiv.permutationRepresentation_apply]

/-- *The cusp widths of {lean}`Gamma0Projective N` on $`\mathbb{P}^1(\mathbb{Z}/N)`.* The cycle of
{name}`TauCeti.PermutationTriple.σinf` through $`(x : y)` has length
$`N / (d \cdot \gcd(d, N / d))`, where $`d = \gcd(y, N)`. -/
theorem minimalPeriod_modularTriple_Gamma0Projective_σinf {d : ℕ}
    (hd : Nat.gcd ((v : Fin 2 → ZMod N) 1).val N = d) :
    Function.minimalPeriod
        (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf
        (f (Quotient.mk _ v)) =
      N / (d * Nat.gcd d (N / d)) := by
  -- the numbering `f` makes `ℙ¹(ℤ/N)` finite, which `ℙ¹(ℤ)` is not
  have : NeZero N := ⟨by
    rintro rfl
    have := Finite.of_equiv _ f.symm
    have := infinite_orbitQuotient_unimodular_fin_two (ZMod 0)
    exact not_finite (orbitRel.Quotient (ZMod 0)ˣ
      (unimodularSubMulAction (ZMod 0) (Fin 2 → ZMod 0)))⟩
  -- write `v` as the first column of the reduction of some `σ ∈ SL(2, ℤ)`
  obtain ⟨B, hB⟩ := SpecialLinearGroup.exists_smul_unimodularOneZero_eq v
  obtain ⟨σ, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective B
  have hv : (Quotient.mk _ v : orbitRel.Quotient (ZMod N)ˣ
      (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)) := by
    rw [coe_smul_orbitQuotient_unimodular_zmod, orbitRel.Quotient.smul_mk, hB]
  have hc : (v : Fin 2 → ZMod N) 1 = ((σ 1 0 : ℤ) : ZMod N) := by
    rw [← hB, SpecialLinearGroup.coe_smul_unimodularOneZero]
    simp
  -- `d` is the divisor of the cusp `σ⁻¹ ∞` of `Γ₀(N)`, whose width is the claimed length
  rw [hc, ZMod.gcd_val_intCast, ← Int.neg_gcd, ← SpecialLinearGroup.inv_apply_one_zero] at hd
  rw [← hd, ← cuspWidthGamma0_eq_div_mul_gcd]
  refine Nat.dvd_right_iff_eq.mp fun j ↦ ?_
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, hv,
    isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff]
  simpa only [inv_inv, zpow_natCast, Int.natCast_dvd_natCast] using
    conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd N σ⁻¹ j

end ModularTriple

variable (N) in
/-- *$`\mathbb{P}^1(\mathbb{Z}/N)` has $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]` points.*
-/
theorem natCard_orbitQuotient_unimodular_zmod :
    Nat.card (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (CongruenceSubgroup.Gamma0 N).index := by
  rw [← Gamma0Projective_index, Subgroup.index, Nat.card_congr (gamma0ProjectiveQuotientEquiv N)]

end TauCeti.ModularGroup
