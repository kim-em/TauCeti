/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
public import TauCeti.Combinatorics.PermutationTriple.Examples
public import TauCeti.GroupTheory.QuotientGroup.MulAut
public import TauCeti.GroupTheory.TriangleGroup.CosetTriple
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import scripts.DocRoles

set_option doc.verso true

/-!
# The modular coset triple, Millington's theorem, and subgroup counts

Through {name}`TauCeti.ModularGroup.modularEquiv`, the group isomorphism
$`\Delta(3, 2, \infty) \simeq_{*} \operatorname{PSL}(2, \mathbb{Z})` sending $`x, y, z` to
$`U = S T^{-1}`, $`S`, and $`T`, every subgroup $`\Gamma'` of $`\operatorname{PSL}(2, \mathbb{Z})`
with a coset numbering
$`e : \operatorname{PSL}(2, \mathbb{Z}) / \Gamma' \simeq \operatorname{Fin}(n)` determines a
connected permutation triple {forward_lean}`TauCeti.ModularGroup.modularTriple Γ' e` (bundled as
{forward_lean (ns := TauCeti.ModularGroup)}`modularConnectedTriple Γ' e`) of degree $`n` with
{forward_lean}`σ0 ^ 3 = 1` and {forward_lean}`σ1 ^ 2 = 1`. Specializing
{module}`TauCeti.GroupTheory.TriangleGroup.CosetTriple` along
{forward_lean (ns := TauCeti.ModularGroup)}`modularEquiv` gives Millington's dictionary and subgroup
counts for $`\operatorname{PSL}(2, \mathbb{Z})`:

* *The modular triple ({forward}`TauCeti.ModularGroup.modularTriple`).* Its components are the coset
  permutations of $`U`, $`S`, and $`T` ({forward (full := TauCeti.ModularGroup.permS)}`permS`,
  {forward (full := TauCeti.ModularGroup.permT)}`permT`, and
  {forward (full := TauCeti.ModularGroup.permR)}`permR` for $`S`, $`T`, and $`R = S T`). The coset
  permutation of $`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}` is $`\sigma_0 \sigma_1`
  ({forward}`TauCeti.ModularGroup.permutationRepresentation_coe_tPrime`). Via
  {forward}`TauCeti.ModularGroup.modularTriple_eq_cosetTriple`, the triple is connected with
  stabilizer $`\Gamma'` at $`e(1)`, monodromy
  $`\operatorname{PSL}(2, \mathbb{Z}) / \operatorname{normalCore}(\Gamma')`, and
  $`\operatorname{IsRegular} \iff \operatorname{Normal}(\Gamma')`; its representation of
  $`\Delta(3, 2, \infty)` is the coset representation through
  {forward_lean (ns := TauCeti.ModularGroup)}`modularEquiv`
  ({forward (full := TauCeti.ModularGroup.toPerm_modularTriple)}`toPerm_modularTriple`), and
  renumbering the cosets relabels it
  ({forward (full := TauCeti.ModularGroup.modularTriple_eq_smul)}`modularTriple_eq_smul`).
* *Opposite and mirror conventions.* Passing from right cosets $`\Gamma' g` to left cosets via
  $`g \Gamma' \mapsto \Gamma' g^{-1}` gives {forward}`TauCeti.ModularGroup.ofRightCosetPerms`
  ({forward (full := TauCeti.ModularGroup.modularTriple_quotientRightRel_eq_ofRightCosetPerms)}`modularTriple_quotientRightRel_eq_ofRightCosetPerms`,
  {forward (full := TauCeti.ModularGroup.modularTriple_quotientEquivOp_eq_ofRightCosetPerms)}`modularTriple_quotientEquivOp_eq_ofRightCosetPerms`),
  and conjugation by $`\operatorname{diag}(-1, 1)` ({forward}`TauCeti.ModularGroup.conjJAut`)
  mirrors the modular triple ({forward}`TauCeti.ModularGroup.equivalent_mirror_modularTriple`), so
  $`\Gamma'` is conjugate to its mirror exactly when its triple is isomorphic to the mirror triple
  ({forward}`TauCeti.ModularGroup.exists_conjAct_smul_eq_map_conjJAut_iff`).
* *Millington's theorem ({forward}`TauCeti.ModularGroup.millington`,
  {forward (full := TauCeti.ModularGroup.exists_modularTriple_eq)}`exists_modularTriple_eq`,
  {forward (full := TauCeti.ModularGroup.modularIsoClassEquiv)}`modularIsoClassEquiv`,
  {forward (full := TauCeti.ModularGroup.modularConnectedIsoClassEquiv)}`modularConnectedIsoClassEquiv`,
  {forward (full := TauCeti.ModularGroup.modularMarkedIsoClassEquiv)}`modularMarkedIsoClassEquiv`).*
  Modular triples are isomorphic iff the subgroups are conjugate in
  $`\operatorname{PSL}(2, \mathbb{Z})`, giving bijections with
  {forward_lean (ns := TauCeti.ModularGroup)}`modularIsoClasses n`,
  {forward_lean (ns := TauCeti.ModularGroup)}`{C : ConnectedIsoClass n // C.HasDividingOrders 3 2 0}`,
  and {forward_lean (ns := TauCeti.ModularGroup)}`modularMarkedIsoClasses n` for $`n \ne 0`.
* *Finiteness, class counts, and subgroup counts
  ({forward (full := TauCeti.ModularGroup.natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders)}`natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders`,
  {forward (full := TauCeti.ModularGroup.natCard_ofIndex_eq_sum_div_automorphismOrder)}`natCard_ofIndex_eq_sum_div_automorphismOrder`,
  {forward}`TauCeti.ModularGroup.finite_ofIndex`).*
  For $`n \ne 0`, both collections are finite, the number of index-$`n` conjugacy classes is
  $`\#\operatorname{connectedIsoClassesWithDividingOrders}(n, 3, 2, 0)`, and the number of
  index-$`n` subgroups is $`\sum_C n / \operatorname{automorphismOrder}(C)`; the all-$`n` identities
  hold using {name}`Nat.card`, which returns $`0` at $`n = 0` where both collections are infinite
  ({forward (full := TauCeti.ModularGroup.infinite_orbitRel_quotient_ofIndex_zero)}`infinite_orbitRel_quotient_ofIndex_zero`,
  {forward (full := TauCeti.ModularGroup.infinite_ofIndex_zero)}`infinite_ofIndex_zero`). Evaluating
  at $`n = 1, 2, 3` yields $`1, 1, 2` classes and $`1, 1, 4` subgroups
  ({forward (full := TauCeti.ModularGroup.connectedIsoClassesWithDividingOrders_three)}`connectedIsoClassesWithDividingOrders_three`,
  {forward (full := TauCeti.ModularGroup.natCard_subgroups_index_three)}`natCard_subgroups_index_three`).

## References

* M. H. Millington, _Subgroups of the classical modular group_, J. London Math. Soc. (2) 1 (1969),
  351–357.
* C. Kurth, L. Long, _Computations with finite index subgroups of
  $`\operatorname{PSL}_2(\mathbb{Z})` using Farey symbols_, in _Advances in Algebra and
  Combinatorics_, World Scientific (2008), 225–242, arXiv:0710.1835.
-/

open Equiv Matrix
open scoped MatrixGroups Pointwise

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup PermutationTriple

variable {n : ℕ}

/-! ### The modular coset triple and its generator permutations -/

/-- *The modular coset triple* $`(\sigma_0, \sigma_1, \sigma_\infty) = (\rho(U), \rho(S), \rho(T))`
attached to a subgroup $`\Gamma' \le \operatorname{PSL}(2, \mathbb{Z})` and an enumeration
{lean}`e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n` of its left cosets, where
$`\rho := \operatorname{permutationRepresentation}(e)`. -/
noncomputable def modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    PermutationTriple n where
  σ0 := e.permutationRepresentation (U : PSL(2, ℤ))
  σ1 := e.permutationRepresentation (S : PSL(2, ℤ))
  σinf := e.permutationRepresentation (T : PSL(2, ℤ))
  product_eq_one := by rw [← map_mul, ← map_mul, coe_T_mul_coe_S_mul_coe_U, map_one]

/-- The $`0`-component of {lean}`modularTriple Γ' e` is the coset permutation of $`U = S T^{-1}`. -/
@[simp] theorem modularTriple_σ0 (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).σ0 = e.permutationRepresentation (U : PSL(2, ℤ)) := (rfl)

/-- The $`1`-component of {lean}`modularTriple Γ' e` is the coset permutation of {name}`S`. -/
@[simp] theorem modularTriple_σ1 (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).σ1 = e.permutationRepresentation (S : PSL(2, ℤ)) := (rfl)

/-- The $`\infty`-component of {lean}`modularTriple Γ' e` is the coset permutation of {name}`T`. -/
@[simp] theorem modularTriple_σinf (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).σinf = e.permutationRepresentation (T : PSL(2, ℤ)) := (rfl)

/-- In $`\operatorname{PSL}(2, \mathbb{Z})`, $`T' = U \cdot S` with $`U = S T^{-1}`, so
$`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}` acts on cosets by {lean}`σ0 * σ1`. -/
theorem permutationRepresentation_coe_tPrime (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    e.permutationRepresentation (tPrime : PSL(2, ℤ)) =
      (modularTriple Γ' e).σ0 * (modularTriple Γ' e).σ1 := by
  have h : U * S = -tPrime := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [modularTriple_σ0, modularTriple_σ1, ← map_mul, ← QuotientGroup.mk_mul, h,
    ProjectiveSpecialLinearGroup.mk_neg]

/-- The coset permutation of {name}`S`, equal to {lean}`(modularTriple Γ' e).σ1`. -/
noncomputable abbrev permS (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : Perm (Fin n) :=
  (modularTriple Γ' e).σ1

/-- The coset permutation of {name}`T`, equal to {lean}`(modularTriple Γ' e).σinf`. -/
noncomputable abbrev permT (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : Perm (Fin n) :=
  (modularTriple Γ' e).σinf

/-- The coset permutation of $`R = S T`. -/
noncomputable def permR (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) : Perm (Fin n) :=
  e.permutationRepresentation (R : PSL(2, ℤ))

/-- {lean}`permR Γ' e` factors as {lean}`permS Γ' e * permT Γ' e`. -/
theorem permR_eq_permS_mul_permT (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    permR Γ' e = permS Γ' e * permT Γ' e := by
  rw [permR, R_def, QuotientGroup.mk_mul, map_mul, permS, permT, modularTriple_σ1,
    modularTriple_σinf]

/-- {lean}`permR Γ' e` is conjugate to {lean}`(modularTriple Γ' e).σ0⁻¹` by {lean}`permS Γ' e`. -/
theorem permR_eq_permS_inv_mul_σ0_inv_mul_permS (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    permR Γ' e = (permS Γ' e)⁻¹ * (modularTriple Γ' e).σ0⁻¹ * permS Γ' e := by
  rw [permR, permS, modularTriple_σ1, modularTriple_σ0, ← map_inv, ← map_inv, ← map_mul,
    ← map_mul, ← coe_S_mul_coe_R_inv_mul_coe_S_inv]
  exact congrArg _ (by group)

/-- {lean}`permR Γ' e` is conjugate to the inverse of {lean}`(modularTriple Γ' e).σ0`, by
{lean}`permS Γ' e`. -/
theorem isConj_permR_σ0_inv (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    IsConj (permR Γ' e) (modularTriple Γ' e).σ0⁻¹ :=
  isConj_iff.mpr ⟨permS Γ' e, by rw [permR_eq_permS_inv_mul_σ0_inv_mul_permS]; group⟩

/-- {lean}`permR Γ' e` has the same full cycle type as {lean}`(modularTriple Γ' e).σ0`. -/
theorem fullCycleType_permR (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (permR Γ' e).fullCycleType = (modularTriple Γ' e).σ0.fullCycleType := by
  rw [Perm.fullCycleType_eq_of_isConj (isConj_permR_σ0_inv Γ' e), Perm.fullCycleType_inv]

/-- {lean}`permR Γ' e` has as many orbits as {lean}`(modularTriple Γ' e).σ0`. -/
theorem orbitCount_permR (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    orbitCount (permR Γ' e) = orbitCount (modularTriple Γ' e).σ0 := by
  rw [orbitCount_def, orbitCount_def, ← Perm.card_fullCycleType, ← Perm.card_fullCycleType,
    fullCycleType_permR]

/-- {lean}`permR Γ' e` has order dividing $`3`. -/
@[simp] theorem permR_pow_three (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    permR Γ' e ^ 3 = 1 := by
  rw [permR, ← map_pow, coe_R_pow_three, map_one]

/-- Transporting cosets along {lean}`modularEquiv : TriangleGroup 3 2 0 ≃* PSL(2, ℤ)` identifies
{lean}`modularTriple Γ' e` with {name}`TriangleGroup.cosetTriple`. -/
theorem modularTriple_eq_cosetTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    modularTriple Γ' e =
      TriangleGroup.cosetTriple (Γ'.comap (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)))
        ((TauCeti.QuotientGroup.congrOfMapEq modularEquiv
          (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ')).trans e) := by
  ext1 <;> simp [Equiv.permutationRepresentation_congrOfMapEq]

/-- The $`0`-component of {lean}`modularTriple Γ' e` has order dividing $`3`. -/
theorem modularTriple_σ0_pow_three (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).σ0 ^ 3 = 1 := by
  rw [modularTriple_σ0, ← map_pow, coe_U_pow_three, map_one]

/-- The $`1`-component of {lean}`modularTriple Γ' e` has order dividing $`2`. -/
theorem modularTriple_σ1_sq (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).σ1 ^ 2 = 1 := by
  rw [modularTriple_σ1, ← map_pow, coe_S_sq, map_one]

/-- Every modular coset triple has component orders dividing $`(3, 2, 0)`. -/
theorem hasDividingOrders_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).HasDividingOrders 3 2 0 :=
  (hasDividingOrders_iff _).mpr
    ⟨modularTriple_σ0_pow_three Γ' e, modularTriple_σ1_sq Γ' e, pow_zero _⟩

/-- Every modular coset triple is connected. -/
theorem isConnected_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).IsConnected := by
  rw [modularTriple_eq_cosetTriple]
  exact TriangleGroup.isConnected_cosetTriple _ _

/-- The representation of $`\Delta(3, 2, \infty)` attached to {lean}`modularTriple Γ' e` is the
coset permutation representation of $`\operatorname{PSL}(2, \mathbb{Z})` read through
{name}`modularEquiv`. -/
@[simp] theorem toPerm_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n)
    {ha hb hc} :
    TriangleGroup.toPerm (modularTriple Γ' e) ha hb hc =
      (e.permutationRepresentation (G := PSL(2, ℤ))).comp
        (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) := by
  ext <;> simp

/-- {lean}`modularTriple Γ' e` bundled as a {lean}`ConnectedTriple n`. -/
noncomputable def modularConnectedTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ConnectedTriple n :=
  ⟨modularTriple Γ' e, isConnected_modularTriple Γ' e⟩

/-- The underlying permutation triple of {lean}`modularConnectedTriple Γ' e` is
{lean}`modularTriple Γ' e`. -/
@[simp] theorem coe_modularConnectedTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularConnectedTriple Γ' e : PermutationTriple n) = modularTriple Γ' e := (rfl)

/-- The base point $`e(1)` has stabilizer {lean}`Γ'` under the coset permutation representation. -/
theorem comap_stabilizer_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (MulAction.stabilizer (Perm (Fin n)) (e ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ'))).comap
        (e.permutationRepresentation (G := PSL(2, ℤ))) = Γ' := by
  rw [Equiv.comap_stabilizer_permutationRepresentation, MulAction.stabilizer_quotient]

/-- Changing the numbering of the cosets of {lean}`Γ'` yields an isomorphic modular triple. -/
theorem equivalent_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).Equivalent (modularTriple Γ' e') := by
  rw [modularTriple_eq_cosetTriple Γ' e, modularTriple_eq_cosetTriple Γ' e']
  exact TriangleGroup.equivalent_cosetTriple _ _ _

/-- Changing the numbering of the cosets of {lean}`Γ'` from {lean}`e` to {lean}`e'` relabels the
modular triple by the re-indexing permutation {lean}`e.symm.trans e'`. -/
theorem modularTriple_eq_smul (Γ' : Subgroup PSL(2, ℤ)) (e e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    modularTriple Γ' e' = (e.symm.trans e') • modularTriple Γ' e := by
  rw [modularTriple_eq_cosetTriple Γ' e, modularTriple_eq_cosetTriple Γ' e',
    TriangleGroup.cosetTriple_eq_smul _ (Equiv.trans _ e)]
  congr 1
  ext
  simp

/-- The connected isomorphism class of the modular triple of a finite-index subgroup
$`\Gamma' \le \operatorname{PSL}(2, \mathbb{Z})`, independent of the coset numbering. -/
noncomputable def modularConnectedIsoClass (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    ConnectedIsoClass Γ'.index :=
  have : NeZero Γ'.index := ⟨Subgroup.FiniteIndex.index_ne_zero⟩
  ConnectedIsoClass.mk (modularConnectedTriple Γ' (Γ'.quotientEquivFin rfl))

/-- {lean}`modularConnectedIsoClass Γ'` equals
{lean}`ConnectedIsoClass.mk (modularConnectedTriple Γ' e)` for every coset numbering {lean}`e`. -/
theorem modularConnectedIsoClass_eq_mk (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex]
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin Γ'.index) :
    modularConnectedIsoClass Γ' = ConnectedIsoClass.mk (modularConnectedTriple Γ' e) :=
  ConnectedIsoClass.mk_eq_mk_iff_equivalent.mpr (equivalent_modularTriple Γ' _ e)

/-- The isomorphism class of the modular triple of a finite-index subgroup
$`\Gamma' \le \operatorname{PSL}(2, \mathbb{Z})`, independent of the coset numbering. -/
noncomputable def modularIsoClass (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    IsoClass Γ'.index :=
  (modularConnectedIsoClass Γ').forget

/-- Forgetting connectedness of {lean}`modularConnectedIsoClass Γ'` yields
{lean}`modularIsoClass Γ'`. -/
@[simp] theorem forget_modularConnectedIsoClass (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    (modularConnectedIsoClass Γ').forget = modularIsoClass Γ' := (rfl)

/-- {lean}`modularIsoClass Γ'` equals {lean}`IsoClass.mk (modularTriple Γ' e)` for every coset
numbering {lean}`e`. -/
theorem modularIsoClass_eq_mk (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex]
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin Γ'.index) :
    modularIsoClass Γ' = IsoClass.mk (modularTriple Γ' e) := by
  rw [← forget_modularConnectedIsoClass, modularConnectedIsoClass_eq_mk Γ' e,
    ConnectedIsoClass.forget_mk, coe_modularConnectedTriple]

/-- The isomorphism class of the modular triple of a finite-index subgroup is connected. -/
@[simp] theorem isConnected_modularIsoClass (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    (modularIsoClass Γ').IsConnected := by
  have : NeZero Γ'.index := ⟨Subgroup.FiniteIndex.index_ne_zero⟩
  rw [modularIsoClass_eq_mk Γ' (Γ'.quotientEquivFin rfl), IsoClass.isConnected_mk]
  exact isConnected_modularTriple Γ' _

/-- On the full modular group {lean}`(⊤ : Subgroup PSL(2, ℤ))`, the modular triple is the trivial
triple $`1`. -/
@[simp] theorem modularTriple_top (e : PSL(2, ℤ) ⧸ (⊤ : Subgroup PSL(2, ℤ)) ≃ Fin 1) :
    modularTriple ⊤ e = 1 :=
  Subsingleton.elim _ _

/-! ### Monodromy group and regularity -/

/-- The monodromy group of {lean}`modularTriple Γ' e` is the image of the coset representation on
$`\operatorname{PSL}(2, \mathbb{Z}) / \Gamma'`. -/
theorem monodromyGroup_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).monodromyGroup =
      (e.permutationRepresentation (G := PSL(2, ℤ))).range := by
  rw [modularTriple_eq_cosetTriple, TriangleGroup.monodromyGroup_cosetTriple,
    Equiv.permutationRepresentation_congrOfMapEq, MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective _ modularEquiv.surjective, Subgroup.map_top]

/-- The monodromy group of {lean}`modularTriple Γ' e` is canonically isomorphic to
{lean}`PSL(2, ℤ) ⧸ Γ'.normalCore`. -/
noncomputable def monodromyGroupModularTripleMulEquivQuotientNormalCore
    (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).monodromyGroup ≃* PSL(2, ℤ) ⧸ Γ'.normalCore :=
  (MulEquiv.subgroupCongr (monodromyGroup_modularTriple Γ' e)).trans
    e.rangePermutationRepresentationQuotientMulEquiv

/-- The order of the monodromy group of {lean}`modularTriple Γ' e` equals
$`[\operatorname{PSL}(2, \mathbb{Z}) : \operatorname{normalCore}(\Gamma')]`.
-/
theorem natCard_monodromyGroup_modularTriple (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Nat.card (modularTriple Γ' e).monodromyGroup = Γ'.normalCore.index := by
  rw [monodromyGroup_modularTriple, Equiv.natCard_range_permutationRepresentation_quotient]

/-- {lean}`modularTriple Γ' e` is regular if and only if {lean}`Γ'` is normal in
$`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp] theorem isRegular_modularTriple_iff (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).IsRegular ↔ Γ'.Normal := by
  rw [modularTriple_eq_cosetTriple, TriangleGroup.isRegular_cosetTriple_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hmap : (Γ'.comap (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ))).map
      (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) = Γ' :=
    Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ'
  rw [← hmap]
  exact Subgroup.Normal.map h (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ))
    modularEquiv.surjective

/-- {lean}`Γ'` is normal in $`\operatorname{PSL}(2, \mathbb{Z})` if and only if the monodromy group
of {lean}`modularTriple Γ' e` has order {lean}`n`. -/
theorem normal_iff_card_monodromyGroup_modularTriple (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Γ'.Normal ↔ Nat.card (modularTriple Γ' e).monodromyGroup = n := by
  rw [← isRegular_modularTriple_iff Γ' e, isRegular_iff_card_monodromyGroup,
    and_iff_right (isConnected_modularTriple Γ' e)]

/-! ### Opposite (right-coset / LMFDB) convention and mirror subgroup -/

section OppositeAndMirror

/-- Build the permutation triple {lean}`(σS * σT, σS, σT⁻¹)` from right-coset permutations
{lean}`σS`, {lean}`σT` of an involution {name}`S` and translation {name}`T`. -/
def ofRightCosetPerms (σS σT : Perm (Fin n)) (hS : σS ^ 2 = 1) : PermutationTriple n where
  σ0 := σS * σT
  σ1 := σS
  σinf := σT⁻¹
  product_eq_one := by
    have hS' : σS * σS = 1 := by rwa [← sq]
    calc σT⁻¹ * σS * (σS * σT)
        = σT⁻¹ * (σS * σS) * σT := by group
      _ = 1 := by rw [hS', mul_one, inv_mul_cancel]

/-- The $`0`-component of {lean}`ofRightCosetPerms σS σT hS` is {lean}`σS * σT`. -/
@[simp] theorem ofRightCosetPerms_σ0 (σS σT : Perm (Fin n)) (hS : σS ^ 2 = 1) :
    (ofRightCosetPerms σS σT hS).σ0 = σS * σT := (rfl)

/-- The $`1`-component of {lean}`ofRightCosetPerms σS σT hS` is {lean}`σS`. -/
@[simp] theorem ofRightCosetPerms_σ1 (σS σT : Perm (Fin n)) (hS : σS ^ 2 = 1) :
    (ofRightCosetPerms σS σT hS).σ1 = σS := (rfl)

/-- The $`\infty`-component of {lean}`ofRightCosetPerms σS σT hS` is {lean}`σT⁻¹`. -/
@[simp] theorem ofRightCosetPerms_σinf (σS σT : Perm (Fin n)) (hS : σS ^ 2 = 1) :
    (ofRightCosetPerms σS σT hS).σinf = σT⁻¹ := (rfl)

/-- Under the left-coset numbering
{lean}`(QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ').symm.trans r` induced from a
right-coset numbering {lean}`r` by $`g \Gamma' \mapsto \Gamma' g^{-1}`, passing to
{name}`PermutationTriple.equivOppositeConvention` recovers the right-multiplication permutations of
{name}`U`, {name}`S`, and {name}`T` on right cosets. -/
theorem equivOppositeConvention_modularTriple_quotientRightRel (Γ' : Subgroup PSL(2, ℤ))
    (r : Quotient (QuotientGroup.rightRel Γ') ≃ Fin n) :
    (equivOppositeConvention n
      (modularTriple Γ'
        ((QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ').symm.trans r))).val =
      (r.permCongr (Γ'.rightCosetPerm (U : PSL(2, ℤ))),
        r.permCongr (Γ'.rightCosetPerm (S : PSL(2, ℤ))),
        r.permCongr (Γ'.rightCosetPerm (T : PSL(2, ℤ)))) := by
  simp [Equiv.permCongr_rightCosetPerm]

/-- *LMFDB row translation.* In terms of the right-coset permutations $`\mathrm{sRow}` :=
{lean}`r.permCongr (Γ'.rightCosetPerm (S : PSL(2, ℤ)))` and $`\mathrm{tRow}` :=
{lean}`r.permCongr (Γ'.rightCosetPerm (T : PSL(2, ℤ)))`, the right-coset permutation of $`R = S T`
is $`\mathrm{tRow} \cdot \mathrm{sRow}`, the modular triple under the induced left-coset numbering
is $`(\mathrm{sRow} \cdot \mathrm{tRow}, \mathrm{sRow}, \mathrm{tRow}^{-1})`, and {name}`permR` is
the inverse of the right-coset permutation of {name}`R`. -/
theorem modularTriple_quotientRightRel (Γ' : Subgroup PSL(2, ℤ))
    (r : Quotient (QuotientGroup.rightRel Γ') ≃ Fin n) :
    let e := (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ').symm.trans r
    let sRow := r.permCongr (Γ'.rightCosetPerm (S : PSL(2, ℤ)))
    let tRow := r.permCongr (Γ'.rightCosetPerm (T : PSL(2, ℤ)))
    r.permCongr (Γ'.rightCosetPerm (R : PSL(2, ℤ))) = tRow * sRow ∧
      (modularTriple Γ' e).σ0 = sRow * tRow ∧
      (modularTriple Γ' e).σ1 = sRow ∧
      (modularTriple Γ' e).σinf = tRow⁻¹ ∧
      permR Γ' e = (r.permCongr (Γ'.rightCosetPerm (R : PSL(2, ℤ))))⁻¹ := by
  intro e sRow tRow
  have hS : sRow = e.permutationRepresentation (S : PSL(2, ℤ)) := by
    dsimp only [sRow, e]
    rw [Equiv.permCongr_rightCosetPerm, ← map_inv, coe_S_inv]
  refine ⟨?_, ?_, hS.symm, ?_, ?_⟩
  · dsimp only [sRow, tRow]
    rw [R_def, QuotientGroup.mk_mul, Γ'.rightCosetPerm_mul, r.permCongr_mul]
  · rw [modularTriple_σ0, U_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, hS]
    dsimp only [tRow, e]
    rw [Equiv.permCongr_rightCosetPerm]
  · dsimp only [tRow, e]
    rw [modularTriple_σinf, Equiv.permCongr_rightCosetPerm, inv_inv]
  · dsimp only [e]
    rw [permR, Equiv.permCongr_rightCosetPerm, inv_inv]

/-- Bundled form of {name}`modularTriple_quotientRightRel` in terms of {name}`ofRightCosetPerms`. -/
theorem modularTriple_quotientRightRel_eq_ofRightCosetPerms (Γ' : Subgroup PSL(2, ℤ))
    (r : Quotient (QuotientGroup.rightRel Γ') ≃ Fin n) :
    modularTriple Γ' ((QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ').symm.trans r) =
      ofRightCosetPerms
        (r.permCongr (Γ'.rightCosetPerm (S : PSL(2, ℤ))))
        (r.permCongr (Γ'.rightCosetPerm (T : PSL(2, ℤ))))
        (by
          rw [sq, ← r.permCongr_mul, ← Γ'.rightCosetPerm_mul, ← sq, coe_S_sq,
            Γ'.rightCosetPerm_one]
          exact Equiv.ext fun _ ↦ by simp) := by
  obtain ⟨-, h0, h1, _⟩ := modularTriple_quotientRightRel Γ' r
  exact ext_of_two h0 h1

/-- For a numbering {lean}`eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n` of the right cosets $`\Gamma' g`, the
right-action permutations satisfy
$`\rho_R(\operatorname{op}(R)) = \rho_R(\operatorname{op}(T)) \cdot \rho_R(\operatorname{op}(S))`.
-/
theorem rightCoset_permR_eq (Γ' : Subgroup PSL(2, ℤ)) (eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n) :
    eR.permutationRepresentation (MulOpposite.op (R : PSL(2, ℤ))) =
      eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ))) *
        eR.permutationRepresentation (MulOpposite.op (S : PSL(2, ℤ))) := by
  rw [← map_mul, ← MulOpposite.op_mul, ← QuotientGroup.mk_mul, R_def]

/-- Under {lean}`Γ'.quotientEquivOp : PSL(2, ℤ) ⧸ Γ' ≃ PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op`
($`g \Gamma' \mapsto \Gamma' g^{-1}`), {name}`equivOppositeConvention` sends {name}`modularTriple`
to the right-action permutations of $`U, S, T`. -/
theorem equivOppositeConvention_modularTriple_quotientEquivOp (Γ' : Subgroup PSL(2, ℤ))
    (eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n) :
    (equivOppositeConvention n (modularTriple Γ' (Γ'.quotientEquivOp.trans eR))).val =
      (eR.permutationRepresentation (MulOpposite.op (U : PSL(2, ℤ))),
        eR.permutationRepresentation (MulOpposite.op (S : PSL(2, ℤ))),
        eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ)))) := by
  simp [equivOppositeConvention_apply_coe]

/-- Transporting a right-coset numbering {lean}`eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n` along
{lean}`Γ'.quotientEquivOp` yields {name}`ofRightCosetPerms` for $`\operatorname{op} S` and
$`\operatorname{op} T`. -/
theorem modularTriple_quotientEquivOp_eq_ofRightCosetPerms (Γ' : Subgroup PSL(2, ℤ))
    (eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n) :
    modularTriple Γ' (Γ'.quotientEquivOp.trans eR) =
      ofRightCosetPerms
        (eR.permutationRepresentation (MulOpposite.op (S : PSL(2, ℤ))))
        (eR.permutationRepresentation (MulOpposite.op (T : PSL(2, ℤ))))
        (by rw [← map_pow, ← MulOpposite.op_pow, coe_S_sq, MulOpposite.op_one, map_one]) := by
  have hUinv : (U : PSL(2, ℤ))⁻¹ = (T : PSL(2, ℤ)) * S := by
    rw [U_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, _root_.mul_inv_rev, inv_inv, coe_S_inv]
  refine ext_of_two ?_ ?_
  · rw [modularTriple_σ0, Equiv.permutationRepresentation_quotientEquivOp_trans_apply,
      ← map_inv, ← MulOpposite.op_inv, hUinv, MulOpposite.op_mul, map_mul, ofRightCosetPerms_σ0]
  · rw [modularTriple_σ1, Equiv.permutationRepresentation_quotientEquivOp_trans_apply,
      ← map_inv, ← MulOpposite.op_inv, coe_S_inv, ofRightCosetPerms_σ1]

/-- Under {lean}`Γ'.quotientEquivOp.trans eR`, {name}`permR` is the inverse of the right-action
permutation of $`\operatorname{op} R`. -/
@[simp] theorem permR_quotientEquivOp_trans (Γ' : Subgroup PSL(2, ℤ))
    (eR : PSL(2, ℤ)ᵐᵒᵖ ⧸ Γ'.op ≃ Fin n) :
    permR Γ' (Γ'.quotientEquivOp.trans eR) =
      (eR.permutationRepresentation (MulOpposite.op (R : PSL(2, ℤ))))⁻¹ :=
  Equiv.permutationRepresentation_quotientEquivOp_trans_apply Γ' eR (R : PSL(2, ℤ))

/-- Coordinate reflection by $`\operatorname{diag}(-1, 1)` inverts {name}`T` in
$`\operatorname{SL}(2, \mathbb{Z})`. -/
@[simp] theorem conjJ_T : SpecialLinearGroup.conjJ T = T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_T]

/-- Coordinate reflection by $`\operatorname{diag}(-1, 1)` sends $`U = S T^{-1}` to $`-R` in
$`\operatorname{SL}(2, \mathbb{Z})`. -/
@[simp] theorem conjJ_U : SpecialLinearGroup.conjJ U = -R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_U, coe_R]

/-- The involutive automorphism of $`\operatorname{PSL}(2, \mathbb{Z})` induced by conjugation by
$`\operatorname{diag}(-1, 1)` on $`\operatorname{SL}(2, \mathbb{Z})`. -/
def conjJAut : MulAut PSL(2, ℤ) :=
  MulAut.mapQuotient (Subgroup.center SL(2, ℤ)) SpecialLinearGroup.conjJMulAut

/-- {name}`conjJAut` acts on the projective class of $`\gamma : \operatorname{SL}(2, \mathbb{Z})`
via {name}`SpecialLinearGroup.conjJ`. -/
theorem conjJAut_mk (γ : SL(2, ℤ)) :
    conjJAut (γ : PSL(2, ℤ)) = (SpecialLinearGroup.conjJ γ : PSL(2, ℤ)) :=
  (MulAut.mapQuotient_mk (Subgroup.center SL(2, ℤ)) SpecialLinearGroup.conjJMulAut γ).trans
    (congrArg _ (SpecialLinearGroup.conjJMulAut_apply γ))

/-- {name}`conjJAut` is an involution of $`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp] theorem conjJAut_conjJAut (g : PSL(2, ℤ)) : conjJAut (conjJAut g) = g :=
  QuotientGroup.induction_on g fun γ ↦ by
    rw [conjJAut_mk, conjJAut_mk, SpecialLinearGroup.conjJ_conjJ]

/-- Being an involution, {name}`conjJAut` equals its own inverse. -/
@[simp] theorem conjJAut_symm : conjJAut.symm = conjJAut :=
  MulEquiv.ext fun g ↦ conjJAut.symm_apply_eq.mpr (conjJAut_conjJAut g).symm

/-- Mapping a subgroup along the involution {name}`conjJAut` twice gives it back. -/
@[simp] theorem map_conjJAut_map_conjJAut (Γ' : Subgroup PSL(2, ℤ)) :
    (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))).map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) = Γ' := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id Γ'
  exact MonoidHom.ext conjJAut_conjJAut

/-- {name}`conjJAut` fixes {name}`S` in $`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp] theorem conjJAut_S : conjJAut (S : PSL(2, ℤ)) = S := by
  rw [conjJAut_mk, SpecialLinearGroup.conjJ_S, QuotientGroup.eq,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  simp

/-- {name}`conjJAut` inverts {name}`T` in $`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp] theorem conjJAut_T : conjJAut (T : PSL(2, ℤ)) = (T : PSL(2, ℤ))⁻¹ := by
  rw [conjJAut_mk, conjJ_T, QuotientGroup.mk_inv]

/-- {name}`conjJAut` sends $`U = S T^{-1}` to $`R = S T`. -/
@[simp] theorem conjJAut_U : conjJAut (U : PSL(2, ℤ)) = R := by
  rw [U_def, R_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, conjJAut_S,
    conjJAut_T, inv_inv, QuotientGroup.mk_mul]

/-- {name}`conjJAut` sends $`R = S T` to $`U = S T^{-1}`. -/
@[simp] theorem conjJAut_R : conjJAut (R : PSL(2, ℤ)) = U := by
  rw [← conjJAut_U, conjJAut_conjJAut]

/-- Under {name}`modularEquiv`, {name}`conjJAut` corresponds to {name}`TriangleGroup.mirror`. -/
theorem conjJAut_modularEquiv (x : TriangleGroup 3 2 0) :
    conjJAut (modularEquiv x) = modularEquiv (TriangleGroup.mirror x) := by
  have h : conjJAut.toMonoidHom.comp (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) =
      (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)).comp
        (TriangleGroup.mirror (a := 3) (b := 2) (c := 0)).toMonoidHom := by
    apply TriangleGroup.hom_ext
    · simp [coe_S_mul_coe_U_inv_mul_coe_S]
    · simp
  exact DFunLike.congr_fun h x

/-- Transporting a coset numbering along {name}`conjJAut` mirrors the modular triple. -/
theorem modularTriple_congrOfMapEq_conjJAut {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)}
    (h : Γ₁.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) = Γ₂) (e : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n) :
    modularTriple Γ₁ ((TauCeti.QuotientGroup.congrOfMapEq conjJAut h).trans e) =
      (modularTriple Γ₂ e).mirror := by
  ext1
  · simp only [modularTriple_σ0, mirror_σ0, modularTriple_σ1,
      Equiv.permutationRepresentation_congrOfMapEq, MonoidHom.comp_apply]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (by simpa [coe_S_inv] using coe_S_mul_coe_U_inv_mul_coe_S.symm)
  · simp [Equiv.permutationRepresentation_congrOfMapEq, ← map_inv]

/-- For any coset numberings, the modular triple of the mirror subgroup
{lean}`Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))` is isomorphic to the mirror of
{lean}`modularTriple Γ' e`. -/
theorem equivalent_mirror_modularTriple (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n)
    (e' : PSL(2, ℤ) ⧸ Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ)) ≃ Fin n) :
    (modularTriple (Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) e').Equivalent
      (modularTriple Γ' e).mirror := by
  have hmap := map_conjJAut_map_conjJAut Γ'
  rw [← IsoClass.mk_eq_mk_iff,
    IsoClass.mk_eq_mk_iff.mpr
      (equivalent_modularTriple _ e' ((TauCeti.QuotientGroup.congrOfMapEq conjJAut hmap).trans e)),
    modularTriple_congrOfMapEq_conjJAut hmap e]

end OppositeAndMirror

/-! ### Millington's theorem and pointed Millington for $`\operatorname{PSL}(2, \mathbb{Z})` -/

/-- *Millington's theorem.* Two modular coset triples of degree {lean}`n` are isomorphic if and only
if the subgroups are conjugate in $`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem millington {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)}
    (e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n) (e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n) :
    (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂) ↔
      ∃ g : ConjAct PSL(2, ℤ), g • Γ₁ = Γ₂ := by
  rw [modularTriple_eq_cosetTriple Γ₁ e₁, modularTriple_eq_cosetTriple Γ₂ e₂,
    TriangleGroup.cosetTriple_equivalent_cosetTriple_iff]
  simp_rw [← MulAction.mem_orbit_iff, TauCeti.mem_orbit_conjAct_iff]
  exact Subgroup.exists_map_conj_comap_eq_iff modularEquiv Γ₁ Γ₂

/-- {lean}`Γ'` is conjugate in $`\operatorname{PSL}(2, \mathbb{Z})` to its mirror
{lean}`Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))` exactly when its modular triple is isomorphic to
its mirror triple. -/
theorem exists_conjAct_smul_eq_map_conjJAut_iff (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (∃ g : ConjAct PSL(2, ℤ), g • Γ' = Γ'.map (conjJAut : PSL(2, ℤ) →* PSL(2, ℤ))) ↔
      (modularTriple Γ' e).Equivalent (modularTriple Γ' e).mirror := by
  have hmap := map_conjJAut_map_conjJAut Γ'
  rw [← millington e ((TauCeti.QuotientGroup.congrOfMapEq conjJAut hmap).trans e),
    modularTriple_congrOfMapEq_conjJAut]

/-- *Pointed Millington criterion for $`\operatorname{PSL}(2, \mathbb{Z})`.* Two modular triples
marked at their base cosets $`e_1 1` and $`e_2 1` define the same marked isomorphism class if and
only if $`\Gamma_1 = \Gamma_2`. -/
theorem markedIsoClass_modularTriple_eq_iff {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)}
    (e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n) (e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n) :
    MarkedIsoClass.mk ⟨modularTriple Γ₁ e₁, isConnected_modularTriple Γ₁ e₁⟩
        (e₁ ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ₁)) =
      MarkedIsoClass.mk ⟨modularTriple Γ₂ e₂, isConnected_modularTriple Γ₂ e₂⟩
        (e₂ ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ₂)) ↔
      Γ₁ = Γ₂ := by
  let f₁ := (TauCeti.QuotientGroup.congrOfMapEq modularEquiv
    (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ₁)).trans e₁
  let f₂ := (TauCeti.QuotientGroup.congrOfMapEq modularEquiv
    (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ₂)).trans e₂
  have hf₁ : e₁ ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ₁) =
      f₁ ((1 : TriangleGroup 3 2 0) : TriangleGroup 3 2 0 ⧸ _) := by simp [f₁]
  have hf₂ : e₂ ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ₂) =
      f₂ ((1 : TriangleGroup 3 2 0) : TriangleGroup 3 2 0 ⧸ _) := by simp [f₂]
  have hc₁ : (⟨modularTriple Γ₁ e₁, isConnected_modularTriple Γ₁ e₁⟩ : ConnectedTriple n) =
      ⟨TriangleGroup.cosetTriple _ f₁, TriangleGroup.isConnected_cosetTriple _ f₁⟩ :=
    Subtype.ext (modularTriple_eq_cosetTriple Γ₁ e₁)
  have hc₂ : (⟨modularTriple Γ₂ e₂, isConnected_modularTriple Γ₂ e₂⟩ : ConnectedTriple n) =
      ⟨TriangleGroup.cosetTriple _ f₂, TriangleGroup.isConnected_cosetTriple _ f₂⟩ :=
    Subtype.ext (modularTriple_eq_cosetTriple Γ₂ e₂)
  rw [hc₁, hc₂, hf₁, hf₂, TriangleGroup.markedIsoClass_cosetTriple_eq_iff,
    (Subgroup.comap_injective modularEquiv.surjective).eq_iff]

/-- *Pointed surjectivity of {name}`modularTriple`.* Every connected permutation triple {lean}`t` of
degree {lean}`n` with {lean}`σ0 ^ 3 = 1` and {lean}`σ1 ^ 2 = 1` and chosen sheet {lean}`i : Fin n`
is literally equal to {forward_lean}`modularTriple Γ' e` for a finite-index subgroup $`\Gamma'` of
$`\operatorname{PSL}(2, \mathbb{Z})` of index {lean}`n` and a coset numbering $`e` sending $`1` to
{lean}`i`. -/
theorem exists_modularTriple_eq {t : PermutationTriple n} (ht : t.IsConnected)
    (h0 : t.σ0 ^ 3 = 1) (h1 : t.σ1 ^ 2 = 1) (i : Fin n) :
    ∃ (Γ' : Subgroup PSL(2, ℤ)) (_ : Γ'.FiniteIndex) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n),
      Γ'.index = n ∧ e ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') = i ∧ modularTriple Γ' e = t := by
  obtain ⟨H, _, eH, -, heH1, rfl⟩ :=
    TriangleGroup.exists_cosetTriple_eq ht ((hasDividingOrders_iff t).mpr ⟨h0, h1, pow_zero _⟩) i
  let Γ' : Subgroup PSL(2, ℤ) := H.map (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ))
  let cv := TauCeti.QuotientGroup.congrOfMapEq modularEquiv (rfl : H.map _ = Γ')
  let e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n := cv.symm.trans eH
  refine ⟨Γ', Γ'.finiteIndex_of_equiv e, e, Γ'.index_eq_of_equiv e, ?_, ?_⟩
  · have hsymm : cv.symm ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') =
        ((1 : TriangleGroup 3 2 0) : TriangleGroup 3 2 0 ⧸ H) := by
      rw [Equiv.symm_apply_eq, TauCeti.QuotientGroup.congrOfMapEq_mk, map_one]
    exact (congrArg eH hsymm).trans heH1
  · have hcv : cv.trans e = eH := Equiv.ext fun _ ↦ by simp [e]
    ext1 <;> simp [← hcv, cv]

/-- *Surjectivity of Millington's dictionary.* Every connected permutation triple of degree
{lean}`n` with {lean}`σ0 ^ 3 = 1` and {lean}`σ1 ^ 2 = 1` is isomorphic to the modular triple of a
finite-index subgroup of $`\operatorname{PSL}(2, \mathbb{Z})` of index {lean}`n`. -/
theorem exists_modularTriple_equivalent {t : PermutationTriple n} (ht : t.IsConnected)
    (h0 : t.σ0 ^ 3 = 1) (h1 : t.σ1 ^ 2 = 1) :
    ∃ (Γ' : Subgroup PSL(2, ℤ)) (_ : Γ'.FiniteIndex) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n),
      Γ'.index = n ∧ (modularTriple Γ' e).Equivalent t := by
  obtain ⟨Γ', hfin, e, hΓ, -, rfl⟩ :=
    exists_modularTriple_eq ht h0 h1 ⟨0, Nat.pos_of_ne_zero ht.ne_zero⟩
  exact ⟨Γ', hfin, e, hΓ, IsoClass.mk_eq_mk_iff.mp rfl⟩

/-- The isomorphism classes of connected permutation triples of degree {lean}`n` with
{lean}`σ0 ^ 3 = 1` and {lean}`σ1 ^ 2 = 1`. -/
def modularIsoClasses (n : ℕ) : Set (IsoClass n) :=
  IsoClass.mk '' {t | t.IsConnected ∧ t.σ0 ^ 3 = 1 ∧ t.σ1 ^ 2 = 1}

/-- The isomorphism class of {lean}`t` lies in {lean}`modularIsoClasses n` if and only if {lean}`t`
is connected with {lean}`t.σ0 ^ 3 = 1` and {lean}`t.σ1 ^ 2 = 1`. -/
@[simp] theorem mk_mem_modularIsoClasses_iff {t : PermutationTriple n} :
    IsoClass.mk t ∈ modularIsoClasses n ↔ t.IsConnected ∧ t.σ0 ^ 3 = 1 ∧ t.σ1 ^ 2 = 1 := by
  refine ⟨?_, fun h ↦ ⟨t, h, rfl⟩⟩
  rintro ⟨t', ⟨hc, h0, h1⟩, h⟩
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp (IsoClass.mk_eq_mk_iff.mp h)
  exact ⟨(isConnected_smul_iff τ t').mpr hc, by simp [h0], by simp [h1]⟩

/-- {lean}`modularIsoClasses n` agrees with {lean}`TriangleGroup.connectedIsoClasses 3 2 0 n`. -/
theorem modularIsoClasses_eq_connectedIsoClasses (n : ℕ) :
    modularIsoClasses n = TriangleGroup.connectedIsoClasses 3 2 0 n := by
  ext c
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective c
  simp [hasDividingOrders_iff]

/-- *Millington's theorem (bundled bijection).* For $`n \ne 0`, conjugacy classes of subgroups of
$`\operatorname{PSL}(2, \mathbb{Z})` of index {lean}`n` are in bijection with
{lean}`modularIsoClasses n`. -/
noncomputable def modularIsoClassEquiv [NeZero n] :
    MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) n) ≃
      modularIsoClasses n :=
  (modularEquiv.symm.orbitRelQuotientOfIndexEquiv n).trans <|
    TriangleGroup.cosetIsoClassEquiv.trans <|
      Set.equivOfEq (modularIsoClasses_eq_connectedIsoClasses n).symm

/-- {name}`modularIsoClassEquiv` sends the conjugacy class of {lean}`Γ'` to
{lean}`IsoClass.mk (modularTriple Γ' e)` for any numbering {lean}`e` of the cosets of {lean}`Γ'`. -/
theorem coe_modularIsoClassEquiv_mk [NeZero n] (Γ' : Subgroup.ofIndex PSL(2, ℤ) n)
    (e : PSL(2, ℤ) ⧸ Γ'.val ≃ Fin n) :
    (modularIsoClassEquiv (Quotient.mk'' Γ') : IsoClass n) =
      IsoClass.mk (modularTriple Γ'.val e) := by
  have hcomap : (modularEquiv.symm.ofIndexEquiv n Γ' : Subgroup (TriangleGroup 3 2 0)) =
      Γ'.val.comap (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) :=
    (modularEquiv.symm.coe_ofIndexEquiv_apply n Γ').trans
      (Subgroup.comap_equiv_eq_map_symm modularEquiv Γ'.val).symm
  rw [modularIsoClassEquiv, Equiv.trans_apply, Equiv.trans_apply,
    MulEquiv.orbitRelQuotientOfIndexEquiv_mk, Set.equivOfEq_apply]
  have heq := TriangleGroup.coe_cosetIsoClassEquiv_mk (modularEquiv.symm.ofIndexEquiv n Γ')
    ((Subgroup.quotientEquivOfEq hcomap).trans
      ((TauCeti.QuotientGroup.congrOfMapEq modularEquiv
        (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ'.val)).trans e))
  rw [heq, modularTriple_eq_cosetTriple Γ'.val e, IsoClass.mk_eq_mk_iff,
    TriangleGroup.cosetTriple_equivalent_cosetTriple_iff]
  exact ⟨1, by rw [one_smul, hcomap]⟩

/-- *Millington's theorem on {name}`ConnectedIsoClass`.* For $`n \ne 0`, conjugacy classes of
index-{lean}`n` subgroups of $`\operatorname{PSL}(2, \mathbb{Z})` biject with
{lean}`{C : ConnectedIsoClass n // C.HasDividingOrders 3 2 0}`. -/
noncomputable def modularConnectedIsoClassEquiv [NeZero n] :
    MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) n) ≃
      {C : ConnectedIsoClass n // C.HasDividingOrders 3 2 0} :=
  (modularEquiv.symm.orbitRelQuotientOfIndexEquiv n).trans TriangleGroup.cosetConnectedIsoClassEquiv

/-- {name}`modularConnectedIsoClassEquiv` sends the conjugacy class of {lean}`Γ'` to
{lean}`ConnectedIsoClass.mk (modularConnectedTriple Γ'.1 e)`, for any coset numbering {lean}`e`. -/
theorem coe_modularConnectedIsoClassEquiv_mk [NeZero n] (Γ' : Subgroup.ofIndex PSL(2, ℤ) n)
    (e : PSL(2, ℤ) ⧸ Γ'.val ≃ Fin n) :
    (modularConnectedIsoClassEquiv (Quotient.mk'' Γ') : ConnectedIsoClass n) =
      ConnectedIsoClass.mk (modularConnectedTriple Γ'.val e) := by
  have hcomap : (modularEquiv.symm.ofIndexEquiv n Γ' : Subgroup (TriangleGroup 3 2 0)) =
      Γ'.val.comap (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) :=
    (modularEquiv.symm.coe_ofIndexEquiv_apply n Γ').trans
      (Subgroup.comap_equiv_eq_map_symm modularEquiv Γ'.val).symm
  rw [modularConnectedIsoClassEquiv, Equiv.trans_apply, MulEquiv.orbitRelQuotientOfIndexEquiv_mk,
    TriangleGroup.coe_cosetConnectedIsoClassEquiv_mk _
      ((Subgroup.quotientEquivOfEq hcomap).trans
        ((TauCeti.QuotientGroup.congrOfMapEq modularEquiv
          (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ'.val)).trans e)),
    ConnectedIsoClass.mk_eq_mk_iff_equivalent, TriangleGroup.coe_cosetConnectedTriple,
    coe_modularConnectedTriple, modularTriple_eq_cosetTriple Γ'.val e,
    TriangleGroup.cosetTriple_equivalent_cosetTriple_iff]
  exact ⟨1, by rw [one_smul, hcomap]⟩

/-- The marked isomorphism classes of connected permutation triples of degree {lean}`n` with
{lean}`σ0 ^ 3 = 1` and {lean}`σ1 ^ 2 = 1`. -/
def modularMarkedIsoClasses (n : ℕ) : Set (MarkedIsoClass n) :=
  {m | ∃ (t : ConnectedTriple n) (i : Fin n),
    t.val.σ0 ^ 3 = 1 ∧ t.val.σ1 ^ 2 = 1 ∧ MarkedIsoClass.mk t i = m}

/-- The marked class of $`(t, i)` lies in {lean}`modularMarkedIsoClasses n` if and only if
{lean}`t.1.σ0 ^ 3 = 1` and {lean}`t.1.σ1 ^ 2 = 1`. -/
@[simp] theorem mk_mem_modularMarkedIsoClasses_iff {t : ConnectedTriple n} {i : Fin n} :
    MarkedIsoClass.mk t i ∈ modularMarkedIsoClasses n ↔ t.val.σ0 ^ 3 = 1 ∧ t.val.σ1 ^ 2 = 1 := by
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨t, i, h0, h1, rfl⟩⟩
  rintro ⟨t', i', h0, h1, h⟩
  obtain ⟨τ, hτ, -⟩ := MarkedIsoClass.mk_eq_mk_iff_exists_smul.mp h.symm
  have hval : (t : PermutationTriple n) = τ • t'.val := by rw [← hτ, ConnectedTriple.coe_smul]
  rw [hval]
  exact ⟨by simp [h0], by simp [h1]⟩

/-- {lean}`modularMarkedIsoClasses n` agrees with {lean}`TriangleGroup.markedIsoClasses 3 2 0 n`. -/
theorem modularMarkedIsoClasses_eq_markedIsoClasses (n : ℕ) :
    modularMarkedIsoClasses n = TriangleGroup.markedIsoClasses 3 2 0 n := by
  ext m
  obtain ⟨t, i, rfl⟩ := MarkedIsoClass.mk_surjective m
  simp [hasDividingOrders_iff]

/-- *Pointed Millington bijection for $`\operatorname{PSL}(2, \mathbb{Z})`.* For $`n \ne 0`,
subgroups of $`\operatorname{PSL}(2, \mathbb{Z})` of index {lean}`n` are in bijection with
{lean}`modularMarkedIsoClasses n`. -/
noncomputable def modularMarkedIsoClassEquiv [NeZero n] :
    Subgroup.ofIndex PSL(2, ℤ) n ≃ modularMarkedIsoClasses n :=
  (modularEquiv.symm.ofIndexEquiv n).trans <|
    TriangleGroup.cosetMarkedIsoClassEquiv.trans <|
      Set.equivOfEq (modularMarkedIsoClasses_eq_markedIsoClasses n).symm

/-- {name}`modularMarkedIsoClassEquiv` sends {lean}`Γ'` to the class of {lean}`modularTriple Γ' e`
marked at the base coset $`e(1)`, independently of {lean}`e`. -/
theorem coe_modularMarkedIsoClassEquiv_apply [NeZero n] (Γ' : Subgroup.ofIndex PSL(2, ℤ) n)
    (e : PSL(2, ℤ) ⧸ Γ'.val ≃ Fin n) :
    (modularMarkedIsoClassEquiv Γ' : MarkedIsoClass n) =
      MarkedIsoClass.mk ⟨modularTriple Γ'.val e, isConnected_modularTriple Γ'.val e⟩
        (e ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ'.val)) := by
  have hcomap : (modularEquiv.symm.ofIndexEquiv n Γ' : Subgroup (TriangleGroup 3 2 0)) =
      Γ'.val.comap (modularEquiv : TriangleGroup 3 2 0 →* PSL(2, ℤ)) :=
    (modularEquiv.symm.coe_ofIndexEquiv_apply n Γ').trans
      (Subgroup.comap_equiv_eq_map_symm modularEquiv Γ'.val).symm
  let f := (TauCeti.QuotientGroup.congrOfMapEq modularEquiv
    (Subgroup.map_comap_eq_self_of_surjective modularEquiv.surjective Γ'.val)).trans e
  rw [modularMarkedIsoClassEquiv, Equiv.trans_apply, Equiv.trans_apply, Set.equivOfEq_apply,
    TriangleGroup.coe_cosetMarkedIsoClassEquiv_apply _
      ((Subgroup.quotientEquivOfEq hcomap).trans f)]
  have hf : e ((1 : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ'.val) =
      f ((1 : TriangleGroup 3 2 0) : TriangleGroup 3 2 0 ⧸ _) := by simp [f]
  have hc : (⟨modularTriple Γ'.val e, isConnected_modularTriple Γ'.val e⟩ : ConnectedTriple n) =
      ⟨TriangleGroup.cosetTriple _ f, TriangleGroup.isConnected_cosetTriple _ f⟩ :=
    Subtype.ext (modularTriple_eq_cosetTriple Γ'.val e)
  rw [hc, hf, TriangleGroup.markedIsoClass_cosetTriple_eq_iff]
  exact hcomap

/-! ### Automorphism group, class-count formula, and finiteness at fixed index -/

/-- The automorphism group of {lean}`modularTriple Γ' e` is canonically isomorphic to
{lean}`(Γ'.normalizerQuotient)ᵐᵒᵖ`. -/
noncomputable def automorphismGroupModularTripleMulEquiv (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).automorphismGroup ≃* (Γ'.normalizerQuotient)ᵐᵒᵖ :=
  (MulEquiv.subgroupCongr <| by
    rw [automorphismGroup_eq_centralizer_monodromyGroup, monodromyGroup_modularTriple,
      MonoidHom.coe_range]).trans
    e.centralizerPermutationRepresentationQuotientMulEquiv

/-- The order of the automorphism group of {lean}`modularTriple Γ' e` equals
$`[N_{\operatorname{PSL}(2,\mathbb{Z})}(\Gamma') : \Gamma']`. -/
theorem natCard_automorphismGroup_modularTriple (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Nat.card (modularTriple Γ' e).automorphismGroup =
      Γ'.relIndex (Subgroup.normalizer (Γ' : Set PSL(2, ℤ))) := by
  rw [Nat.card_congr (automorphismGroupModularTripleMulEquiv Γ' e).toEquiv,
    ← e.natCard_centralizer_permutationRepresentation_quotient,
    Nat.card_congr e.centralizerPermutationRepresentationQuotientMulEquiv.toEquiv]

/-- The subgroups $`\Gamma'' \le \operatorname{PSL}(2, \mathbb{Z})` realizing the isomorphism class
of {lean}`modularTriple Γ' e` are precisely the conjugates of {lean}`Γ'` in
$`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem setOf_exists_modularTriple_equivalent_eq_orbit (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    {Γ'' : Subgroup PSL(2, ℤ) | ∃ e'' : PSL(2, ℤ) ⧸ Γ'' ≃ Fin n,
      (modularTriple Γ'' e'').Equivalent (modularTriple Γ' e)} =
      MulAction.orbit (ConjAct PSL(2, ℤ)) Γ' := by
  ext Γ''
  rw [Set.mem_ofPred, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨e'', heq⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (millington e'' e).mp heq
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  · obtain ⟨c, rfl⟩ := ConjAct.toConjAct.surjective g
    exact ⟨(Subgroup.quotientEquivOfConjAct hg).symm.trans e,
      (millington _ e).mpr ⟨(ConjAct.toConjAct c)⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- *Number of subgroups in a modular triple class.* The number of subgroups of
$`\operatorname{PSL}(2, \mathbb{Z})` realizing the isomorphism class of {lean}`modularTriple Γ' e`
times $`\#\operatorname{Aut}(\operatorname{modularTriple}(\Gamma', e))` equals {lean}`n`.
-/
theorem card_subgroups_of_class (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Nat.card {Γ'' : Subgroup PSL(2, ℤ) // ∃ e'' : PSL(2, ℤ) ⧸ Γ'' ≃ Fin n,
        (modularTriple Γ'' e'').Equivalent (modularTriple Γ' e)} *
      Nat.card (modularTriple Γ' e).automorphismGroup = n := by
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, setOf_exists_modularTriple_equivalent_eq_orbit Γ' e,
    natCard_automorphismGroup_modularTriple Γ' e, Γ'.ncard_orbit_mul_relIndex_normalizer,
    Γ'.index_eq_of_equiv e]

/-- The number of conjugates of {lean}`Γ'` in $`\operatorname{PSL}(2, \mathbb{Z})` equals {lean}`n`
divided by the order of {lean}`(modularTriple Γ' e).automorphismGroup`. -/
theorem natCard_orbit_conjAct_eq_div_automorphismGroup (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    Nat.card (MulAction.orbit (ConjAct PSL(2, ℤ)) Γ') =
      n / Nat.card (modularTriple Γ' e).automorphismGroup := by
  rw [(modularTriple Γ' e).automorphismGroup_eq_centralizer_monodromyGroup,
    monodromyGroup_modularTriple, MonoidHom.coe_range,
    e.natCard_orbit_conjAct_eq_index_div_natCard_centralizer, Γ'.index_eq_of_equiv e]

/-- The number of subgroups in an index-{lean}`n` conjugacy class {lean}`ω` of
$`\operatorname{PSL}(2, \mathbb{Z})` equals {lean}`n` divided by the automorphism order of its
modular triple class. -/
theorem natCard_orbit_ofIndex_eq_div_automorphismOrder [NeZero n]
    (ω : MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) n)) :
    Nat.card (MulAction.orbitRel.Quotient.orbit ω) =
      n / (modularConnectedIsoClassEquiv ω).val.automorphismOrder :=
  Quotient.inductionOn ω fun Γ' ↦ by
    let e := Γ'.val.quotientEquivFin (Subgroup.mem_ofIndex.mp Γ'.property)
    rw [MulAction.orbitRel.Quotient.orbit_mk, Nat.card_congr (Subgroup.orbitOfIndexEquiv Γ'),
      natCard_orbit_conjAct_eq_div_automorphismGroup Γ'.val e,
      coe_modularConnectedIsoClassEquiv_mk Γ' e, ConnectedIsoClass.automorphismOrder_mk,
      coe_modularConnectedTriple]

/-- *Finiteness at fixed index.* For every $`n \ne 0`, $`\operatorname{PSL}(2, \mathbb{Z})` has only
finitely many subgroups of index {lean}`n`. -/
instance finite_ofIndex (n : ℕ) [NeZero n] : Finite (Subgroup.ofIndex PSL(2, ℤ) n) :=
  Finite.of_equiv (Subgroup.ofIndex (TriangleGroup 3 2 0) n) (modularEquiv.ofIndexEquiv n)

/-- Unbundled form of {name}`finite_ofIndex`: {lean}`{Γ' : Subgroup PSL(2, ℤ) // Γ'.index = n}` is
finite for $`n \ne 0`. -/
instance finite_subgroups_of_index (n : ℕ) [NeZero n] :
    Finite {Γ' : Subgroup PSL(2, ℤ) // Γ'.index = n} :=
  Finite.of_equiv (Subgroup.ofIndex PSL(2, ℤ) n)
    (Equiv.subtypeEquivRight fun _ ↦ Subgroup.mem_ofIndex)

/-- For every $`n \ne 0`, $`\operatorname{PSL}(2, \mathbb{Z})` has only finitely many conjugacy
classes of subgroups of index {lean}`n`. -/
theorem finite_orbitRel_quotient_ofIndex (n : ℕ) [NeZero n] :
    Finite (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) n)) :=
  Quotient.finite _

/-- At $`n = 0` (infinite index), $`\operatorname{PSL}(2, \mathbb{Z})` has infinitely many conjugacy
classes of subgroups, witnessed by the parabolic subgroups $`\langle T^{m + 1}\rangle`. Thus
$`\operatorname{NeZero}(n)` in {name}`finite_ofIndex`, {name}`finite_subgroups_of_index`, and
{name}`finite_orbitRel_quotient_ofIndex` is sharp. -/
theorem infinite_orbitRel_quotient_ofIndex_zero :
    Infinite (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 0)) := by
  refine Infinite.of_injective
    (fun m : ℕ ↦ (Quotient.mk''
      ⟨Subgroup.zpowers ((T : PSL(2, ℤ)) ^ (m + 1)),
        Subgroup.mem_ofIndex.mpr <| by
          rw [← zpow_natCast]
          exact index_zpowers_coe_T_zpow (m + 1 : ℕ)⟩ :
      MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 0)))
    fun i j hij ↦ ?_
  obtain ⟨g, hg⟩ := Quotient.exact' hij
  have hg' : g • Subgroup.zpowers ((T : PSL(2, ℤ)) ^ ((j + 1 : ℕ) : ℤ)) =
      Subgroup.zpowers ((T : PSL(2, ℤ)) ^ ((i + 1 : ℕ) : ℤ)) := by
    rw [zpow_natCast, zpow_natCast]
    exact congrArg Subtype.val hg
  have hg'' : g⁻¹ • Subgroup.zpowers ((T : PSL(2, ℤ)) ^ ((i + 1 : ℕ) : ℤ)) =
      Subgroup.zpowers ((T : PSL(2, ℤ)) ^ ((j + 1 : ℕ) : ℤ)) := by
    rw [← hg', inv_smul_smul]
  exact Nat.succ_injective <| Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp (dvd_of_conj_zpowers_coe_T_zpow_le hg'.le))
    (Int.natCast_dvd_natCast.mp (dvd_of_conj_zpowers_coe_T_zpow_le hg''.le))

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has infinitely many infinite-index
($`\operatorname{index} = 0`) subgroups.
-/
theorem infinite_ofIndex_zero : Infinite (Subgroup.ofIndex PSL(2, ℤ) 0) :=
  have := infinite_orbitRel_quotient_ofIndex_zero
  Infinite.of_surjective
    (Quotient.mk'' : Subgroup.ofIndex PSL(2, ℤ) 0 →
      MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 0))
    fun q ↦ Quotient.inductionOn q fun H ↦ ⟨H, rfl⟩

/-! ### Computable conjugacy-class and subgroup counts -/

/-- For every $`n : \mathbb{N}` (including $`n = 0`), {name}`Nat.card` of the conjugacy classes of
index-{lean}`n` subgroups of $`\operatorname{PSL}(2, \mathbb{Z})` equals
$`\#\operatorname{connectedIsoClassesWithDividingOrders}(n, 3, 2, 0)`. -/
theorem natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) n)) =
      (connectedIsoClassesWithDividingOrders n 3 2 0).card := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := infinite_orbitRel_quotient_ofIndex_zero
    rw [Nat.card_eq_zero_of_infinite, connectedIsoClassesWithDividingOrders_zero,
      Finset.card_empty]
  · have : NeZero n := ⟨hn⟩
    exact (Nat.card_congr (modularEquiv.symm.orbitRelQuotientOfIndexEquiv n)).trans
      (TriangleGroup.natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders
        3 2 0 n)

/-- *Index-{lean}`n` subgroup count for $`\operatorname{PSL}(2, \mathbb{Z})`.* For every
$`n : \mathbb{N}` (including $`n = 0`, where both sides equal $`0`), {name}`Nat.card` of the
index-{lean}`n` subgroups of $`\operatorname{PSL}(2, \mathbb{Z})` is
{lean}`∑ C ∈ connectedIsoClassesWithDividingOrders n 3 2 0, n / C.automorphismOrder`. -/
theorem natCard_ofIndex_eq_sum_div_automorphismOrder (n : ℕ) :
    Nat.card (Subgroup.ofIndex PSL(2, ℤ) n) =
      ∑ C ∈ connectedIsoClassesWithDividingOrders n 3 2 0, n / C.automorphismOrder := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := infinite_ofIndex_zero
    rw [Nat.card_eq_zero_of_infinite, connectedIsoClassesWithDividingOrders_zero, Finset.sum_empty]
  · have : NeZero n := ⟨hn⟩
    exact (Nat.card_congr (modularEquiv.symm.ofIndexEquiv n)).trans
      (TriangleGroup.natCard_ofIndex_eq_sum_div_automorphismOrder 3 2 0 n)

/-- Unbundled form of {name}`natCard_ofIndex_eq_sum_div_automorphismOrder` on
{lean}`{Γ' : Subgroup PSL(2, ℤ) // Γ'.index = n}` for every $`n : \mathbb{N}`. -/
theorem natCard_subgroups_of_index_eq_sum_div_automorphismOrder (n : ℕ) :
    Nat.card {Γ' : Subgroup PSL(2, ℤ) // Γ'.index = n} =
      ∑ C ∈ connectedIsoClassesWithDividingOrders n 3 2 0, n / C.automorphismOrder :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subgroup.mem_ofIndex.symm)).trans
    (natCard_ofIndex_eq_sum_div_automorphismOrder n)

/-- The two connected modular triple classes in degree $`3` are the regular cyclic class
{lean}`PermutationTriple.cyclicTriple 3` (the unique normal index-$`3` subgroup, of monodromy order
$`3`) and {name}`PermutationTriple.s3Triple` (the three conjugate subgroups in the $`\Gamma_0(2)`
class, of monodromy order $`6`). -/
theorem connectedIsoClassesWithDividingOrders_three :
    connectedIsoClassesWithDividingOrders 3 3 2 0 =
      {ConnectedIsoClass.mk ⟨cyclicTriple 3, isConnected_cyclicTriple_iff.mpr (by decide)⟩,
        ConnectedIsoClass.mk ⟨s3Triple, isConnected_s3Triple⟩} := by
  decide +kernel

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`1` conjugacy class of subgroups of index $`1`. -/
theorem natCard_conjClasses_index_one :
    Nat.card (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 1)) =
      1 := by
  rw [natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders 1]
  decide

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`1` conjugacy class of subgroups of index $`2`. -/
theorem natCard_conjClasses_index_two :
    Nat.card (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 2)) =
      1 := by
  rw [natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders 2]
  decide

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`2` conjugacy classes of subgroups of index $`3`. -/
theorem natCard_conjClasses_index_three :
    Nat.card (MulAction.orbitRel.Quotient (ConjAct PSL(2, ℤ)) (Subgroup.ofIndex PSL(2, ℤ) 3)) =
      2 := by
  rw [natCard_orbitRel_quotient_ofIndex_eq_card_connectedIsoClassesWithDividingOrders 3,
    connectedIsoClassesWithDividingOrders_three]
  decide

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`1` subgroup of index $`1`. -/
theorem natCard_subgroups_index_one : Nat.card (Subgroup.ofIndex PSL(2, ℤ) 1) = 1 := by
  rw [natCard_ofIndex_eq_sum_div_automorphismOrder 1]
  simp only [← ConnectedIsoClass.computedAutomorphismOrder_eq]
  decide

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`1` subgroup of index $`2` (the unique index-$`2`
subgroup is normal). -/
theorem natCard_subgroups_index_two : Nat.card (Subgroup.ofIndex PSL(2, ℤ) 2) = 1 := by
  rw [natCard_ofIndex_eq_sum_div_automorphismOrder 2]
  simp only [← ConnectedIsoClass.computedAutomorphismOrder_eq]
  decide

/-- $`\operatorname{PSL}(2, \mathbb{Z})` has $`4` subgroups of index $`3`: one normal subgroup of
automorphism order $`3` and three conjugate subgroups of automorphism order $`1`. -/
theorem natCard_subgroups_index_three : Nat.card (Subgroup.ofIndex PSL(2, ℤ) 3) = 4 := by
  rw [natCard_ofIndex_eq_sum_div_automorphismOrder 3]
  simp only [← ConnectedIsoClass.computedAutomorphismOrder_eq]
  decide +kernel

end TauCeti.ModularGroup
