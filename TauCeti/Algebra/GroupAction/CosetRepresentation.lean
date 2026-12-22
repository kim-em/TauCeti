/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.GroupAction.PermutationRepresentation
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.GroupTheory.Index.Map
public import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.QuotientGroup.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutation representations on coset spaces

For a subgroup $`H` of a group $`G` and an enumeration $`e : G / H \simeq \beta` of its left cosets,
the homomorphism {name}`Equiv.permutationRepresentation` $`e` from $`G` to {name}`Equiv.Perm`
$`\beta` is the permutation representation of $`G` on $`G / H` read through $`e`. This file proves
the classification and symmetry theorems for such coset representations, without assuming $`H`
normal or of finite index:

* *Conjugacy (abstract Millington criterion).* Right multiplication by $`g^{-1}` gives a left
  $`G`-equivariant bijection $`G / H_1 \simeq G / H_2` when $`g H_1 g^{-1} = H_2`
  ({forward}`Subgroup.quotientEquivOfConjAct`), so two coset representations are conjugate in
  {forward_lean}`Equiv.Perm β` iff the subgroups are conjugate
  ({forward}`Equiv.exists_conj_permutationRepresentation_quotient_iff`), and pointed-conjugate iff
  $`H_1 = H_2` ({forward}`Equiv.exists_conj_permutationRepresentation_quotient_apply_eq_iff`).
* *Transport along homomorphisms and right cosets.* Pointwise action preserves index
  ({name}`Subgroup.index_smul` in {module}`TauCeti.GroupTheory.Index.Map`), giving the
  {forward_lean}`ConjAct G`-subaction {forward}`Subgroup.ofIndex` (with orbit identification
  {forward}`Subgroup.orbitOfIndexEquiv`, and equality of orbits as conjugacy,
  {forward}`Subgroup.ofIndex_mk_eq_mk_iff`) transported across $`\varphi : G \simeq_{*} G'` by
  {forward}`MulEquiv.ofIndexEquiv`, {forward}`MulEquiv.ofIndexEquiv_conjAct_smul`, and
  {forward}`MulEquiv.orbitRelQuotientOfIndexEquiv`; see also
  {forward}`Equiv.permutationRepresentation_congrComapOfSurjectiveMk`,
  {forward}`Equiv.permutationRepresentation_congrOfMapEq`, {forward}`Subgroup.rightCosetPerm`,
  {forward}`Equiv.permCongr_rightCosetPerm`, and {forward}`Subgroup.quotientEquivOp`. Right
  multiplication makes the right coset space a $`G^{mop}`-set
  ({forward}`Subgroup.instMulActionOpQuotientRightRel`, with
  {forward}`Subgroup.op_smul_quotientRightRel_mk`).
* *Normal core, centralizer, and conjugate count.* The kernel of the coset representation is
  {name}`Subgroup.normalCore` of $`H`, so its image is $`G / \operatorname{normalCore}(H)`, of order
  $`[G : \operatorname{normalCore}(H)]` ({forward}`Equiv.ker_permutationRepresentation_quotient`,
  {forward}`Equiv.rangePermutationRepresentationQuotientMulEquiv`,
  {forward}`Equiv.natCard_range_permutationRepresentation_quotient`); its centralizer in
  {forward_lean}`Equiv.Perm β` is canonically the opposite group of
  {name}`Subgroup.normalizerQuotient` of $`H`
  ({forward}`Subgroup.centralizerToPermHomQuotientMulEquiv`,
  {forward}`Equiv.centralizerPermutationRepresentationQuotientMulEquiv`) of order $`[N_G(H) : H]`,
  and the number of conjugates of $`H` times that centralizer order equals {name}`Subgroup.index` of
  $`H` ({forward}`Equiv.natCard_orbit_conjAct_mul_natCard_centralizer_permutationRepresentation`,
  {forward}`Equiv.natCard_orbit_conjAct_eq_index_div_natCard_centralizer`).

* *Transitive actions.* Every transitive action is a coset representation: the representation
  on the cosets of a point stabilizer, read through {name}`TauCeti.quotientStabilizerEquiv`, is the
  action ({forward}`TauCeti.permutationRepresentation_quotientStabilizerEquiv`).

## References

* M. H. Millington, _Subgroups of the classical modular group_, J. London Math. Soc. (2) 1 (1969),
  351–357.
* J. S. Milne, _Group Theory_, Chapter 1 (transitive $`G`-sets, coset spaces, and
  $`G`-automorphisms).
-/

open scoped Pointwise

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-! ### The fiber of index-$`n` subgroups -/

/-- The subgroups of {lean}`G` of index {lean}`n`, as a {lean}`ConjAct G`-invariant sub-action of
{lean}`Subgroup G`. With {name}`Subgroup.index`'s convention, $`n = 0` denotes infinite-index
subgroups. -/
def ofIndex (G : Type*) [Group G] (n : ℕ) : SubMulAction (ConjAct G) (Subgroup G) where
  carrier := {H | H.index = n}
  smul_mem' g H hH := (index_smul g H).trans hH

/-- A subgroup belongs to {lean}`Subgroup.ofIndex G n` if and only if its index is {lean}`n`. -/
@[simp] theorem mem_ofIndex {n : ℕ} {H : Subgroup G} : H ∈ ofIndex G n ↔ H.index = n := Iff.rfl

/-- Since conjugation preserves subgroup index, the {lean}`ConjAct G`-orbit of {lean}`H` inside
{lean}`Subgroup.ofIndex G n` bijects with its conjugacy orbit in {lean}`Subgroup G`. -/
def orbitOfIndexEquiv {n : ℕ} (H : ofIndex G n) :
    MulAction.orbit (ConjAct G) H ≃ MulAction.orbit (ConjAct G) H.val where
  toFun K := ⟨K.val.val, by
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp K.property
    exact MulAction.mem_orbit_iff.mpr ⟨c, congrArg Subtype.val hc⟩⟩
  invFun K := ⟨⟨K.val, by
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp K.property
    exact mem_ofIndex.mpr (hc ▸ (index_smul c H.val).trans (mem_ofIndex.mp H.property))⟩, by
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp K.property
    exact MulAction.mem_orbit_iff.mpr ⟨c, Subtype.ext hc⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two subgroups of index {lean}`n` lie in the same orbit of the conjugation action exactly when
one is the image of the other under conjugation by an element of {lean}`G`. -/
theorem ofIndex_mk_eq_mk_iff {n : ℕ} {H K : ofIndex G n} :
    (Quotient.mk'' H : MulAction.orbitRel.Quotient (ConjAct G) (ofIndex G n)) = Quotient.mk'' K ↔
      ∃ g : G, H.val.map (MulAut.conj g).toMonoidHom = K.val := by
  rw [eq_comm, Quotient.eq'', MulAction.orbitRel_apply, SubMulAction.mem_orbit_subMul_iff,
    TauCeti.mem_orbit_conjAct_iff]
  simp only [MulEquiv.toMonoidHom_eq_coe]

/-! ### Equivariant coset bijections for conjugate subgroups -/

/-- Right multiplication by $`g^{-1}` on left cosets, carrying $`G / H_1` onto $`G / H_2` when
$`g H_1 g^{-1} = H_2`. Unlike conjugation of representatives, right multiplication commutes with the
left translation action of {lean}`G` ({forward}`Subgroup.quotientEquivOfConjAct_smul`). -/
def quotientEquivOfConjAct {H₁ H₂ : Subgroup G} {g : G}
    (h : ConjAct.toConjAct g • H₁ = H₂) : G ⧸ H₁ ≃ G ⧸ H₂ :=
  Quotient.congr (Equiv.mulRight g⁻¹) fun a b ↦ by
    simp only [QuotientGroup.leftRel_apply, Equiv.coe_mulRight, mul_inv_rev, inv_inv, ← h,
      mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul]
    exact iff_of_eq (congrArg (· ∈ H₁) (by group))

/-- {name}`Subgroup.quotientEquivOfConjAct` sends the left coset $`x H_1` to
$`(x \cdot g^{-1})(H_2)`. -/
@[simp] theorem quotientEquivOfConjAct_mk {H₁ H₂ : Subgroup G} {g : G}
    (h : ConjAct.toConjAct g • H₁ = H₂) (x : G) :
    quotientEquivOfConjAct h (x : G ⧸ H₁) = ((x * g⁻¹ : G) : G ⧸ H₂) := (rfl)

/-- The inverse of {name}`Subgroup.quotientEquivOfConjAct` sends $`x H_2` to $`(x \cdot g)(H_1)`. -/
@[simp] theorem quotientEquivOfConjAct_symm_mk {H₁ H₂ : Subgroup G} {g : G}
    (h : ConjAct.toConjAct g • H₁ = H₂) (x : G) :
    (quotientEquivOfConjAct h).symm (x : G ⧸ H₂) = ((x * g : G) : G ⧸ H₁) :=
  (quotientEquivOfConjAct h).injective <| by
    rw [Equiv.apply_symm_apply, quotientEquivOfConjAct_mk, mul_inv_cancel_right]

/-- {name}`Subgroup.quotientEquivOfConjAct` is equivariant for left translation by {lean}`G`. -/
theorem quotientEquivOfConjAct_smul {H₁ H₂ : Subgroup G} {g : G}
    (h : ConjAct.toConjAct g • H₁ = H₂) (k : G) (q : G ⧸ H₁) :
    quotientEquivOfConjAct h (k • q) = k • quotientEquivOfConjAct h q :=
  QuotientGroup.induction_on q fun x ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientEquivOfConjAct_mk,
      quotientEquivOfConjAct_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]

/-! ### Right multiplication on right cosets -/

/-- The permutation of the right coset space {lean}`Quotient (QuotientGroup.rightRel H)` induced by
right multiplication by {lean}`g`: the right coset $`H x` goes to $`H(x \cdot g)`. -/
def rightCosetPerm (H : Subgroup G) (g : G) : Equiv.Perm (Quotient (QuotientGroup.rightRel H)) :=
  Quotient.congr (Equiv.mulRight g) fun a b ↦ by
    simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left]

/-- {lean}`H.rightCosetPerm g` sends the right coset $`H x` to $`H(x \cdot g)`. -/
@[simp] theorem rightCosetPerm_mk (H : Subgroup G) (g x : G) :
    H.rightCosetPerm g (Quotient.mk'' x) = Quotient.mk'' (x * g) := (rfl)

/-- Right multiplication by $`1` induces the identity permutation on right cosets. -/
@[simp] theorem rightCosetPerm_one (H : Subgroup G) : H.rightCosetPerm 1 = 1 :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp

/-- Right multiplication on right cosets reverses multiplication order: applying {lean}`g₂` on the
right and then {lean}`g₁` on the right is right multiplication by $`g_2 \cdot g_1`. -/
theorem rightCosetPerm_mul (H : Subgroup G) (g₁ g₂ : G) :
    H.rightCosetPerm (g₂ * g₁) = H.rightCosetPerm g₁ * H.rightCosetPerm g₂ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp [mul_assoc]

/-- Right multiplication by a power gives the corresponding power of the coset permutation. -/
@[simp] theorem rightCosetPerm_pow (H : Subgroup G) (g : G) (n : ℕ) :
    H.rightCosetPerm (g ^ n) = H.rightCosetPerm g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', rightCosetPerm_mul, ih, pow_succ]

/-- The action on a right coset can be calculated using its chosen representative. -/
theorem rightCosetPerm_out (H : Subgroup G) (g : G)
    (q : Quotient (QuotientGroup.rightRel H)) :
    H.rightCosetPerm g q = Quotient.mk'' (q.out * g) :=
  (congrArg (H.rightCosetPerm g) (Quotient.out_eq' q).symm).trans
    (H.rightCosetPerm_mk g q.out)

/-- Right multiplication by $`g^{-1}` induces the inverse permutation on right cosets. -/
@[simp] theorem rightCosetPerm_inv (H : Subgroup G) (g : G) :
    H.rightCosetPerm g⁻¹ = (H.rightCosetPerm g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rightCosetPerm_mul, mul_inv_cancel, rightCosetPerm_one])

/-- The right action of {lean}`G` on the right coset space
{lean}`Quotient (QuotientGroup.rightRel H)`, written as a left action of the opposite group:
$`\operatorname{op} g` sends the right coset $`H x` to $`H(x \cdot g)`. -/
instance instMulActionOpQuotientRightRel (H : Subgroup G) :
    MulAction Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) where
  smul g q := H.rightCosetPerm g.unop q
  one_smul q := DFunLike.congr_fun H.rightCosetPerm_one q
  mul_smul g₁ g₂ q := DFunLike.congr_fun (H.rightCosetPerm_mul g₁.unop g₂.unop) q

/-- The right action of {lean}`G` on right cosets is right multiplication by the coset permutation.
-/
theorem op_smul_eq_rightCosetPerm (H : Subgroup G) (g : G)
    (q : Quotient (QuotientGroup.rightRel H)) : MulOpposite.op g • q = H.rightCosetPerm g q :=
  (rfl)

/-- The right action of {lean}`G` on right cosets sends $`H x` to $`H(x \cdot g)`. -/
@[simp] theorem op_smul_quotientRightRel_mk (H : Subgroup G) (g x : G) :
    MulOpposite.op g • (Quotient.mk'' x : Quotient (QuotientGroup.rightRel H)) =
      Quotient.mk'' (x * g) :=
  (rfl)

/-- Under {lean}`QuotientGroup.quotientRightRelEquivQuotientLeftRel H` ($`H x \mapsto x^{-1} H`),
right multiplication by {lean}`g` on right cosets corresponds to left translation by $`g^{-1}` on
left cosets. -/
theorem quotientRightRelEquivQuotientLeftRel_rightCosetPerm (H : Subgroup G) (g : G)
    (q : Quotient (QuotientGroup.rightRel H)) :
    QuotientGroup.quotientRightRelEquivQuotientLeftRel H (H.rightCosetPerm g q) =
      g⁻¹ • QuotientGroup.quotientRightRelEquivQuotientLeftRel H q :=
  Quotient.inductionOn q fun x ↦ by
    rw [rightCosetPerm_mk, QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk,
      QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk, mul_inv_rev,
      MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Inversion viewed as an isomorphism {lean}`MulEquiv.inv' G : G ≃* Gᵐᵒᵖ` maps {lean}`H` onto
{lean}`H.op`. -/
theorem map_inv'_eq_op (H : Subgroup G) :
    H.map (MulEquiv.inv' G : G →* Gᵐᵒᵖ) = H.op := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  simp [-MulOpposite.op_inv, inv_eq_iff_eq_inv]

/-- The bijection $`g H \mapsto H g^{-1}` between left cosets $`G / H` and right cosets
{lean}`Gᵐᵒᵖ ⧸ H.op`, obtained by transporting {lean}`H` along {lean}`MulEquiv.inv' G : G ≃* Gᵐᵒᵖ`.
-/
def quotientEquivOp (H : Subgroup G) : G ⧸ H ≃ Gᵐᵒᵖ ⧸ H.op :=
  TauCeti.QuotientGroup.congrOfMapEq (MulEquiv.inv' G) H.map_inv'_eq_op

/-- {name}`Subgroup.quotientEquivOp` maps the left coset $`g H` to
$`\operatorname{op}(g^{-1}) \cdot \operatorname{op}(H)`. -/
@[simp] theorem quotientEquivOp_mk (H : Subgroup G) (g : G) :
    H.quotientEquivOp (g : G ⧸ H) = (MulOpposite.op g⁻¹ : Gᵐᵒᵖ ⧸ H.op) :=
  TauCeti.QuotientGroup.congrOfMapEq_mk (MulEquiv.inv' G) H.map_inv'_eq_op g

/-! ### Centralizer of left translation on $`G / H` -/

private theorem toPermHom_normalizer_op_mem_centralizer (H : Subgroup G)
    (u : (normalizer (H : Set G)).op) :
    MulAction.toPermHom (normalizer (H : Set G)).op (G ⧸ H) u ∈
      centralizer (Set.range (MulAction.toPermHom G (G ⧸ H))) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨g, rfl⟩
  exact Equiv.ext fun q ↦ QuotientGroup.induction_on q fun x ↦ by
    simp [Equiv.Perm.mul_apply, MulAction.Quotient.smul_mk, Subgroup.smul_def,
      MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_assoc]

/-- The homomorphism from $`N_G(H)` to $`C_{\operatorname{Perm}(G / H)}(G)^{mop}` sending $`n` to
right multiplication by $`n` on left cosets via Mathlib's {lean}`(normalizer (H : Set G)).op`
quotient action. -/
private def normalizerToCentralizerOp (H : Subgroup G) :
    normalizer (H : Set G) →* (centralizer (Set.range (MulAction.toPermHom G (G ⧸ H))))ᵐᵒᵖ :=
  (((MulAction.toPermHom (normalizer (H : Set G)).op (G ⧸ H)).codRestrict _
    (toPermHom_normalizer_op_mem_centralizer H)).op).comp
    (normalizer (H : Set G)).mulEquivOpMop.toMonoidHom

private theorem coe_unop_normalizerToCentralizerOp_apply (H : Subgroup G)
    (n : normalizer (H : Set G)) (x : G) :
    (((normalizerToCentralizerOp H n).unop : Equiv.Perm (G ⧸ H)) (x : G ⧸ H)) =
      ((x * (n : G) : G) : G ⧸ H) := by
  simp [normalizerToCentralizerOp, MonoidHom.op, Subgroup.smul_def,
    MulOpposite.smul_eq_mul_unop]

private theorem normalizerToCentralizerOp_eq_one_iff (H : Subgroup G)
    (n : normalizer (H : Set G)) :
    normalizerToCentralizerOp H n = 1 ↔ (n : G) ∈ H := by
  rw [← MulOpposite.unop_inj, MulOpposite.unop_one, Subtype.ext_iff, OneMemClass.coe_one]
  refine ⟨fun h ↦ ?_, fun hn ↦ Equiv.ext fun q ↦ QuotientGroup.induction_on q fun x ↦ ?_⟩
  · have h1 := Equiv.congr_fun h ((1 : G) : G ⧸ H)
    rw [coe_unop_normalizerToCentralizerOp_apply, one_mul, Equiv.Perm.one_apply, QuotientGroup.eq,
      mul_one] at h1
    exact inv_mem_iff.mp h1
  · rw [coe_unop_normalizerToCentralizerOp_apply, Equiv.Perm.one_apply, QuotientGroup.eq]
    simpa [mul_assoc] using hn

private noncomputable def normalizerQuotientEquivCentralizerOp (H : Subgroup G) :
    H.normalizerQuotient ≃* (centralizer (Set.range (MulAction.toPermHom G (G ⧸ H))))ᵐᵒᵖ := by
  let ψ := H.normalizerQuotientLift (normalizerToCentralizerOp H) fun g hg ↦
    (normalizerToCentralizerOp_eq_one_iff H g).mpr hg
  refine MulEquiv.ofBijective ψ
    ⟨(H.normalizerQuotientLift_injective_iff _ _).mpr (normalizerToCentralizerOp_eq_one_iff H),
      fun y ↦ ?_⟩
  let τ := y.unop
  have hcomm (g : G) (q : G ⧸ H) : (τ : Equiv.Perm (G ⧸ H)) (g • q) =
      g • (τ : Equiv.Perm (G ⧸ H)) q :=
    (Equiv.congr_fun ((mem_centralizer_iff.mp τ.property) _ ⟨g, rfl⟩) q).symm
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective ((τ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H))
  have hτx (x : G) : (τ : Equiv.Perm (G ⧸ H)) (x : G ⧸ H) = ((x * n : G) : G ⧸ H) := by
    have hx : (x : G ⧸ H) = x • ((1 : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    rw [hx, hcomm, ← hn, MulAction.Quotient.smul_mk, smul_eq_mul]
  have hn_mem : n ∈ normalizer (H : Set G) := by
    rw [← inv_mem_iff, mem_normalizer_iff]
    intro h
    have hh : h ∈ H ↔ ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
    rw [hh, ← (τ : Equiv.Perm (G ⧸ H)).injective.eq_iff, hτx h, hτx 1, one_mul, eq_comm,
      QuotientGroup.eq]
    simp [mul_assoc]
  refine ⟨H.normalizerQuotientMk ⟨n, hn_mem⟩, ?_⟩
  rw [normalizerQuotientLift_mk, ← MulOpposite.unop_inj]
  exact Subtype.ext <| Equiv.ext fun q ↦ QuotientGroup.induction_on q fun x ↦
    (coe_unop_normalizerToCentralizerOp_apply H ⟨n, hn_mem⟩ x).trans (hτx x).symm

private theorem normalizerQuotientEquivCentralizerOp_mk (H : Subgroup G)
    (n : normalizer (H : Set G)) :
    normalizerQuotientEquivCentralizerOp H n = normalizerToCentralizerOp H n := by
  rw [← H.normalizerQuotientMk_apply]
  exact normalizerQuotientLift_mk H (normalizerToCentralizerOp H)
    (fun g hg ↦ (normalizerToCentralizerOp_eq_one_iff H g).mpr hg) n

/-- *The {lean}`G`-automorphism group of $`G / H` is $`(N_G(H) / H)^{mop}`.* Every permutation of
$`G / H` centralizing left translation by {lean}`G` is right multiplication by a normalizer coset,
and right multiplications compose in the opposite order. -/
noncomputable def centralizerToPermHomQuotientMulEquiv (H : Subgroup G) :
    centralizer (Set.range (MulAction.toPermHom G (G ⧸ H))) ≃* (H.normalizerQuotient)ᵐᵒᵖ :=
  (MulEquiv.opOp _).trans (MulEquiv.op (normalizerQuotientEquivCentralizerOp H).symm)

/-- The inverse of {name}`Subgroup.centralizerToPermHomQuotientMulEquiv` sends the opposite of a
normalizer coset $`n H` to right multiplication $`x H \mapsto (x \cdot n) H`. -/
@[simp] theorem coe_centralizerToPermHomQuotientMulEquiv_symm_apply (H : Subgroup G)
    (n : normalizer (H : Set G)) (x : G) :
    (((H.centralizerToPermHomQuotientMulEquiv.symm
      (MulOpposite.op (n : H.normalizerQuotient)) : _) : Equiv.Perm (G ⧸ H)) (x : G ⧸ H)) =
        ((x * (n : G) : G) : G ⧸ H) := by
  rw [centralizerToPermHomQuotientMulEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.op_apply_symm_apply, Function.comp_apply, Function.comp_apply, MulOpposite.unop_op,
    MulEquiv.symm_symm, MulEquiv.opOp_symm_apply, MulOpposite.unop_op,
    normalizerQuotientEquivCentralizerOp_mk, coe_unop_normalizerToCentralizerOp_apply]

end Subgroup

namespace MulEquiv

variable {G G' : Type*} [Group G] [Group G']

/-- A group isomorphism identifies the subgroups of index {lean}`n` of {lean}`G` and {lean}`G'`. -/
def ofIndexEquiv (φ : G ≃* G') (n : ℕ) : Subgroup.ofIndex G n ≃ Subgroup.ofIndex G' n :=
  φ.mapSubgroup.subtypeEquiv fun H ↦ by simp [H.index_map_equiv φ]

/-- {lean}`φ.ofIndexEquiv` acts on subgroups as {lean}`Subgroup.map (φ : G →* G')`. -/
@[simp] theorem coe_ofIndexEquiv_apply (φ : G ≃* G') (n : ℕ) (H : Subgroup.ofIndex G n) :
    (φ.ofIndexEquiv n H : Subgroup G') = H.val.map (φ : G →* G') := (rfl)

/-- {lean}`(φ.ofIndexEquiv n).symm` acts on subgroups as {lean}`Subgroup.comap (φ : G →* G')`. -/
@[simp] theorem coe_ofIndexEquiv_symm_apply (φ : G ≃* G') (n : ℕ) (H : Subgroup.ofIndex G' n) :
    ((φ.ofIndexEquiv n).symm H : Subgroup G) = H.val.comap (φ : G →* G') :=
  (Subgroup.comap_equiv_eq_map_symm φ H.val).symm

/-- {lean}`φ.ofIndexEquiv` is equivariant with respect to subgroup conjugation. -/
@[simp] theorem ofIndexEquiv_conjAct_smul (φ : G ≃* G') (n : ℕ) (g : G)
    (H : Subgroup.ofIndex G n) :
    φ.ofIndexEquiv n (ConjAct.toConjAct g • H) = ConjAct.toConjAct (φ g) • φ.ofIndexEquiv n H :=
  Subtype.ext (Subgroup.map_map_conj H.val φ.toMonoidHom g)

/-- A group isomorphism identifies the conjugacy classes of subgroups of index {lean}`n` of
{lean}`G` and {lean}`G'`.
-/
def orbitRelQuotientOfIndexEquiv (φ : G ≃* G') (n : ℕ) :
    MulAction.orbitRel.Quotient (ConjAct G) (Subgroup.ofIndex G n) ≃
      MulAction.orbitRel.Quotient (ConjAct G') (Subgroup.ofIndex G' n) :=
  TauCeti.MulAction.orbitRelQuotientCongr (ConjAct.ofConjAct.trans (φ.trans ConjAct.toConjAct))
    (φ.ofIndexEquiv n) fun g H ↦ by
      simpa using φ.ofIndexEquiv_conjAct_smul n (ConjAct.ofConjAct g) H

/-- {lean}`φ.orbitRelQuotientOfIndexEquiv` maps the conjugacy class of {lean}`H` to that of
{lean}`φ.ofIndexEquiv n H`. -/
@[simp] theorem orbitRelQuotientOfIndexEquiv_mk (φ : G ≃* G') (n : ℕ) (H : Subgroup.ofIndex G n) :
    φ.orbitRelQuotientOfIndexEquiv n (Quotient.mk'' H) = Quotient.mk'' (φ.ofIndexEquiv n H) := by
  rw [orbitRelQuotientOfIndexEquiv, TauCeti.MulAction.orbitRelQuotientCongr_mk]

/-- {lean}`(φ.orbitRelQuotientOfIndexEquiv n).symm` maps the conjugacy class of {lean}`H` to that of
{lean}`φ.symm.ofIndexEquiv n H`. -/
@[simp] theorem orbitRelQuotientOfIndexEquiv_symm_mk (φ : G ≃* G') (n : ℕ)
    (H : Subgroup.ofIndex G' n) :
    (φ.orbitRelQuotientOfIndexEquiv n).symm (Quotient.mk'' H) =
      Quotient.mk'' (φ.symm.ofIndexEquiv n H) := by
  rw [orbitRelQuotientOfIndexEquiv, TauCeti.MulAction.orbitRelQuotientCongr_symm_mk]
  exact congrArg Quotient.mk'' <| Subtype.ext <|
    (φ.coe_ofIndexEquiv_symm_apply n H).trans (Subgroup.comap_equiv_eq_map_symm φ H.val)

end MulEquiv

namespace Equiv

variable {G G' β : Type*} [Group G] [Group G']

/-! ### Normal core, conjugacy, and transport of enumerated coset representations -/

/-- The kernel of the coset permutation representation of {lean}`H` read through
$`e : G / H \simeq \beta` is {lean}`H.normalCore`. -/
theorem ker_permutationRepresentation_quotient {H : Subgroup G} (e : G ⧸ H ≃ β) :
    (e.permutationRepresentation (G := G)).ker = H.normalCore := by
  rw [ker_permutationRepresentation, Subgroup.normalCore_eq_ker]

/-- By the first isomorphism theorem, the image of the coset permutation representation of {lean}`H`
is canonically isomorphic to {lean}`G ⧸ H.normalCore`. -/
noncomputable def rangePermutationRepresentationQuotientMulEquiv {H : Subgroup G} (e : G ⧸ H ≃ β) :
    (e.permutationRepresentation (G := G)).range ≃* G ⧸ H.normalCore :=
  (QuotientGroup.quotientKerEquivRange (e.permutationRepresentation (G := G))).symm.trans <|
    QuotientGroup.quotientMulEquivOfEq e.ker_permutationRepresentation_quotient

/-- The image of the coset permutation representation of {lean}`H` has order
$`[G : \operatorname{normalCore}(H)]`.
-/
theorem natCard_range_permutationRepresentation_quotient {H : Subgroup G} (e : G ⧸ H ≃ β) :
    Nat.card (e.permutationRepresentation (G := G)).range = H.normalCore.index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr e.rangePermutationRepresentationQuotientMulEquiv.toEquiv

/-- *Abstract Millington criterion.* For any two subgroups $`H_1, H_2` of {lean}`G` and bijections
$`e_1 : G / H_1 \simeq \beta` and $`e_2 : G / H_2 \simeq \beta`, the coset permutation
representations read through {lean}`e₁` and {lean}`e₂` are conjugate in {lean}`Equiv.Perm β` if and
only if {lean}`H₁` and {lean}`H₂` are conjugate in {lean}`G`. -/
theorem exists_conj_permutationRepresentation_quotient_iff {H₁ H₂ : Subgroup G}
    (e₁ : G ⧸ H₁ ≃ β) (e₂ : G ⧸ H₂ ≃ β) :
    (∃ τ : Perm β, (MulAut.conj τ).toMonoidHom.comp (e₁.permutationRepresentation (G := G)) =
      e₂.permutationRepresentation) ↔ ∃ g : ConjAct G, g • H₁ = H₂ := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (e₂.symm (τ (e₁ ((1 : G) : G ⧸ H₁))))
    have hstab : H₁ = ConjAct.toConjAct s • H₂ := by
      rw [← MulAction.stabilizer_quotient H₁,
        ← e₁.comap_stabilizer_permutationRepresentation ((1 : G) : G ⧸ H₁)]
      have hs' : τ (e₁ ((1 : G) : G ⧸ H₁)) = e₂ (s : G ⧸ H₂) := by rw [hs, apply_symm_apply]
      have hconj : MulAction.stabilizer (Perm β) (e₁ ((1 : G) : G ⧸ H₁)) =
          (MulAction.stabilizer (Perm β) (e₂ (s : G ⧸ H₂))).comap (MulAut.conj τ).toMonoidHom := by
        ext σ
        simp [MulAction.mem_stabilizer_iff, Perm.mul_apply, ← hs', τ.injective.eq_iff]
      rw [hconj, Subgroup.comap_comap, hτ, e₂.comap_stabilizer_permutationRepresentation,
        TauCeti.stabilizer_quotientGroup_mk]
      rfl
    exact ⟨(ConjAct.toConjAct s)⁻¹, by rw [hstab, inv_smul_smul]⟩
  · obtain ⟨c, rfl⟩ := ConjAct.toConjAct.surjective g
    let f := Subgroup.quotientEquivOfConjAct hg
    refine ⟨e₁.symm.trans (f.trans e₂), ?_⟩
    have hf : (f.trans e₂).permutationRepresentation (G := G) = e₂.permutationRepresentation :=
      (f.trans e₂).permutationRepresentation_eq_of_map_smul fun k q ↦ by
        rw [trans_apply, Subgroup.quotientEquivOfConjAct_smul, trans_apply,
          permutationRepresentation_apply, symm_apply_apply]
    ext k i
    have hc := e₁.permutationRepresentation_eq_conj (f.trans e₂) k
    rw [hf] at hc
    exact (Equiv.congr_fun hc i).symm

/-- *Pointed Millington criterion.* Two coset representations on {lean}`β` are conjugate by a
permutation carrying the base point {lean}`e₁ ⟦1⟧` to {lean}`e₂ ⟦1⟧` if and only if the subgroups
are equal. -/
theorem exists_conj_permutationRepresentation_quotient_apply_eq_iff {H₁ H₂ : Subgroup G}
    (e₁ : G ⧸ H₁ ≃ β) (e₂ : G ⧸ H₂ ≃ β) :
    (∃ τ : Perm β, τ (e₁ ((1 : G) : G ⧸ H₁)) = e₂ ((1 : G) : G ⧸ H₂) ∧
      (MulAut.conj τ).toMonoidHom.comp (e₁.permutationRepresentation (G := G)) =
        e₂.permutationRepresentation) ↔ H₁ = H₂ := by
  refine ⟨fun ⟨τ, hbase, hτ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← MulAction.stabilizer_quotient H₁, ← MulAction.stabilizer_quotient H₂,
      ← e₁.comap_stabilizer_permutationRepresentation ((1 : G) : G ⧸ H₁),
      ← e₂.comap_stabilizer_permutationRepresentation ((1 : G) : G ⧸ H₂)]
    have hconj : MulAction.stabilizer (Perm β) (e₁ ((1 : G) : G ⧸ H₁)) =
        (MulAction.stabilizer (Perm β) (e₂ ((1 : G) : G ⧸ H₂))).comap
          (MulAut.conj τ).toMonoidHom := by
      ext σ
      simp [MulAction.mem_stabilizer_iff, Perm.mul_apply, ← hbase, τ.injective.eq_iff]
    rw [hconj, Subgroup.comap_comap, hτ]
  · subst h
    refine ⟨e₁.symm.trans e₂, by simp, ?_⟩
    ext k i
    exact (Equiv.congr_fun (e₁.permutationRepresentation_eq_conj e₂ k) i).symm

/-- Pulling back a coset numbering along {lean}`ψ : G →* G'` meeting every left coset of {lean}`B`
precomposes the coset permutation representation with {lean}`ψ`. -/
@[simp] theorem permutationRepresentation_congrComapOfSurjectiveMk (ψ : G →* G') (B : Subgroup G')
    (hψ : Function.Surjective fun g : G ↦ (ψ g : G' ⧸ B)) (e : G' ⧸ B ≃ β) :
    ((TauCeti.QuotientGroup.congrComapOfSurjectiveMk ψ B hψ).trans e).permutationRepresentation =
      (e.permutationRepresentation (G := G')).comp ψ :=
  permutationRepresentation_eq_of_map_smul _ fun _ _ ↦ by simp [MonoidHom.comp_apply]

/-- Transporting a coset numbering along a group isomorphism {lean}`φ : G ≃* G'` carrying {lean}`A`
onto {lean}`B` precomposes the coset permutation representation with {lean}`φ`. -/
@[simp] theorem permutationRepresentation_congrOfMapEq (φ : G ≃* G') {A : Subgroup G}
    {B : Subgroup G'} (h : A.map (φ : G →* G') = B) (e : G' ⧸ B ≃ β) :
    ((TauCeti.QuotientGroup.congrOfMapEq φ h).trans e).permutationRepresentation (G := G) =
      (e.permutationRepresentation (G := G')).comp (φ : G →* G') :=
  permutationRepresentation_eq_of_map_smul _ fun _ _ ↦ by simp [MonoidHom.comp_apply]

/-- Under the left-to-right coset bijection {lean}`H.quotientEquivOp : G ⧸ H ≃ Gᵐᵒᵖ ⧸ H.op`
($`g H \mapsto H g^{-1}`), the left action of {lean}`g` on $`G / H` read through
{lean}`H.quotientEquivOp.trans e` is the inverse of the action of $`\operatorname{op} g` on
{lean}`Gᵐᵒᵖ ⧸ H.op` read through {lean}`e`. -/
@[simp] theorem permutationRepresentation_quotientEquivOp_trans_apply (H : Subgroup G)
    (e : Gᵐᵒᵖ ⧸ H.op ≃ β) (g : G) :
    (H.quotientEquivOp.trans e).permutationRepresentation g =
      (e.permutationRepresentation (MulOpposite.op g))⁻¹ := by
  rw [Subgroup.quotientEquivOp, permutationRepresentation_congrOfMapEq]
  simp [MulOpposite.op_inv]

/-- If {lean}`r : Quotient (QuotientGroup.rightRel H) ≃ β` numbers the right cosets of {lean}`H` and
$`e`, defined as {lean}`(QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm.trans r`, is the
induced numbering of left cosets via $`g H \mapsto H g^{-1}`, then right multiplication by {lean}`g`
on right cosets read through {lean}`r` equals the inverse of {name}`Equiv.permutationRepresentation`
$`e` evaluated at {lean}`g`. -/
theorem permCongr_rightCosetPerm {H : Subgroup G}
    (r : Quotient (QuotientGroup.rightRel H) ≃ β) (g : G) :
    r.permCongr (H.rightCosetPerm g) =
      (((QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm.trans
        r).permutationRepresentation g)⁻¹ := by
  rw [← map_inv]
  ext i
  obtain ⟨q, rfl⟩ := r.surjective i
  rw [permCongr_apply, symm_apply_apply, permutationRepresentation_apply, trans_apply,
    symm_trans_apply, symm_apply_apply, symm_symm,
    ← Subgroup.quotientRightRelEquivQuotientLeftRel_rightCosetPerm, symm_apply_apply]

/-- The centralizer in {lean}`Equiv.Perm β` of the image of the coset representation
{lean}`G →* Equiv.Perm β` read through $`e : G / H \simeq \beta` is canonically isomorphic to
{lean}`(H.normalizerQuotient)ᵐᵒᵖ`. -/
noncomputable def centralizerPermutationRepresentationQuotientMulEquiv {H : Subgroup G}
    (e : G ⧸ H ≃ β) :
    Subgroup.centralizer (Set.range (e.permutationRepresentation (G := G))) ≃*
      (H.normalizerQuotient)ᵐᵒᵖ :=
  (TauCeti.Subgroup.congrOfMapEq e.permCongrHom.symm <| by
    ext σ
    rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap]
    simp only [MulEquiv.symm_symm, MonoidHom.coe_ofClass, Subgroup.mem_centralizer_iff,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun g ↦ ?_
    have hg : e.permCongrHom (MulAction.toPermHom G (G ⧸ H) g) = e.permutationRepresentation g :=
      Equiv.ext fun i ↦ by simp [permCongrHom_coe, permCongr_apply]
    rw [← hg, ← map_mul, ← map_mul, e.permCongrHom.injective.eq_iff]).trans
    H.centralizerToPermHomQuotientMulEquiv

/-- The inverse of {name}`Equiv.centralizerPermutationRepresentationQuotientMulEquiv` sends the
opposite of a normalizer coset $`n H` to the conjugate by {lean}`e` of right multiplication
$`x H \mapsto (x \cdot n) H`. -/
@[simp] theorem coe_centralizerPermutationRepresentationQuotientMulEquiv_symm_apply
    {H : Subgroup G} (e : G ⧸ H ≃ β) (n : Subgroup.normalizer (H : Set G)) (x : G) :
    (((e.centralizerPermutationRepresentationQuotientMulEquiv.symm
      (MulOpposite.op (n : H.normalizerQuotient)) : _) : Perm β) (e (x : G ⧸ H))) =
        e ((x * (n : G) : G) : G ⧸ H) := by
  rw [centralizerPermutationRepresentationQuotientMulEquiv, MulEquiv.symm_trans_apply,
    TauCeti.Subgroup.coe_congrOfMapEq_symm_apply, MulEquiv.symm_symm, permCongrHom_coe,
    permCongr_apply, symm_apply_apply, Subgroup.coe_centralizerToPermHomQuotientMulEquiv_symm_apply]

/-- The order of the centralizer of a coset permutation representation of {lean}`H` is the relative
index $`[N_G(H) : H]`. No finiteness assumption is needed ({name}`Nat.card` is $`0` when infinite).
-/
theorem natCard_centralizer_permutationRepresentation_quotient {H : Subgroup G} (e : G ⧸ H ≃ β) :
    Nat.card (Subgroup.centralizer (Set.range (e.permutationRepresentation (G := G)))) =
      H.relIndex (Subgroup.normalizer (H : Set G)) := by
  rw [Nat.card_congr e.centralizerPermutationRepresentationQuotientMulEquiv.toEquiv,
    Nat.card_congr MulOpposite.opEquiv.symm]
  rfl

/-- *Orbit-automorphism product formula for a subgroup.* Multiplying the number of conjugates of
{lean}`H` in {lean}`G` by the order of the centralizer of its coset permutation representation gives
{lean}`H.index`. No finiteness assumption is needed ({name}`Nat.card` is $`0` when infinite). -/
theorem natCard_orbit_conjAct_mul_natCard_centralizer_permutationRepresentation {H : Subgroup G}
    (e : G ⧸ H ≃ β) :
    Nat.card (MulAction.orbit (ConjAct G) H) *
        Nat.card (Subgroup.centralizer (Set.range (e.permutationRepresentation (G := G)))) =
      H.index := by
  rw [e.natCard_centralizer_permutationRepresentation_quotient, Nat.card_coe_set_eq]
  exact H.ncard_orbit_mul_relIndex_normalizer

/-- When the coset space is finite, the number of conjugates of {lean}`H` in {lean}`G` is
{lean}`H.index` divided by the order of the centralizer of its coset permutation representation. -/
theorem natCard_orbit_conjAct_eq_index_div_natCard_centralizer [Finite β] {H : Subgroup G}
    (e : G ⧸ H ≃ β) :
    Nat.card (MulAction.orbit (ConjAct G) H) =
      H.index /
        Nat.card (Subgroup.centralizer (Set.range (e.permutationRepresentation (G := G)))) := by
  rw [← e.natCard_orbit_conjAct_mul_natCard_centralizer_permutationRepresentation,
    Nat.mul_div_cancel _ Nat.card_pos]

end Equiv

namespace TauCeti

/-- For a transitive action of {lean}`G` on {lean}`Ω` and a point {lean}`a`, the permutation
representation on the cosets of the stabilizer of {lean}`a`, read on {lean}`Ω` through
{name}`TauCeti.quotientStabilizerEquiv`, is the action itself. So the results of this file on coset
representations apply to every transitive action. -/
@[simp]
theorem permutationRepresentation_quotientStabilizerEquiv (G : Type*) {Ω : Type*} [Group G]
    [MulAction G Ω] [MulAction.IsPretransitive G Ω] (a : Ω) :
    (quotientStabilizerEquiv G a).permutationRepresentation = MulAction.toPermHom G Ω :=
  (quotientStabilizerEquiv G a).permutationRepresentation_eq_of_map_smul
    fun g q ↦ quotientStabilizerEquiv_smul G a g q

end TauCeti
