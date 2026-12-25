/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.Basic
public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDD
public import TauCeti.LowDimTopology.Bordered.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.GradedMonoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of type $`DD` structures

A type $`DD` structure over differential algebras $`(A, d_A)` and $`(B, d_B)` is a type $`D`
structure over $`A \otimes B` with the differential $`d_A \otimes 1 + 1 \otimes d_B`
({name}`TauCeti.TypeDDStructure`). Following Lipshitz, Ozsváth and Thurston, when $`A` is graded by
a group $`G_A` with a central element $`l_A` and $`B` by a group $`G_B` with a central element
$`l_B`, each differential shifting degrees by its central element, $`A \otimes B` is graded by
$`G_A \times_\lambda G_B`, the quotient of $`G_A \times G_B` identifying $`(l_A, 1)` with
$`(1, l_B)`. In that grading $`d_A \otimes 1 + 1 \otimes d_B` has the single central degree
$`(l_A, 1)`, so the graded type $`D` theory of
{module}`TauCeti.LowDimTopology.Bordered.Grading.Basic` applies to type $`DD` structures: a type
$`DD` structure is graded by a set $`U` with an action of $`G_A \times G_B`, and its structure map,
morphisms and box tensor products are graded as for any type $`D` structure, over the parts
$`\operatorname{tensorGradedPart}(Ag, Bg, l_A, l_B)` of $`A \otimes B` and with the central element
$`(l_A, 1)` ({name}`TauCeti.mul_mem_tensorGradedPart`,
{name}`TauCeti.ungradedTensorDifferential_mem_tensorGradedPart`, {name}`Set.center_prod`).

This file grades the *exterior tensor product* $`N \otimes N'` of a type $`D` structure $`N` over
$`A` and a type $`D` structure $`N'` over $`B` ({name}`TauCeti.TypeDStructure.tensorProduct`), with
coefficient matrix $`\delta \otimes 1 + 1 \otimes \delta'`. If $`N` is graded by a $`G_A`-set $`T`
with structure map of degree $`l_A` and $`N'` by a $`G_B`-set $`T'` with structure map of degree
$`l_B`, then $`N \otimes N'` is graded by any $`G_A \times G_B`-set $`U` receiving a map
$`\pi : T \to T' \to U` with $`\pi (g \cdot t) (h \cdot t') = (g, h) \cdot \pi t t'`, with structure
map of degree $`(l_A, 1)`
({forward}`TauCeti.TypeDStructure.tensorProductCoeff_mem_homogeneousMatrices`). The term
$`\delta \otimes 1` has degree $`(l_A, 1)` and the term $`1 \otimes \delta'` has degree $`(1, l_B)`;
these agree because the parts of $`A \otimes B` do not distinguish them
({name}`TauCeti.homogeneousMatrices_tensorGradedPart_mul_left_eq`). The grading set $`U` need not
identify $`(l_A, 1)` with $`(1, l_B)`: for the regular sets $`T = G_A` and $`T' = G_B`, the pairing
{forward_lean}`π = Prod.mk` into the regular set $`G_A \times G_B` qualifies. Kronecker products
$`F \otimes G` of homogeneous morphisms have the product degree
({name}`TauCeti.kroneckerTMul_mem_homogeneousMatrices`).

It also grades the *box tensor product* $`P \boxtimes N` of a type $`DA` bimodule $`{}^B P_A` with a
type $`DD` structure $`N` over $`A` and $`C` ({name}`TauCeti.TypeDAStructure.boxTensorTypeDD`),
which is the box tensor product of $`N`, as a type $`D` structure over $`A \otimes C`, with the
extension $`P \otimes [I_C]` of $`P` by the identity bimodule of $`C`
({name}`TauCeti.TypeDAStructure.rTensor`).

* *The extension $`P \otimes [I_C]`.* Let $`P` be graded by a set $`U` with a left action of $`G_B`
  and a right action of $`G_A`, with differentials of degree $`l`, where $`u \cdot l_A = l \cdot u`
  ({name}`TauCeti.TypeDAStructure.IsGraded`). Its operations on pure tensors are
  $`\delta^1(y \otimes w, a_1 \otimes c_1, \ldots, a_n \otimes c_n) = \sum \delta^1(y, a_1, \ldots, a_n) \otimes \iota_C(w) \cdot c_1 \cdots c_n \cdot \iota_C(w')`,
  so the $`C` factor has the product of the degrees of the $`c_i`. Hence $`P \otimes [I_C]` is
  graded, over the gradings of $`A \otimes C` and $`B \otimes C` by $`G_A \times G_C` and
  $`G_B \times G_C` identifying $`(l_A, 1)` with $`(1, l_C)` and $`(l, 1)` with $`(1, l_C)`, with
  differentials of degree $`(l, 1)`, by any set $`U'` with a left action of $`G_B \times G_C` and a
  right action of $`G_A \times G_C` receiving an equivariant map $`\rho : U \to U'` on whose image
  the two actions of $`G_C` agree ({forward}`TauCeti.TypeDAStructure.IsGraded.rTensor`). An input of
  degree $`g` in $`A \otimes C` is a sum of pure tensors of degrees $`(l_A^m, l_C^{-m}) g`; for
  inputs of the degrees $`(l_A^{m_i}, l_C^{-m_i}) g_i` the output degree is moved by
  $`(l, l_C^{-1})^{m_0 + \cdots + m_{n-1}}`, which the grading of $`B \otimes C` does not see. For
  the identity bimodule of $`A`, graded by $`G_A`, the map $`g \mapsto (g, 1)` into the regular
  $`G_A \times G_C`-biset qualifies ({forward}`TauCeti.TypeDAStructure.isGraded_rTensor_identity`).
* *The box tensor product $`P \boxtimes N`.* If $`N` has structure map of degree $`(l_A, 1)` for a
  grading by a $`G_A \times G_C`-set $`T_N`, the grading of $`P \otimes [I_C]` and the theorem
  {name}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices` for type $`D` structures
  over $`A \otimes C` grade $`P \boxtimes N` by
  $`y \otimes x \mapsto \pi(\operatorname{gr}(y, w), \operatorname{grN}(x))`, with structure map of
  degree $`(l, 1)`, for any balanced equivariant map $`\pi : U' \to T_N \to V` into a
  $`G_B \times G_C`-set identifying $`(l_A, 1)` with $`(l, 1)`
  ({forward}`TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices`). So
  $`P \boxtimes N` is a graded type $`DD` structure over $`B` and $`C`; $`[I] \boxtimes N` is graded
  as $`N`
  ({forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices`).

The hypotheses are those satisfied by the matched algebras $`A(Z)` of pointed matched circles,
graded by their strand grading groups with central element $`\lambda^{-1}`
({name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Matched")}`TauCeti.StrandsAlgebra.mul_mem_matchedGradedPart`,
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Matched")}`TauCeti.StrandsAlgebra.matchedDifferential_mem_matchedGradedPart`,
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Basic")}`TauCeti.StrandGradingGroup.lambda_mem_center`),
over whose tensor products the type $`DD` bimodules of bordered Heegaard Floer homology are type
$`D` structures.

## Main results

* {forward}`TauCeti.TypeDStructure.tensorProductCoeff_mem_homogeneousMatrices`: the exterior tensor
  product of graded type $`D` structures is a graded type $`DD` structure, with structure map of
  degree $`(l_A, 1)`.
* {forward}`TauCeti.TypeDAStructure.IsGraded.rTensor`: the extension $`P \otimes [I_C]` of a graded
  type $`DA` bimodule is graded.
* {forward}`TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices`: the box
  tensor product $`P \boxtimes N` of a graded type $`DA` bimodule with a graded type $`DD` structure
  is a graded type $`DD` structure, with structure map of degree $`(l, 1)`.
* {forward}`TauCeti.TypeDAStructure.isGraded_rTensor_identity`,
  {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices`: the
  gradings of $`[I_A] \otimes [I_C]` and of $`[I] \boxtimes N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type $`DD` structures), §2.3 (box tensor products of bimodules) and §2.5 (gradings of bimodules
  by $`G_1 \times_\lambda G_2`-sets).
-/

public section

open MulOpposite
open scoped TensorProduct Kronecker

namespace TauCeti

namespace TypeDStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S S' : Type*} {ιA : S → A} {ιB : S' → B}
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {lA : GA} {lB : GB} {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
  {T T' U : Type*} [MulAction GA T] [MulAction GB T'] [MulAction (GA × GB) U]

/-- *The exterior tensor product of graded type $`D` structures is graded.* Let the structure map of
{lean}`N` have degree $`l_A` for a grading {lean}`gr` by a $`G_A`-set, the structure map of
{lean}`N'` degree $`l_B` for a grading {lean}`gr'` by a $`G_B`-set, and the idempotents have degree
$`1`. For a map $`\pi : T \to T' \to U` into a $`G_A \times G_B`-set with
$`\pi (g \cdot t) (h \cdot t') = (g, h) \cdot \pi t t'`, the coefficient matrix
$`\delta \otimes 1 + 1 \otimes \delta'` of $`N \otimes N'` is homogeneous of degree $`(l_A, 1)` for
the grading {lean}`fun ((x, x') : X × X') ↦ π (gr x) (gr' x')`, over the parts of $`A \otimes B`
identifying $`(l_A, 1)` with $`(1, l_B)`. -/
theorem tensorProductCoeff_mem_homogeneousMatrices {N : TypeDStructure dA ιA X}
    {N' : TypeDStructure dB ιB X'} (hιA : ∀ s, ιA s ∈ Ag 1) (hιB : ∀ s', ιB s' ∈ Bg 1)
    {gr : X → T} {gr' : X' → T'} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr lA)
    (hN' : N'.coeff ∈ homogeneousMatrices Bg gr' gr' lB) {π : T → T' → U}
    (hπ : ∀ (g : GA) (h : GB) (t : T) (t' : T'), π (g • t) (h • t') = (g, h) • π t t') :
    tensorProductCoeff N N' ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB)
      (fun p ↦ π (gr p.1) (gr' p.2)) (fun p ↦ π (gr p.1) (gr' p.2)) (lA, 1) := by
  have h₁ := kroneckerTMul_mem_homogeneousMatrices (lA := lA) (lB := lB) hπ hN
    (idMorphism_mem_homogeneousMatrices N' hιB gr')
  have h₂ := kroneckerTMul_mem_homogeneousMatrices (lA := lA) (lB := lB) hπ
    (idMorphism_mem_homogeneousMatrices N hιA gr) hN'
  -- The term `1 ⊗ δ'` has degree `(1, l_B)`, which the parts of `A ⊗ B` identify with `(l_A, 1)`.
  have h := homogeneousMatrices_tensorGradedPart_mul_left_eq (Ag := Ag) (Bg := Bg) (lA := lA)
    (lB := lB) (fun p : X × X' ↦ π (gr p.1) (gr' p.2)) (fun p : X × X' ↦ π (gr p.1) (gr' p.2)) 1
  rw [mul_one, mul_one] at h
  rw [tensorProductCoeff_def, h]
  exact add_mem (h ▸ h₁) h₂

end TypeDStructure

namespace TypeDAStructure

/-! ### The extension $`P \otimes [I_C]` -/

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S W : Type*} {ιB : S → B}
  {ιC : W → C} [Fintype W] [CharP R 2] {Y : Type*} [Fintype Y]
  {GA GB GC : Type*} [Group GA] [Group GB] [Group GC] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {Cg : GC → Submodule R C} {lA : GA} {lC : GC}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {U' : Type*} [MulAction (GB × GC) U'] [MulAction (GA × GC)ᵐᵒᵖ U']
  {hC : IsUngradedDGAlgebra dC} {hι : ∀ w, dC (ιC w) = 0} {hιι : ∀ w, ιC w * ιC w = ιC w}
  {hsum : ∑ w, ιC w = 1}

/-- *The degree of an output of $`P \otimes [I_C]`.* For inputs of the degrees
$`(l_A^{m_i} g_i, l_C^{-m_i} k_i)`, the coefficient of $`P \otimes [I_C]` from $`y \otimes w` to
$`y' \otimes w'` is a sum of pure tensors $`b \otimes c` with
$`h \cdot gr y' = l^{1-n} \cdot gr y \cdot (l_A^N g_0 \cdots g_{n-1})` for the degree {lean}`h` of
$`b` and $`c` of degree $`l_C^{-N} k_0 \cdots k_{n-1}`, where $`N = m_0 + \cdots + m_{n-1}`. Moving
that degree by $`(l, l_C^{-1})^{-N}` gives a degree allowed by the grading
$`(y, w) \mapsto \rho(\operatorname{gr}(y))`. -/
private theorem smul_rho_eq {GA GB GC U U' : Type*} [Group GA] [Group GB] [Group GC]
    [MulAction GB U] [MulAction GAᵐᵒᵖ U] [MulAction (GB × GC) U'] [MulAction (GA × GC)ᵐᵒᵖ U']
    {lA : GA} {l : GB} (hlA : lA ∈ Subgroup.center GA) (hl : ∀ u : U, op lA • u = l • u)
    {ρ : U → U'} (hρB : ∀ (h : GB) (u : U), ρ (h • u) = (h, (1 : GC)) • ρ u)
    (hρA : ∀ (g : GA) (u : U), ρ (op g • u) = op (g, (1 : GC)) • ρ u)
    (hρC : ∀ (k : GC) (u : U), op ((1 : GA), k) • ρ u = ((1 : GB), k) • ρ u)
    (lC : GC) (N n : ℤ) (h : GB) (G : GA) (K : GC) {u u' : U}
    (hh : h • u' = l ^ n • op (lA ^ N * G) • u) :
    (l ^ (-N) * h, lC ^ (-(-N)) * (lC ^ (-N) * K)) • ρ u' =
      ((l, 1) : GB × GC) ^ n • op ((G, K) : GA × GC) • ρ u := by
  -- `op l_A` and `l` act on `U` by the same permutation, so do their powers.
  have hperm : MulAction.toPermHom GAᵐᵒᵖ U (op lA ^ N) = MulAction.toPermHom GB U (l ^ N) := by
    rw [map_zpow, map_zpow]
    exact congrArg (· ^ N) (Equiv.ext hl)
  have hG : op (lA ^ N * G) • u = l ^ N • op G • u := by
    rw [← (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hlA N) G), op_mul, mul_smul, op_zpow]
    exact DFunLike.congr_fun hperm _
  have hpow : ((l, 1) : GB × GC) ^ n = (l ^ n, 1) := by
    ext <;> simp
  calc (l ^ (-N) * h, lC ^ (-(-N)) * (lC ^ (-N) * K)) • ρ u'
      = (l ^ (-N), K) • ρ (h • u') := by
        rw [hρB, smul_smul]
        congr 1
        simp only [Prod.mk_mul_mk, Prod.mk.injEq]
        constructor <;> group
    _ = (l ^ (-N) * l ^ n * l ^ N, K) • ρ (op G • u) := by
        rw [hh, hG, hρB, hρB, smul_smul, smul_smul]
        congr 1
        simp only [Prod.mk_mul_mk, Prod.mk.injEq]
        constructor <;> group
    _ = ((l, 1) : GB × GC) ^ n • op ((G, K) : GA × GC) • ρ u := by
        rw [show ((G, K) : GA × GC) = (G, 1) * (1, K) by simp, op_mul, mul_smul, ← hρA, hρC,
          smul_smul, hpow, Prod.mk_mul_mk, mul_one, one_mul]
        congr 2
        group

/-- *The extension $`P \otimes [I_C]` of a graded type $`DA` bimodule is graded.* Let {lean}`P` be a
type $`DA` bimodule graded by $`gr : Y \to U` with differentials of degree {lean}`l`, where
$`op l_A \cdot u = l \cdot u` for the degree $`l_A` of the differential of {lean}`A`, and let
{lean}`C` be graded by {lean}`Cg` multiplicatively, with idempotents of degree $`1`. Let
$`\rho : U \to U'` map into a set with a left action of $`G_B \times G_C` and a right action of
$`G_A \times G_C`, equivariant for the embeddings $`h \mapsto (h, 1)` and $`g \mapsto (g, 1)`, whose
image the two actions of $`G_C` move in the same way. Then $`P \otimes [I_C]` is graded by
$`(y, w) \mapsto \rho(\operatorname{gr}(y))` over the gradings of $`A \otimes C` and $`B \otimes C`
in which $`(l_A, 1)` is identified with $`(1, l_C)` and $`(l, 1)` with $`(1, l_C)`
({name}`TauCeti.tensorGradedPart`), with differentials of degree $`(l, 1)`: on pure tensors
$`\delta^1(y \otimes w, a_1 \otimes c_1, \ldots, a_n \otimes c_n)` is
$`\delta^1(y, a_1, \ldots, a_n)` tensored with $`\iota_C(w) \cdot c_1 \cdots c_n \cdot \iota_C(w')`,
of degree the product of the degrees of the $`c_i`. -/
theorem IsGraded.rTensor {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {l : GB}
    (hP : P.IsGraded Ag Bg gr l)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC)
    (hl : ∀ u : U, op lA • u = l • u) {ρ : U → U'}
    (hρB : ∀ (h : GB) (u : U), ρ (h • u) = (h, (1 : GC)) • ρ u)
    (hρA : ∀ (g : GA) (u : U), ρ (op g • u) = op (g, (1 : GC)) • ρ u)
    (hρC : ∀ (k : GC) (u : U), op ((1 : GA), k) • ρ u = ((1 : GB), k) • ρ u) :
    (P.rTensor ιC hC hι hιι hsum).IsGraded (tensorGradedPart Ag Cg lA lC)
      (tensorGradedPart Bg Cg l lC) (fun p ↦ ρ (gr p.1)) ((l, 1) : GB × GC) := by
  refine isGraded_iff.mpr fun n g a ha ↦ ?_
  -- The parts of `A ⊗ C` are spanned by pure tensors of homogeneous elements; by multilinearity
  -- it suffices to treat inputs which are such pure tensors.
  refine ((P.rTensor ιC hC hι hιι hsum).coeff n).map_mem_of_mem_tensorGradedPart
    (fun m a' c' ha' hc' ↦ ?_) ha
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  rw [rTensor_coeff_tmul_apply]
  -- The `B` factor has the degree allowed by the grading of `P`, for the inputs `a'ᵢ` of degrees
  -- `l_A ^ mᵢ gᵢ`; the `C` factor has the product of the degrees `l_C ^ (-mᵢ) kᵢ` of the `c'ᵢ`.
  have hb := mem_homogeneousMatrices_iff.mp
    (hP.coeff_mem (g := fun i ↦ lA ^ m i * (g i).1) ha') p.1 q.1
  have hc := hCg (hCg (hιC p.2) (SetLike.list_prod_ofFn_mem_of_mul_mem Cg
    (hsum ▸ Submodule.sum_mem _ fun w _ ↦ hιC w) hCg hc')) (hιC q.2)
  rw [one_mul, mul_one, List.prod_ofFn_zpow_mul (fun i ↦ Subgroup.mem_center_iff.mp hlC _)
    fun i ↦ -m i, Finset.sum_neg_distrib] at hc
  refine Submodule.iSup_induction _ (motive := fun b ↦ b ⊗ₜ[R] _ ∈ _) hb ?_
    (by rw [TensorProduct.zero_tmul]; exact zero_mem _)
    fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact add_mem h₁ h₂
  rintro ⟨h, hh⟩ b hb
  rw [List.prod_ofFn_zpow_mul (fun i ↦ Subgroup.mem_center_iff.mp hlA _)] at hh
  have hprod : (List.ofFn g).prod =
      ((List.ofFn fun i ↦ (g i).1).prod, (List.ofFn fun i ↦ (g i).2).prod) := by
    ext
    · simp [Prod.fst_list_prod, List.map_ofFn, Function.comp_def]
    · simp [Prod.snd_list_prod, List.map_ofFn, Function.comp_def]
  -- The degree of `b ⊗ c` is moved by `(l, l_C⁻¹) ^ (-N)` to the allowed one.
  refine Submodule.mem_iSup_of_mem ⟨_, hprod ▸ smul_rho_eq hlA hl hρB hρA hρC lC _ _ h _ _ hh⟩
    (by rw [tensorGradedPart_zpow_mul_zpow_neg_mul]; exact tmul_mem_tensorGradedPart hb hc)

section Identity

variable {T : Type*} [Fintype T] {ιA : T → A}

/-- *The grading of $`[I_A] \otimes [I_C]`.* Let {lean}`A` and {lean}`C` be graded multiplicatively
by {lean}`Ag` and {lean}`Cg`, with idempotents of degree $`1`, and let the degree $`l_A` of the
differential of {lean}`A` be central. The extension of the identity bimodule of {lean}`A`, graded by
$`G_A` as in {name}`TauCeti.TypeDAStructure.isGraded_identity`, is graded by the regular
$`G_A \times G_C`-biset $`G_A \times G_C`, every generator in degree $`1`. This is
{name}`TauCeti.TypeDAStructure.IsGraded.rTensor` for $`\rho g = (g, 1)`. -/
theorem isGraded_rTensor_identity (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hAg : ∀ {g h : GA} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hιAg : ∀ t, ιA t ∈ Ag 1)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC) :
    ((identity ιA hdA hιA hιAι hsumA).rTensor ιC hC hι hιι hsum).IsGraded
      (tensorGradedPart Ag Cg lA lC) (tensorGradedPart Ag Cg lA lC)
      (fun _ ↦ (1 : GA × GC)) ((lA, 1) : GA × GC) := by
  simpa [Prod.mk_one_one] using
    (isGraded_identity hdA hιA hιAι hsumA hAg hιAg lA).rTensor hCg hιC hlA hlC
    (fun u ↦ by rw [op_smul_eq_mul, smul_eq_mul, Subgroup.mem_center_iff.mp hlA u])
    (ρ := fun g ↦ ((g, 1) : GA × GC)) (fun h u ↦ by simp) (fun g u ↦ by simp)
    fun k u ↦ by simp

end Identity

/-! ### The box tensor product with a type $`DD` structure -/

section BoxTensorTypeDD

variable [DecidableEq W] {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}
  {X : Type*} [Fintype X] [DecidableEq X] {TN : Type*} [MulAction (GA × GC) TN]
  {V : Type*} [MulAction (GB × GC) V]

/-- *The box tensor product $`P \boxtimes N` with a type $`DD` structure is graded.* Let
$`P \otimes [I_C]` be graded by $`gr : Y \times W \to U'` over the gradings of $`A \otimes C` and
$`B \otimes C` identifying $`(l_A, 1)` with $`(1, l_C)` and $`(l, 1)` with $`(1, l_C)`, with
differentials of degree $`(l, 1)`, as given by {name}`TauCeti.TypeDAStructure.IsGraded.rTensor` when
{lean}`P` is graded. Let the type $`DD` structure {lean}`N` over {lean}`A` and {lean}`C` have
structure map of degree $`(l_A, 1)` for a grading $`\operatorname{grN} : X \to T_N` by a
$`G_A \times G_C`-set, with $`l_A` central. Let $`\pi : U' \to T_N \to V` into a
$`G_B \times G_C`-set be balanced, $`\pi (u \cdot g) t = \pi u (g \cdot t)`, equivariant,
$`\pi (h \cdot u) t = h \cdot \pi u t`, and identify $`(l_A, 1)` with $`(l, 1)`. Then the structure
map of $`P \boxtimes N` has degree $`(l, 1)` for the grading
$`y \otimes x \mapsto \pi(\operatorname{gr}(y, w), \operatorname{grN}(x))`, where $`w` is the
idempotent of {lean}`C` of {lean}`x`: $`P \boxtimes N` is a graded type $`DD` structure over
{lean}`B` and {lean}`C`. -/
theorem IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices {P : TypeDAStructure dA dB ιB Y}
    {gr : Y × W → U'} {l : GB}
    (hP : (P.rTensor ιC hC hι hιι hsum).IsGraded (tensorGradedPart Ag Cg lA lC)
      (tensorGradedPart Bg Cg l lC) gr ((l, 1) : GB × GC))
    (hlA : lA ∈ Subgroup.center GA) {N : TypeDDStructure dA dC ιA ιC X} {grN : X → TN}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Cg lA lC) grN grN
      ((lA, 1) : GA × GC)) {π : U' → TN → V}
    (hπA : ∀ (g : GA × GC) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB × GC) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u (((lA, 1) : GA × GC) • t) = ((l, 1) : GB × GC) • π u t)
    (hPI : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTensorTypeDD N hPI hιA hdB hC hι hιι hsum hιo h).coeff ∈
      homogeneousMatrices (tensorGradedPart Bg Cg l lC)
        (fun p ↦ π (gr (p.val.1, (N.idem p.val.2).2)) (grN p.val.2))
        (fun p ↦ π (gr (p.val.1, (N.idem p.val.2).2)) (grN p.val.2)) ((l, 1) : GB × GC) := by
  have hbox := mem_homogeneousMatrices_iff.mp
    (hP.boxCoeff_mem_homogeneousMatrices (lA := ⟨(lA, 1),
      Subgroup.center_prod (G := GA) (H := GC) ▸ Subgroup.mem_prod.mpr ⟨hlA, one_mem _⟩⟩)
      hN hπA hπB hπl)
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  have hpq := hbox ((p.val.1, (N.idem p.val.2).2), p.val.2) ((q.val.1, (N.idem q.val.2).2), q.val.2)
  rw [boxTensorTypeDD_coeff]
  exact hpq

/-- *The grading of $`[I] \boxtimes N`.* If the structure map of the type $`DD` structure {lean}`N`
over {lean}`A` and {lean}`C` has degree $`(l_A, 1)` for a grading {lean}`grN` of its generators by a
$`G_A \times G_C`-set, then so does the structure map of $`[I] \boxtimes N` for the grading
$`\operatorname{idem}(x)_1 \otimes x \mapsto \operatorname{grN}(x)`. This is
{name}`TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices` for the
grading of $`[I_A] \otimes [I_C]` of {name}`TauCeti.TypeDAStructure.isGraded_rTensor_identity` and
the action map $`(G_A \times G_C) \times T_N \to T_N`. -/
theorem boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices [Fintype T]
    (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0) (hιAι : ∀ t, ιA t * ιA t = ιA t)
    (hsumA : ∑ t, ιA t = 1) (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hAg : ∀ {g h : GA} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hιAg : ∀ t, ιA t ∈ Ag 1)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) {N : TypeDDStructure dA dC ιA ιC X} {grN : X → TN}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Cg lA lC) grN grN
      ((lA, 1) : GA × GC)) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).coeff ∈
      homogeneousMatrices (tensorGradedPart Ag Cg lA lC) (fun p ↦ grN p.val.2)
        (fun p ↦ grN p.val.2) ((lA, 1) : GA × GC) := by
  have hcen : ((lA, 1) : GA × GC) ∈ Subgroup.center (GA × GC) :=
    Subgroup.center_prod (G := GA) (H := GC) ▸ Subgroup.mem_prod.mpr ⟨hlA, one_mem _⟩
  simpa using (isGraded_rTensor_identity (hC := hC) (hι := hι) (hιι := hιι) (hsum := hsum) hdA
    hιA hιAι hsumA hAg hιAg hCg hιC hlA hlC).boxTensorTypeDD_coeff_mem_homogeneousMatrices hlA hN
    (π := fun u t ↦ u • t) (fun g u t ↦ by rw [op_smul_eq_mul, mul_smul])
    (fun h u t ↦ by rw [smul_eq_mul, mul_smul])
    (fun u t ↦ by rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp hcen u])
    (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hιo
    (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))

end BoxTensorTypeDD

end TypeDAStructure

end TauCeti
