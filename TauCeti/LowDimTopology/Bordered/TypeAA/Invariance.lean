/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.StrictUnit
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy invariance of the type $`AA` box tensor product in the bimodule

Let $`M` and $`M'` be strictly unital type $`AA` bimodules $`{}_B M_A` and $`{}_B M'_A` over a ring
of characteristic two, whose idempotents $`\iota s` of $`A` are cycles, and $`N` a type $`D`
structure over $`A` with generators $`X`. The box tensor product proper is the submodule
$`M \otimes_I N` of row vectors over the idempotents, an $`A_\infty` module over $`B^{mop}`
({name}`TauCeti.TypeDStructure.typeAABoxTensorModule`), cut out of the module $`M \boxtimes N` on
all row vectors $`X \to M` ({name}`TauCeti.TypeDStructure.typeAABoxModule`). A morphism $`f` of type
$`AA` bimodules from $`M` to $`M'` induces a morphism from $`M \boxtimes N` to $`M' \boxtimes N`
({name}`TauCeti.TypeDStructure.typeAABoxModuleHom`), and a homotopy between morphisms induces a
homotopy ({name}`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`). This file restricts both to the
box tensor products over the idempotents when the morphisms and homotopies are strictly unital
({name}`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`), as those of bordered Floer theory
are, and shows that $`M \otimes_I N` is homotopy invariant in the type $`AA` bimodule $`M`. Its
invariance in the type $`D` structure is
{name (scope := "TauCeti.LowDimTopology.Bordered.TypeAA.TensorHom")}`TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`.

*Restriction.* The $`z`-component of the component
$`f_{i+1}(b, \varphi) = \sum_k (f_{i,1,k} \otimes 1)(b, \varphi \otimes \delta^k)` of the induced
morphism is a sum of terms $`f_{i,1,k}(b, \varphi x_0, \delta x_0 x_1, \ldots, \delta x_{k-1} z)`.
For $`k \ge 1` the idempotent $`\iota(\operatorname{idem}(z))` is a right unit for the last input,
and for $`k = 0` it acts on $`\varphi z`; for strictly unital $`M`, $`M'` and $`f` these terms are
fixed by $`m'_{0,1,1}(\cdot, \iota(\operatorname{idem}(z)))` as soon as
$`m_{0,1,1}(\varphi(z), \iota(\operatorname{idem}(z))) = \varphi(z)`
({name}`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`).
So the components send $`M \otimes_I N` into $`M' \otimes_I N`
({forward}`TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`) and restrict to a morphism of
$`A_\infty` modules over $`B^{mop}` ({forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom`),
and likewise for a strictly unital homotopy between strictly unital morphisms
({forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`). The restrictions are strictly
unital for the units of $`B`.

*Functoriality.* The restriction of the morphism induced by the identity is the identity
({forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`), and that of a composite is the
composite of the restrictions ({forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`),
from the same facts on all row vectors ({name}`TauCeti.TypeDStructure.typeAABoxModuleHom_id`,
{name}`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`).

*Homotopy invariance.* Let $`f` from $`M` to $`M'` and $`g` from $`M'` to $`M` be strictly unital
morphisms and $`H` a strictly unital homotopy between $`g \circ f` and the identity of $`M`.
Composing the functoriality with the restricted homotopy induced by $`H`, the composite of the
morphisms induced by $`f` and $`g` on the box tensor products over the idempotents is homotopic to
the identity of $`M \otimes_I N`
({forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`). With the same statement for
$`M'`, a homotopy equivalence of strictly unital type $`AA` bimodules, given by strictly unital
morphisms and homotopies, induces a homotopy equivalence $`M \otimes_I N \simeq M' \otimes_I N` of
$`A_\infty` modules over $`B^{mop}`.

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom`: for a strictly unital morphism $`f`
  from $`M` to $`M'`, the morphism $`f \boxtimes id_N` from $`M \otimes_I N` to $`M' \otimes_I N`.
* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`: for a strictly unital homotopy
  $`H` between strictly unital morphisms $`f` and $`g`, the homotopy between the restricted
  morphisms of $`f` and $`g`.
* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`: for strictly unital morphisms
  $`f` and $`g` and a strictly unital homotopy between $`g \circ f` and the identity, the homotopy
  between the composite of the restricted morphisms and the identity of $`M \otimes_I N`.

## Main results

* {forward}`TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`,
  {forward}`TauCeti.TypeDStructure.typeAABoxHomotopyMap_mem_typeABoxTensor`: the components induced
  by a strictly unital morphism or homotopy send $`M \otimes_I N` into $`M' \otimes_I N`.
* {forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`,
  {forward}`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`: functoriality of the restriction.
* {forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModuleHom`,
  {forward}`TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModuleHomotopy`: the restrictions
  are strictly unital for the units of $`B`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (the box tensor product of a type $`AA` bimodule with a type $`D` structure, and its invariance
  under homotopy equivalences of either factor).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S : Type*} {ι : S → A} {T : Type*} {ιB : T → B} {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDStructure dA ι X) {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-! ### The components preserve the box tensor products over the idempotents -/

section Mem

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι)
  (hι : ∀ s, dA (ι s) = 0)
include hMm hMm' hι

/-- *The components induced by a strictly unital morphism preserve the box tensor products over the
idempotents.* Let {lean}`M` and {lean}`M'` be strictly unital type $`AA` bimodules over a ring of
characteristic two, whose idempotents $`\iota s` of {lean}`A` are cycles, and {lean}`f` a strictly
unital morphism from {lean}`M` to {lean}`M'`. If a row vector {lean}`φ` lies in $`M \otimes_I N`, so
does every component $`f_{i+1}(b_1, \ldots, b_i, \varphi)` of the induced morphism from
$`M \boxtimes N` to $`M' \boxtimes N`, in $`M' \otimes_I N`. -/
theorem typeAABoxMap_mem_typeABoxTensor {f : UngradedAInfinityBimoduleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB ι) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxMap f i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxMap_def]
    exact hfu.act_zero_one_matrix_twistedLeftMap_apply hMm hMm' X (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-- *The components induced by a strictly unital homotopy preserve the box tensor products over the
idempotents.* Under the hypotheses of
{name}`TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`, for a strictly unital homotopy
{lean}`H` between strictly unital morphisms {lean}`f` and {lean}`g` from {lean}`M` to {lean}`M'`,
every component $`h_{i+1}(b_1, \ldots, b_i, \varphi)` of the induced homotopy lies in
$`M' \otimes_I N` when {lean}`φ` lies in $`M \otimes_I N`. -/
theorem typeAABoxHomotopyMap_mem_typeABoxTensor {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    {H : UngradedAInfinityBimoduleHom.Homotopy f g} (hHu : H.IsStrictlyUnital ιB ι) {i : ℕ}
    (b : Fin i → B) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxHomotopyMap H i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxHomotopyMap_def]
    exact hHu.act_zero_one_matrix_twistedLeftMap_apply hfu hgu hMm hMm' X (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

end Mem

/-! ### Strict units of the induced morphisms and homotopies -/

section StrictUnit

/-- *The morphism induced by a strictly unital morphism is strictly unital* for the units
{lean}`op (ιB s)` of $`B^{mop}`: its components vanish on a unit left input. -/
theorem isStrictlyUnital_typeAABoxModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModuleHom f h h' hf).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
  rw [typeAABoxModuleHom_map, typeAABoxMap_def,
    (hfu.matrix X).twistedLeftMap_eq_zero N.coeff (l := Fin.rev l) hb]

/-- *The homotopy induced by a strictly unital homotopy is strictly unital* for the units
{lean}`op (ιB s)` of $`B^{mop}`: its components vanish on a unit left input. -/
theorem isStrictlyUnital_typeAABoxModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hHu : H.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModuleHomotopy H h h' hf hg hH).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
  rw [typeAABoxModuleHomotopy_map, typeAABoxHomotopyMap_def,
    (hHu.matrix X).twistedLeftMap_eq_zero N.coeff (l := Fin.rev l) hb]

end StrictUnit

/-! ### Restriction to the box tensor products over the idempotents -/

section Restrict

variable [CharP R 2]

/-- *A strictly unital morphism of type $`AA` bimodules induces a morphism of box tensor products
over the idempotents.* For strictly unital type $`AA` bimodules {lean}`M` and {lean}`M'` over a ring
of characteristic two whose idempotents of {lean}`A` are cycles, and a strictly unital morphism
{lean}`f` from {lean}`M` to {lean}`M'`, the morphism $`f \boxtimes id_N` from $`M \boxtimes N` to
$`M' \boxtimes N` ({name}`TauCeti.TypeDStructure.typeAABoxModuleHom`) restricts to a morphism of
$`A_\infty` modules over $`B^{mop}` from $`M \otimes_I N` to $`M' \otimes_I N`. The boundedness
hypotheses are those of {name}`TauCeti.TypeDStructure.typeAABoxModuleHom`. -/
noncomputable def typeAABoxTensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Mm h hMm hι)
      (N.typeAABoxTensorModule Mm' h' hMm' hι) :=
  (N.typeAABoxModuleHom f h h' hf).restrict
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    fun n c φ hφ => by
      rw [typeAABoxModuleHom_map]
      exact N.typeAABoxMap_mem_typeABoxTensor hMm hMm' hι hfu _ hφ

/-- The component $`f_{n+1}(\cdot, c_1, \ldots, c_n)` of $`f \boxtimes id_N` on $`M \otimes_I N` is
the component $`f_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` with
left inputs in {lean}`B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHom_map_apply (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).map n c φ : X → M') =
      N.typeAABoxMap f n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    typeAABoxModuleHom_map]

/-- The morphism $`f \boxtimes id_N` on $`M \otimes_I N` is strictly unital for the units
{lean}`op (ιB s)` of $`B^{mop}`. -/
theorem isStrictlyUnital_typeAABoxTensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModuleHom f h h' hf hfu).restrict _ _ _

/-- *The identity morphism induces the identity of $`M \otimes_I N`.* -/
@[simp]
theorem typeAABoxTensorModuleHom_id (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hid : N.IsBounded ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) :
    N.typeAABoxTensorModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid hMm hMm hι
        (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι) := by
  ext n c φ
  rw [coe_typeAABoxTensorModuleHom_map_apply,
    ← N.typeAABoxModuleHom_map (UngradedAInfinityBimoduleHom.id Mm) h h hid n c,
    typeAABoxModuleHom_id]
  cases n <;> simp

/-- *The morphism induced by a composite is the composite of the induced morphisms* on the box
tensor products over the idempotents, for strictly unital morphisms {lean}`f` from {lean}`M` to
{lean}`M'` and {lean}`g` from {lean}`M'` to {lean}`M''`. -/
theorem typeAABoxTensorModuleHom_comp {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityBimodule dB dA M''} (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (h'' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm''.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι)
    (hMm'' : Mm''.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι) :
    N.typeAABoxTensorModuleHom (g.comp f) h h'' hgf hMm hMm'' hι (hgu.comp hfu) =
      (N.typeAABoxTensorModuleHom g h' h'' hg hMm' hMm'' hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu) := by
  ext n c φ
  rw [coe_typeAABoxTensorModuleHom_map_apply,
    ← N.typeAABoxModuleHom_map (g.comp f) h h'' hgf n c,
    N.typeAABoxModuleHom_comp g f h h' h'' hf hg]
  simp [UngradedAInfinityRightModuleHom.comp_map_apply]

/-- *A strictly unital homotopy induces a homotopy of morphisms of box tensor products over the
idempotents.* For strictly unital type $`AA` bimodules over a ring of characteristic two whose
idempotents of {lean}`A` are cycles, and a strictly unital homotopy {lean}`H` between strictly
unital morphisms {lean}`f` and {lean}`g` from {lean}`M` to {lean}`M'`, the homotopy between
$`f \boxtimes id_N` and $`g \boxtimes id_N` ({name}`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`)
restricts to a homotopy between the morphisms they induce from $`M \otimes_I N` to
$`M' \otimes_I N`. -/
noncomputable def typeAABoxTensorModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu)
      (N.typeAABoxTensorModuleHom g h h' hg hMm hMm' hι hgu) :=
  (N.typeAABoxModuleHomotopy H h h' hf hg hH).restrict _ _ _ _ fun n c φ hφ => by
    rw [typeAABoxModuleHomotopy_map]
    exact N.typeAABoxHomotopyMap_mem_typeABoxTensor hMm hMm' hι hfu hgu hHu _ hφ

/-- The component $`h_{n+1}(\cdot, c_1, \ldots, c_n)` of the homotopy induced by {lean}`H` on
$`M \otimes_I N` is the component
$`h_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` with left inputs in
{lean}`B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopy_map_apply {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopy H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M') =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.coe_restrict_map_apply, typeAABoxModuleHomotopy_map]

/-- The homotopy induced by {lean}`H` on $`M \otimes_I N` is strictly unital for the units
{lean}`op (ιB s)` of $`B^{mop}`. -/
theorem isStrictlyUnital_typeAABoxTensorModuleHomotopy
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    (N.typeAABoxTensorModuleHomotopy H h h' hf hg hH hMm hMm' hι hfu hgu hHu).IsStrictlyUnital
      fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModuleHomotopy H h h' hf hg hH hHu).restrict _ _ _ _ _

end Restrict

/-! ### Homotopy invariance in the type $`AA` bimodule -/

section Invariance

variable [CharP R 2]

/-- *Homotopy invariance of the box tensor product over the idempotents in the type $`AA` bimodule.*
Over a ring of characteristic two, let {lean}`A` be an algebra whose idempotents $`\iota s` are
cycles, {lean}`M` and {lean}`M'` strictly unital type $`AA` bimodules, {lean}`f` from {lean}`M` to
{lean}`M'` and {lean}`g` from {lean}`M'` to {lean}`M` strictly unital morphisms and {lean}`H` a
strictly unital homotopy between $`g \circ f` and the identity of {lean}`M`. If {lean}`N` is
bounded, or if, for each number of left inputs, the operations of {lean}`M` and {lean}`M'` and the
components of {lean}`f`, {lean}`g` and {lean}`H` vanish from some number of right inputs on, then
the composite $`(g \boxtimes id_N) \circ (f \boxtimes id_N)` of the morphisms of $`A_\infty` modules
over $`B^{mop}` induced on the box tensor products over the idempotents is homotopic to the identity
of $`M \otimes_I N`. Applied also with the roles of {lean}`M` and {lean}`M'` exchanged, a homotopy
equivalence of strictly unital type $`AA` bimodules, given by strictly unital morphisms and
homotopies, induces a homotopy equivalence $`M \otimes_I N \simeq M' \otimes_I N` of $`A_\infty`
modules over $`B^{mop}`. -/
noncomputable def typeAABoxTensorModuleHomotopyId {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((N.typeAABoxTensorModuleHom g h' h hg hMm' hMm hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu))
      (UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι)) :=
  -- The bounds for the composite and for the identity, whose components with a right input vanish.
  have hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0 :=
    hf.elim Or.inl fun hf => hg.imp id (g.exists_comp_map_eq_zero f hf)
  have hid : N.IsBounded ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0 :=
    Or.inr fun _ => ⟨1, fun _ hn => UngradedAInfinityBimoduleHom.id_map_eq_zero (by omega)⟩
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (N.typeAABoxTensorModuleHom_comp g f h h' h hf hg hgf hMm hMm' hMm hι hfu hgu).symm).trans <|
    (N.typeAABoxTensorModuleHomotopy H h h hgf hid hH hMm hMm hι (hgu.comp hfu)
      (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) hHu).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq (N.typeAABoxTensorModuleHom_id h hid hMm hι)

/-- The component $`h_{n+1}(\cdot, c_1, \ldots, c_n)` of the homotopy between
$`(g \boxtimes id_N) \circ (f \boxtimes id_N)` and the identity of $`M \otimes_I N` is the component
$`h_{n+1}(\operatorname{unop}(c_n), \ldots, \operatorname{unop}(c_1), \cdot)` induced by {lean}`H`.
-/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopyId_map_apply {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopyId H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M) =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  simp [typeAABoxTensorModuleHomotopyId]

end Invariance

end TypeDStructure

end TauCeti
