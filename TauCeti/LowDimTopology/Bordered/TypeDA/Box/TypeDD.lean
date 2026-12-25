/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
public import TauCeti.LowDimTopology.Bordered.TypeDD
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.TensorProduct
public import TauCeti.LowDimTopology.Bordered.TypeDA.Invariance
import TauCeti.RingTheory.Idempotents.Corner.Peirce
public import TauCeti.RingTheory.Idempotents.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The box tensor product of a type $`DA` bimodule with a type $`DD` structure

A bordered three-manifold with two boundary components has a type $`DD` bimodule over the algebras
of its two boundary surfaces, and gluing to its first boundary component a bordered cobordism with a
type $`DA` bimodule gives again a manifold with two boundary components. By the pairing theorem of
Lipshitz, Ozsváth and Thurston (not proved here), its type $`DD` bimodule is homotopy equivalent to
the box tensor product. This file constructs that box tensor product $`P \boxtimes N` of a type
$`DA` bimodule $`{}^B P_A` ({name}`TauCeti.TypeDAStructure`) with a type $`DD` structure $`N` over
$`A` and $`C` ({name}`TauCeti.TypeDDStructure`, a type $`D` structure over $`A \otimes C`), over a
ring of characteristic two. It is a type $`DD` structure over $`B` and $`C`.

Following Lipshitz, Ozsváth and Thurston, $`C` acts on $`P \boxtimes N` through $`N` alone. So
$`P \boxtimes N` is the box tensor product of $`N`, as a type $`D` structure over $`A \otimes C`,
with the type $`DA` bimodule $`P \otimes [I_C]` over $`B \otimes C` and $`A \otimes C` obtained by
tensoring $`P` with the identity bimodule of $`C`.

* *The extension $`P \otimes [I_C]`* ({forward}`TauCeti.TypeDAStructure.rTensor`). When the
  idempotents $`\iota_C(u)` of the differential algebra $`(C, \operatorname{dC})` are cycles summing
  to $`1`, the generators $`y \otimes u` lie over the idempotents
  $`\iota_B(\operatorname{idem}(y)) \otimes \iota_C(u)`, and the operations on pure tensors are
  $`\delta^1(y \otimes u, a_1 \otimes c_1, \ldots, a_n \otimes c_n) = \sum_{(y', u')} \delta^1(y, a_1, \ldots, a_n) \otimes \iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`
  ({forward}`TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`). Its structure relation of length
  $`n` on pure tensors is that of $`P` placed in the idempotent blocks of $`c_1 \cdots c_n`, plus
  twice the Leibniz expansion of $`\operatorname{dC}(c_1 \cdots c_n)`; every term of the relation is
  multilinear in the inputs, so it holds on all inputs. If $`P` is compatible with right
  idempotents, so is $`P \otimes [I_C]`
  ({forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible.rTensor`), and the extension of the
  identity bimodule of $`A` is the identity bimodule of $`A \otimes C`
  ({forward}`TauCeti.TypeDAStructure.rTensor_identity`).
* *The box tensor product $`P \boxtimes N`* ({forward}`TauCeti.TypeDAStructure.boxTensorTypeDD`) is
  the box tensor product over the idempotents of $`A \otimes C`
  ({name}`TauCeti.TypeDAStructure.boxTensorTypeD`) of $`P \otimes [I_C]` with $`N`. Its generators
  $`(y \otimes u) \otimes x` with matching idempotents
  $`(\operatorname{idemA}(y), u) = \operatorname{idem}(x)` are relabelled as the generators
  $`y \otimes x` with $`\operatorname{idemA}(y) = \operatorname{idem}(x)_1`, the idempotent $`u` of
  $`C` being determined by $`x`. It is defined when $`N` is bounded or the operations of $`P` vanish
  from some arity on, and it is bounded when $`N` and $`\delta^1_1` of $`P` strictly increase
  heights ({forward}`TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`).
* *The identity bimodule is a unit:* $`[I] \boxtimes N` is $`N`, with the generators
  $`\operatorname{idem}(x)_1 \otimes x`
  ({forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff`,
  {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`).
* *Homotopy invariance in the type $`DD` structure.* If $`P` is strictly unital
  ({name}`TauCeti.TypeDAStructure.IsStrictlyUnital`), so is $`P \otimes [I_C]`
  ({forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.rTensor`): on pure tensors in the other
  inputs, an operation with an input $`\iota_A(t) \otimes \iota_C(v)` is an operation of $`P` with
  the input $`\iota_A(t)`. A matrix $`F` from a type $`DD` structure $`N` to $`N'` induces the
  morphism $`P \boxtimes F` from $`P \boxtimes N` to $`P \boxtimes N'`
  ({forward}`TauCeti.TypeDAStructure.boxTensorTypeDDMorphism`), the morphism
  $`(P \otimes [I_C]) \boxtimes_I F` relabelled. The homotopy invariance of
  $`(P \otimes [I_C]) \boxtimes_I N` in $`N`
  ({module}`TauCeti.LowDimTopology.Bordered.TypeDA.Invariance`) then shows that
  $`\partial(P \boxtimes F) = P \boxtimes \partial F`, that $`P \boxtimes id = id`, and that if
  $`\partial H = F \cdot G + id` for homomorphisms $`F` and $`G`, then
  $`(P \boxtimes F) \cdot (P \boxtimes G) + id = \partial L` for a morphism $`L` of
  $`P \boxtimes N`, when the operations of $`P` vanish from some arity on or $`N` and $`N'` have
  heights. So a homotopy equivalence of type $`DD` structures induces a homotopy equivalence of
  their box tensor products with $`P`.
* *Homotopy invariance in the type $`DA` bimodule.* A homomorphism $`f : P \to P'` of type $`DA`
  bimodules extends to a homomorphism $`f \otimes [I_C]` from $`P \otimes [I_C]` to
  $`P' \otimes [I_C]` ({forward}`TauCeti.TypeDAHom.rTensor`), with the coefficients of $`f` placed
  in the idempotent blocks of the products of the $`C` inputs, and so does a homotopy
  ({forward}`TauCeti.TypeDAHom.Homotopy.rTensor`). As for $`P \otimes [I_C]`, the relations of
  $`f \otimes [I_C]` on pure tensors are those of $`f` plus twice a Leibniz expansion. The extension
  respects composites and identities ({forward}`TauCeti.TypeDAHom.rTensor_comp`,
  {forward}`TauCeti.TypeDAHom.rTensor_id`). The morphisms $`f \boxtimes N` and $`H \boxtimes N` of
  $`P \boxtimes N` ({forward}`TauCeti.TypeDAHom.boxTensorTypeDDMorphism`) are
  $`(f \otimes [I_C]) \boxtimes_I N` and $`(H \otimes [I_C]) \boxtimes_I N` relabelled, and the
  homotopy invariance of $`Q \boxtimes_I N` in the type $`DA` bimodule $`Q`
  ({module}`TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence`) gives
  $`\partial(H \boxtimes N) = (f \boxtimes N) \cdot (g \boxtimes N) + id` for a homotopy $`H`
  between $`g \circ f` and the identity, when $`N` is bounded or the operations of $`P` and the
  coefficients of $`f`, $`g` and $`H` vanish from some arity on. So, with the idempotents of $`A`
  and of $`C` orthogonal, a homotopy equivalence of type $`DA` bimodules compatible with right
  idempotents induces a homotopy equivalence of their box tensor products with $`N`, when $`N` is
  bounded or the operations of both bimodules and the coefficients of both maps and both homotopies
  vanish from some arity on.

## Main definitions

* {forward}`TauCeti.TypeDAStructure.rTensor`: the type $`DA` bimodule $`P \otimes [I_C]` over
  $`B \otimes C` and $`A \otimes C`.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD`: the type $`DD` structure $`P \boxtimes N` over
  $`B` and $`C`.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDDEquiv`: the generators of
  $`(P \otimes [I_C]) \boxtimes_I N` are those of $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDDMorphism`: the morphism $`P \boxtimes F` from
  $`P \boxtimes N` to $`P \boxtimes N'`.
* {forward}`TauCeti.TypeDAHom.rTensor` and {forward}`TauCeti.TypeDAHom.Homotopy.rTensor`: the
  extensions $`f \otimes [I_C]` and $`H \otimes [I_C]` of a homomorphism and of a homotopy.
* {forward}`TauCeti.TypeDAHom.boxTensorTypeDDMorphism` and
  {forward}`TauCeti.TypeDAHom.Homotopy.boxTensorTypeDDMorphism`: the morphisms $`f \boxtimes N` and
  $`H \boxtimes N` from $`P \boxtimes N` to $`P' \boxtimes N`.

## Main results

* {forward}`TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`: the operations of $`P \otimes [I_C]`
  on pure tensors.
* {forward}`TauCeti.TypeDAStructure.IsRightIdemCompatible.rTensor`: $`P \otimes [I_C]` is compatible
  with right idempotents when $`P` is.
* {forward}`TauCeti.TypeDAStructure.rTensor_identity`: $`[I_A] \otimes [I_C] = [I_{A \otimes C}]`.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_coeff`: the coefficients of $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.isBounded_boxTensorTypeDD_of_lt`: boundedness of
  $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff`,
  {forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`: $`[I] \boxtimes N` is $`N`.
* {forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.rTensor`: $`P \otimes [I_C]` is strictly unital
  when $`P` is.
* {forward}`TauCeti.TypeDAStructure.boxTensorTypeDDMorphism_mem_morphisms`,
  {forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero`,
  {forward}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_lt`,
  {forward}`TauCeti.TypeDAStructure.IsStrictlyUnital.boxTensorTypeDDMorphism_idMorphism`:
  $`P \boxtimes F` is a morphism, $`\partial(P \boxtimes F) = P \boxtimes \partial F` and
  $`P \boxtimes id = id`.
* {forward (full := TauCeti.TypeDAStructure.exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_coeff_eq_zero)}`exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_coeff_eq_zero`
  and
  {forward (full := TauCeti.TypeDAStructure.exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_lt)}`exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_lt`,
  in the namespace {name}`TauCeti.TypeDAStructure`: homotopy invariance of $`P \boxtimes N` in the
  type $`DD` structure $`N`.
* {forward}`TauCeti.TypeDAHom.rTensor_comp` and {forward}`TauCeti.TypeDAHom.rTensor_id`:
  $`(g \circ f) \otimes [I_C] = (g \otimes [I_C]) \circ (f \otimes [I_C])` and
  $`id \otimes [I_C] = id`.
* {forward}`TauCeti.TypeDAHom.morphismDifferential_boxTensorTypeDDMorphism_eq_zero` and
  {forward}`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_add`:
  $`f \boxtimes N` is a homomorphism of type $`DD` structures, and
  $`\partial(H \boxtimes N) = f \boxtimes N + g \boxtimes N`.
* {forward}`TauCeti.TypeDAHom.boxTensorTypeDDMorphism_comp` and
  {forward}`TauCeti.TypeDAHom.boxTensorTypeDDMorphism_id`:
  $`(g \circ f) \boxtimes N = (f \boxtimes N) \cdot (g \boxtimes N)` and $`id \boxtimes N = id`.
* {forward}`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_mul_add_idMorphism`:
  homotopy invariance of $`P \boxtimes N` in the type $`DA` bimodule $`P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type $`DD` structures as type $`D` structures over a tensor product of algebras, strictly unital
  bimodules) and §2.3 (box tensor products of bimodules and their invariance under homotopy
  equivalences).
-/

public section

open Finset
open scoped Kronecker TensorProduct

namespace TauCeti

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S U : Type*} {ιB : S → B}
  {ιC : U → C} {Y Y' Y'' : Type*}

/-! ### Extending a type $`DA` bimodule by the identity of a second algebra -/

section RTensor

variable (ιC) in
/-- The bilinear map
$`(M, c) \mapsto M \otimes_{kt} (\iota_C(u) \cdot c \cdot \iota_C(u'))_{u, u'}`, the Kronecker
product of a coefficient matrix of $`P` or of a morphism with the idempotent blocks of an element of
{lean}`C` ({name}`TauCeti.blockLinear`): a coefficient matrix of $`P \otimes [I_C]` or of the
extended morphism. -/
private noncomputable def blockTensor :
    Matrix Y Y' B →ₗ[R] C →ₗ[R] Matrix (Y × U) (Y' × U) (B ⊗[R] C) :=
  (Matrix.kroneckerTMulBilinear (R := R) R).compl₂ (blockLinear ιC)

private theorem blockTensor_eq (M : Matrix Y Y' B) (c : C) :
    blockTensor (R := R) ιC M c = M ⊗ₖₜ[R] blockLinear (R := R) ιC c :=
  (rfl)

private theorem blockTensor_apply (M : Matrix Y Y' B) (c : C) (p : Y × U) (q : Y' × U) :
    blockTensor (R := R) ιC M c p q = M p.1 q.1 ⊗ₜ[R] (ιC p.2 * c * ιC q.2) := by
  rw [blockTensor_eq, Matrix.kroneckerMap_apply, blockLinear_apply]

private theorem blockTensor_mul [Fintype Y'] [Fintype U] (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (M : Matrix Y Y' B) (M' : Matrix Y' Y'' B) (c c' : C) :
    blockTensor (R := R) ιC M c * blockTensor ιC M' c' = blockTensor ιC (M * M') (c * c') := by
  rw [blockTensor_eq, blockTensor_eq, ← Matrix.mul_kroneckerTMul_mul,
    blockLinear_mul_blockLinear hιι hsum, blockTensor_eq]

/-- The differential $`\operatorname{dB} \otimes 1 + 1 \otimes \operatorname{dC}` of a block: the
idempotents of {lean}`C` are cycles. -/
private theorem map_blockTensor (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0)
    (M : Matrix Y Y' B) (c : C) :
    (blockTensor (R := R) ιC M c).map (ungradedTensorDifferential dB dC) =
      blockTensor ιC (M.map dB) c + blockTensor ιC M (dC c) := by
  have hblock : (blockLinear (R := R) ιC c).map dC = blockLinear (R := R) ιC (dC c) := by
    ext s t
    simp [hC.map_mul, hι]
  rw [blockTensor_eq, Matrix.kroneckerTMul_map_ungradedTensorDifferential, hblock,
    blockTensor_eq, blockTensor_eq]

variable (ιC) in
/-- The extension of a family of coefficient matrices by the identity of {lean}`C`:
$`\varphi(a_1 \otimes c_1, \ldots, a_n \otimes c_n)` from $`y \otimes u` to $`y' \otimes u'` is
$`\varphi(a_1, \ldots, a_n)(y, y') \otimes \iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`. For
the operations of $`P` these are the operations of $`P \otimes [I_C]`, and for the coefficients of a
homomorphism $`f` those of $`f \otimes [I_C]`. -/
private noncomputable def rTensorFamily
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] C)
      (Matrix (Y × U) (Y' × U) (B ⊗[R] C)) :=
  (TensorProduct.lift (blockTensor ιC)).compMultilinearMap
    ((φ n).tensorMap (MultilinearMap.mkPiAlgebraFin R n C))

section Family

variable (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))

private theorem rTensorFamily_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) = blockTensor ιC (φ n a) (List.ofFn c).prod := by
  simp [rTensorFamily, MultilinearMap.tensorMap_apply_tmul, MultilinearMap.mkPiAlgebraFin_apply]

/-- To compare linear images of an entry of the extension of a family, it suffices to compare
them on pure tensors. -/
private theorem rTensorFamily_entry_ext {W : Type*} [AddCommGroup W] [Module R W]
    (L₁ L₂ : B ⊗[R] C →ₗ[R] W) {n : ℕ} (p : Y × U) (q : Y' × U)
    (h : ∀ (a : Fin n → A) (c : Fin n → C),
      L₁ (rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) p q) =
        L₂ (rTensorFamily ιC φ n (fun i => a i ⊗ₜ[R] c i) p q))
    (x : Fin n → A ⊗[R] C) : L₁ (rTensorFamily ιC φ n x p q) = L₂ (rTensorFamily ιC φ n x p q) := by
  have := MultilinearMap.ext_tmul
    (f := (L₁ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorFamily ιC φ n))
    (g := (L₂ ∘ₗ Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap (rTensorFamily ιC φ n))
    fun a c => by simpa using h a c
  simpa using congrArg (· x) this

/-- The coefficients of the extension of a family from $`y \otimes u` lie in the summand of
$`\iota_B(\operatorname{idem}(y)) \otimes \iota_C(u)` on the left when those of the family from $`y`
lie in that of $`\iota_B(\operatorname{idem}(y))`. -/
private theorem idem_mul_rTensorFamily (hιι : ∀ u, ιC u * ιC u = ιC u) (idem : Y → S)
    (h : ∀ n a y y', ιB (idem y) * φ n a y y' = φ n a y y') (n : ℕ) (x : Fin n → A ⊗[R] C)
    (p : Y × U) (q : Y' × U) :
    (ιB (idem p.1) ⊗ₜ[R] ιC p.2) * rTensorFamily ιC φ n x p q = rTensorFamily ιC φ n x p q := by
  refine rTensorFamily_entry_ext φ (LinearMap.mulLeft R (ιB (idem p.1) ⊗ₜ[R] ιC p.2))
    LinearMap.id p q (fun a c => ?_) x
  simp only [rTensorFamily_tmul, blockTensor_apply, LinearMap.mulLeft_apply, LinearMap.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, h, ← mul_assoc, hιι]

/-- The coefficients of the extension of a family to $`y' \otimes u'` lie in the summand of
$`\iota_B(\operatorname{idem}(y')) \otimes \iota_C(u')` on the right when those of the family to
$`y'` lie in that of $`\iota_B(\operatorname{idem}(y'))`. -/
private theorem rTensorFamily_mul_idem (hιι : ∀ u, ιC u * ιC u = ιC u) (idem : Y' → S)
    (h : ∀ n a y y', φ n a y y' * ιB (idem y') = φ n a y y') (n : ℕ) (x : Fin n → A ⊗[R] C)
    (p : Y × U) (q : Y' × U) :
    rTensorFamily ιC φ n x p q * (ιB (idem q.1) ⊗ₜ[R] ιC q.2) = rTensorFamily ιC φ n x p q := by
  refine rTensorFamily_entry_ext φ (LinearMap.mulRight R (ιB (idem q.1) ⊗ₜ[R] ιC q.2))
    LinearMap.id p q (fun a c => ?_) x
  simp only [rTensorFamily_tmul, blockTensor_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, h, mul_assoc, hιι]

/-- The extension of a family vanishes in arity {lean}`n` when the family does. -/
private theorem rTensorFamily_eq_zero {n : ℕ} (h : φ n = 0) : rTensorFamily ιC φ n = 0 := by
  rw [rTensorFamily, h, MultilinearMap.tensorMap_zero_left, LinearMap.compMultilinearMap_zero]

variable {φ} in
/-- The extension of a family vanishes from some arity on when the family does: the form of the
boundedness hypotheses of box tensor products, with {lean}`p` the boundedness of the other factor.
-/
private theorem or_exists_rTensorFamily_eq_zero {p : Prop}
    (h : p ∨ ∃ K, ∀ k, K ≤ k → φ k = 0) : p ∨ ∃ K, ∀ k, K ≤ k → rTensorFamily ιC φ k = 0 :=
  h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => rTensorFamily_eq_zero φ (hK k hk)⟩

/-- The extension of a family is additive in the family. -/
private theorem rTensorFamily_add
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B)) (n : ℕ) :
    rTensorFamily ιC (fun k => φ k + ψ k) n = rTensorFamily ιC φ n + rTensorFamily ιC ψ n :=
  MultilinearMap.ext_tmul fun a c => by
    simp only [rTensorFamily_tmul, _root_.add_apply, map_add, LinearMap.add_apply]

/-- The differential terms of the extension of a family on pure tensors: those of the family, and
the Leibniz expansion of $`\operatorname{dC}(c_1 \cdots c_n)`. -/
private theorem ungradedStasheffDiff_rTensorFamily_tmul (hC : IsUngradedDGAlgebra dC) (n : ℕ)
    (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffDiff (rTensorFamily ιC φ) (ungradedTensorDifferential dA dC) n
        (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffDiff φ dA n a) (List.ofFn c).prod +
        blockTensor ιC (φ n a) (dC (List.ofFn c).prod) := by
  rw [ungradedStasheffDiff_def, ungradedStasheffDiff_def, map_prod_ofFn_of_leibniz dC hC.map_mul,
    map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Updating a tuple of pure tensors at `l` by a pure tensor updates both factor tuples.
  have hu (x : A) (y : C) : Function.update (fun i => a i ⊗ₜ[R] c i) l (x ⊗ₜ[R] y) =
      fun i => Function.update a l x i ⊗ₜ[R] Function.update c l y i :=
    funext fun i => (Function.apply_update₂ (fun _ => (· ⊗ₜ[R] ·)) a c l x y i).symm
  rw [ungradedTensorDifferential_tmul, MultilinearMap.map_update_add, hu, hu, rTensorFamily_tmul,
    rTensorFamily_tmul, Function.update_eq_self, Function.update_eq_self]

/-- The product terms of the extension of a family on pure tensors: contracting adjacent pure
tensors multiplies adjacent entries of both factor tuples, and keeps the ordered product of the
{lean}`C` entries. -/
private theorem ungradedStasheffMul_rTensorFamily_tmul (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    ungradedStasheffMul (rTensorFamily ιC φ) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (ungradedStasheffMul φ n a) (List.ofFn c).prod := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ, ungradedStasheffMul_succ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [funext (Algebra.TensorProduct.contractNth_tmul (R := R) l.castSucc a c), rTensorFamily_tmul,
      List.prod_ofFn_contractNth]

/-- The products of the extensions of two families along the splits of {lean}`n` inputs, on pure
tensors: the extension of the products of the families. -/
private theorem sum_rTensorFamily_mul_rTensorFamily_tmul [Fintype Y'] [Fintype U]
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y' Y'' B)) (n : ℕ)
    (a : Fin n → A) (c : Fin n → C) :
    ∑ k : Fin (n + 1), rTensorFamily ιC φ k
        (fun l => (fun i => a i ⊗ₜ[R] c i) ⟨l, l.isLt.trans_le k.is_le⟩) *
      rTensorFamily ιC ψ (n - k)
        (fun l => (fun i => a i ⊗ₜ[R] c i) ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) =
      blockTensor ιC (∑ k : Fin (n + 1), φ k (fun l => a ⟨l, l.isLt.trans_le k.is_le⟩) *
        ψ (n - k) (fun l => a ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩)) (List.ofFn c).prod := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rTensorFamily_tmul, blockTensor_mul hιι hsum,
    List.prod_ofFn_mul_prod_ofFn (Nat.lt_succ_iff.mp k.isLt) c]

/-- *Right idempotents of the extension of a family.* If a family is compatible with right
idempotents {lean}`idemA` and {lean}`idemA'` and the idempotents of {lean}`C` are orthogonal, its
extension by the identity of {lean}`C` is compatible with the right idempotents
$`(\operatorname{idemA}(y), u)` and $`(\operatorname{idemA}'(y'), u')` of the generators
$`y \otimes u` and $`y' \otimes u'`, for the idempotents $`\iota_A(t) \otimes \iota_C(u)` of
$`A \otimes C`. -/
private theorem isRightIdemCompatibleFamily_rTensorFamily {T : Type*} {ιA : T → A}
    {idemA : Y → T} {idemA' : Y' → T} (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA')
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (rTensorFamily ιC φ) (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2)
      (fun p => (idemA p.1, p.2)) (fun p => (idemA' p.1, p.2)) where
  coeff_zero_eq_zero a {p q} h := by
    rw [Subsingleton.elim a fun i => (0 : Fin 0 → A) i ⊗ₜ[R] (0 : Fin 0 → C) i,
      rTensorFamily_tmul, blockTensor_apply, List.ofFn_zero, List.prod_nil, mul_one]
    by_cases hy : idemA p.1 = idemA' q.1
    · rw [hιo _ _ fun hu => h (Prod.ext hy hu), TensorProduct.tmul_zero]
    · rw [hφ.coeff_zero_eq_zero _ hy, TensorProduct.zero_tmul]
  coeff_update_last_mul n x p q := by
    set e := ιA (idemA' q.1) ⊗ₜ[R] ιC q.2
    -- Multiplying the last input on the right by `e` is a linear map in that input.
    have hupd (x : Fin (n + 1) → A ⊗[R] C) : Function.update x (Fin.last n) (x (Fin.last n) * e) =
        fun i => Function.update (fun _ => LinearMap.id) (Fin.last n)
          (LinearMap.mulRight R e) i (x i) := by
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp
      · simp [hi]
    have hpure (a : Fin (n + 1) → A) (c : Fin (n + 1) → C) :
        (fun i => Function.update (fun _ => LinearMap.id) (Fin.last n)
          (LinearMap.mulRight R e) i (a i ⊗ₜ[R] c i)) =
        fun i => Function.update a (Fin.last n) (a (Fin.last n) * ιA (idemA' q.1)) i ⊗ₜ[R]
          Function.update c (Fin.last n) (c (Fin.last n) * ιC q.2) i := by
      rw [← hupd]
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [e, Algebra.TensorProduct.tmul_mul_tmul]
      · simp [hi]
    have hext := MultilinearMap.ext_tmul
      (f := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        ((rTensorFamily ιC φ (n + 1)).compLinearMap
          (Function.update (fun _ => LinearMap.id) (Fin.last n) (LinearMap.mulRight R e))))
      (g := (Matrix.entryLinearMap R (B ⊗[R] C) p q).compMultilinearMap
        (rTensorFamily ιC φ (n + 1))) fun a c => by
      simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
        Matrix.entryLinearMap_apply, hpure, rTensorFamily_tmul, blockTensor_apply,
        hφ.coeff_update_last_mul, List.prod_ofFn_update_last_mul, mul_assoc, hιι]
    simpa [hupd] using congrArg (· x) hext

end Family

variable [Fintype Y] (P : TypeDAStructure dA dB ιB Y)

/-- The composite terms of $`P \otimes [I_C]` on pure tensors. -/
private theorem typeDAComp_rTensorFamily_tmul [Fintype U] (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (n : ℕ) (a : Fin n → A) (c : Fin n → C) :
    typeDAComp (rTensorFamily ιC P.coeff) n (fun i => a i ⊗ₜ[R] c i) =
      blockTensor ιC (typeDAComp P.coeff n a) (List.ofFn c).prod := by
  rw [typeDAComp_def, typeDAComp_def]
  exact sum_rTensorFamily_mul_rTensorFamily_tmul P.coeff hιι hsum P.coeff n a c

variable [Fintype U]

/-- *The structure relations of $`P \otimes [I_C]`.* On pure tensors the relation of length
{lean}`n` is the relation of {lean}`P` placed in the blocks of $`c_1 \cdots c_n`, plus twice the
Leibniz expansion of $`\operatorname{dC}(c_1 \cdots c_n)`, once from the differential of the
coefficients and once from the differential terms; it vanishes in characteristic two. Every term is
multilinear in the inputs, so the relation holds on all inputs. -/
private theorem rTensorFamily_stasheff [CharP R 2] (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) (n : ℕ)
    (x : Fin n → A ⊗[R] C) :
    typeDAComp (rTensorFamily ιC P.coeff) n x +
          (rTensorFamily ιC P.coeff n x).map (ungradedTensorDifferential dB dC) +
        ungradedStasheffDiff (rTensorFamily ιC P.coeff) (ungradedTensorDifferential dA dC) n x +
      ungradedStasheffMul (rTensorFamily ιC P.coeff) n x = 0 := by
  set F := rTensorFamily ιC P.coeff
  -- The relation as a multilinear map in the inputs.
  set Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A ⊗[R] C)
      (Matrix (Y × U) (Y × U) (B ⊗[R] C)) :=
    ∑ k : Fin (n + 1), (F k).mulSplit (F (n - k)) (by omega) +
        (ungradedTensorDifferential dB dC).mapMatrix.compMultilinearMap (F n) +
      ungradedStasheffDiffMultilinear F (ungradedTensorDifferential dA dC) n +
      ungradedStasheffMulMultilinear F n with hΦ
  have heval (x : Fin n → A ⊗[R] C) : Φ x =
      typeDAComp F n x + (F n x).map (ungradedTensorDifferential dB dC) +
        ungradedStasheffDiff F (ungradedTensorDifferential dA dC) n x +
      ungradedStasheffMul F n x := by
    simp only [hΦ, _root_.add_apply, _root_.sum_apply,
      MultilinearMap.mulSplit_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.mapMatrix_apply, ungradedStasheffDiffMultilinear_apply,
      ungradedStasheffMulMultilinear_apply, typeDAComp_def]
  have hzero : Φ = 0 := MultilinearMap.ext_tmul fun a c => by
    rw [heval, _root_.zero_apply, typeDAComp_rTensorFamily_tmul P hιι hsum,
      rTensorFamily_tmul, map_blockTensor hC hι, ungradedStasheffDiff_rTensorFamily_tmul _ hC,
      ungradedStasheffMul_rTensorFamily_tmul]
    -- The relation of `P` in the blocks of `c₁ ⋯ cₙ`, and the Leibniz term twice.
    calc _ = blockTensor ιC (typeDAComp P.coeff n a + (P.coeff n a).map dB +
            ungradedStasheffDiff P.coeff dA n a + ungradedStasheffMul P.coeff n a)
            (List.ofFn c).prod +
          (blockTensor ιC (P.coeff n a) (dC (List.ofFn c).prod) +
            blockTensor ιC (P.coeff n a) (dC (List.ofFn c).prod)) := by
          simp only [map_add, LinearMap.add_apply]
          abel
      _ = 0 := by
          rw [P.stasheff n a, map_zero, LinearMap.zero_apply, zero_add,
            add_self_eq_zero_of_charTwo R]
  rw [← heval, hzero, _root_.zero_apply]

variable [CharP R 2]

variable (ιC) in
/-- *The extension $`P \otimes [I_C]` of a type $`DA` bimodule by the identity of {lean}`C`.* For a
type $`DA` bimodule $`{}^B P_A` and a differential algebra {lean}`(C, dC)` whose idempotents
$`\iota_C(u)` are cycles summing to $`1`, over a ring of characteristic two, the type $`DA` bimodule
over $`B \otimes C` and $`A \otimes C` with the generators $`y \otimes u`, lying over the
idempotents $`\iota_B(\operatorname{idem}(y)) \otimes \iota_C(u)`, and the operations

$`\delta^1(y \otimes u, a_1 \otimes c_1, \ldots, a_n \otimes c_n) = \sum_{(y', u')} \delta^1(y, a_1, \ldots, a_n) \otimes \iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`

({forward}`TauCeti.TypeDAStructure.rTensor_coeff_tmul_apply`). This is the exterior tensor product
of {lean}`P` with the identity bimodule of {lean}`C`; for {lean}`P` the identity bimodule of
{lean}`A` it is the identity bimodule of $`A \otimes C`
({forward}`TauCeti.TypeDAStructure.rTensor_identity`). -/
noncomputable def rTensor (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0)
    (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    TypeDAStructure (ungradedTensorDifferential dA dC) (ungradedTensorDifferential dB dC)
      (fun su : S × U => ιB su.1 ⊗ₜ[R] ιC su.2) (Y × U) where
  idem p := (P.idem p.1, p.2)
  coeff := rTensorFamily ιC P.coeff
  idem_mul_coeff := idem_mul_rTensorFamily P.coeff hιι P.idem P.idem_mul_coeff
  coeff_mul_idem := rTensorFamily_mul_idem P.coeff hιι P.idem P.coeff_mul_idem
  stasheff := rTensorFamily_stasheff P hC hι hιι hsum

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff : (P.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC P.coeff :=
  (rfl)

@[simp]
theorem rTensor_idem (p : Y × U) : (P.rTensor ιC hC hι hιι hsum).idem p = (P.idem p.1, p.2) :=
  (rfl)

/-- *The operations of $`P \otimes [I_C]` on pure tensors*:
$`\delta^1(y \otimes u, a_1 \otimes c_1, \ldots, a_n \otimes c_n)` has the coefficient
$`\delta^1(y, a)(y') \otimes \iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')` at $`y' \otimes u'`.
-/
@[simp]
theorem rTensor_coeff_tmul_apply (n : ℕ) (a : Fin n → A) (c : Fin n → C) (p q : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      P.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The block matrix of $`P \otimes [I_C]` on pure tensors $`a_i \otimes c_i`: its entry from
$`y \otimes u` to $`y' \otimes u'` between the cut points $`x \le x'` is the entry of the block
matrix of {lean}`P`, tensored with $`\iota_C(u) \cdot c_{x+1} \cdots c_{x'} \cdot \iota_C(u')`. -/
theorem blockMatrix_rTensor_tmul_apply {n : ℕ} (a : Fin n → A) (c : Fin n → C)
    (x x' : Fin (n + 1)) (p p' : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).blockMatrix (fun i => a i ⊗ₜ[R] c i) x x' p p' =
      P.blockMatrix a x x' p.1 p'.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn fun l : Fin ((x' : ℕ) - x) =>
        c ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩).prod * ιC p'.2) := by
  by_cases h : (x : ℕ) ≤ x'
  · rw [blockMatrix_apply_of_le _ _ h, blockMatrix_apply_of_le _ _ h, rTensor_coeff_tmul_apply]
  · rw [blockMatrix_apply_of_lt _ _ (not_le.mp h), blockMatrix_apply_of_lt _ _ (not_le.mp h),
      Matrix.zero_apply, Matrix.zero_apply, TensorProduct.zero_tmul]

/-- *The operation $`\delta^1_1` of $`P \otimes [I_C]`*: from $`y \otimes u` to $`y' \otimes u'` it
is $`\delta^1_1(y)(y') \otimes \iota_C(u) \cdot \iota_C(u')`. -/
theorem rTensor_coeff_zero_apply (a : Fin 0 → A ⊗[R] C) (p q : Y × U) :
    (P.rTensor ιC hC hι hιι hsum).coeff 0 a p q = P.coeff 0 0 p.1 q.1 ⊗ₜ[R] (ιC p.2 * ιC q.2) := by
  rw [Subsingleton.elim a fun i => (0 : Fin 0 → A) i ⊗ₜ[R] (0 : Fin 0 → C) i,
    rTensor_coeff_tmul_apply, List.ofFn_zero, List.prod_nil, mul_one]

/-- The operations of $`P \otimes [I_C]` of arity {lean}`n` vanish when those of {lean}`P` do; in
particular $`P \otimes [I_C]` can be boxed with every type $`D` structure when the operations of
{lean}`P` vanish from some arity on. -/
theorem rTensor_coeff_eq_zero {n : ℕ} (h : P.coeff n = 0) :
    (P.rTensor ιC hC hι hιι hsum).coeff n = 0 := by
  rw [rTensor_coeff, rTensorFamily_eq_zero _ h]

variable {P} in
/-- *Right idempotents of $`P \otimes [I_C]`.* If {lean}`P` is compatible with right idempotents
{lean}`idemA` and the idempotents of {lean}`C` are orthogonal, then $`P \otimes [I_C]` is compatible
with the right idempotents $`(\operatorname{idemA}(y), u)` of its generators $`y \otimes u`, for the
idempotents $`\iota_A(t) \otimes \iota_C(u)` of $`A \otimes C`. -/
theorem IsRightIdemCompatible.rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.rTensor ιC hC hι hιι hsum).IsRightIdemCompatible
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2)) :=
  isRightIdemCompatibleFamily_rTensorFamily P.coeff hP hιι hιo

variable {P} in
/-- *Strict unitality of $`P \otimes [I_C]`.* If {lean}`P` is strictly unital for right idempotents
{lean}`idemA` and the idempotents of {lean}`C` are orthogonal, then $`P \otimes [I_C]` is strictly
unital for the right idempotents $`(\operatorname{idemA}(y), u)` of its generators $`y \otimes u`
and the idempotents $`\iota_A(t) \otimes \iota_C(v)` of $`A \otimes C`. The operation
$`\delta^1_2(y \otimes u, \iota_A(t) \otimes \iota_C(v))` has the coefficient
$`\delta^1_2(y, \iota_A(t))(y') \otimes \iota_C(u) \cdot \iota_C(v) \cdot \iota_C(u')` at
$`y' \otimes u'`, and the operations with at least two inputs vanish when one input is
$`\iota_A(t) \otimes \iota_C(v)`. -/
theorem IsStrictlyUnital.rTensor [DecidableEq Y] [DecidableEq U] {T : Type*} [DecidableEq T]
    {ιA : T → A} {idemA : Y → T} (hPu : P.IsStrictlyUnital ιA idemA)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (P.rTensor ιC hC hι hιι hsum).IsStrictlyUnital (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2)
      (fun p => (idemA p.1, p.2)) where
  coeff_one_apply := by
    rintro ⟨t, v⟩ ⟨y, u⟩ ⟨y', u'⟩
    have hx : (fun _ : Fin 1 => ιA t ⊗ₜ[R] ιC v) =
        fun i => (fun _ : Fin 1 => ιA t) i ⊗ₜ[R] (fun _ : Fin 1 => ιC v) i :=
      rfl
    simp only [hx, rTensor_coeff_tmul_apply, hPu.coeff_one_apply, rTensor_idem, Prod.mk.injEq,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    by_cases hy : y = y' ∧ idemA y = t
    · rw [ite_eq_left hy]
      by_cases hu : u = v ∧ v = u'
      · obtain ⟨rfl, rfl⟩ := hu
        rw [hιι, hιι, ite_eq_left ⟨⟨hy.1, rfl⟩, hy.2, rfl⟩]
      · rw [ite_eq_right fun h => hu ⟨h.2.2, h.2.2.symm.trans h.1.2⟩]
        rcases not_and_or.mp hu with h | h
        · rw [hιo _ _ h, zero_mul, TensorProduct.tmul_zero]
        · rw [mul_assoc, hιo _ _ h, mul_zero, TensorProduct.tmul_zero]
    · rw [ite_eq_right hy, TensorProduct.zero_tmul, ite_eq_right fun h => hy ⟨h.1.1, h.2.1⟩]
  coeff_eq_zero {n} hn x i s hi := by
    -- The operations of `P ⊗ [I_C]` are `P.coeff n` tensored with the product in `C`, and
    -- `P.coeff n` vanishes when its input `i` is `ιA s.1`.
    rw [rTensor_coeff, rTensorFamily, LinearMap.compMultilinearMap_apply,
      MultilinearMap.tensorMap_apply_eq_zero _ (fun a ha => hPu.coeff_eq_zero hn a i s.1 ha) hi,
      map_zero]

end RTensor

/-! ### The box tensor product with a type $`DD` structure -/

section BoxTensorTypeDD

variable [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] {T : Type*} [DecidableEq T]
  {ιA : T → A} {idemA : Y → T} (P : TypeDAStructure dA dB ιB Y) {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDDStructure dA dC ιA ιC X)

/-- The generators $`(y \otimes u) \otimes x` of $`(P \otimes [I_C]) \boxtimes_I N` are the
generators $`y \otimes x` with matching idempotents of {lean}`A`, the idempotent $`u` of {lean}`C`
being that of $`x`. -/
def boxTensorTypeDDEquiv :
    {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2} ≃
      {p : Y × X // idemA p.1 = (N.idem p.2).1} where
  toFun p := ⟨(p.val.1.1, p.val.2), congrArg Prod.fst p.property⟩
  invFun p := ⟨((p.val.1, (N.idem p.val.2).2), p.val.2), Prod.ext p.property rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.snd p.property).symm) rfl)
  right_inv _ := rfl

omit [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] [DecidableEq T] [DecidableEq X] in
@[simp]
theorem coe_boxTensorTypeDDEquiv_apply
    (p : {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}) :
    (boxTensorTypeDDEquiv N p : Y × X) = (p.val.1.1, p.val.2) :=
  (rfl)

omit [Fintype Y] [Fintype U] [DecidableEq U] [CharP R 2] [DecidableEq T] [DecidableEq X] in
@[simp]
theorem coe_boxTensorTypeDDEquiv_symm_apply (p : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    ((boxTensorTypeDDEquiv N).symm p : (Y × U) × X) = ((p.val.1, (N.idem p.val.2).2), p.val.2) :=
  (rfl)

/-- *The box tensor product $`P \boxtimes N` of a type $`DA` bimodule with a type $`DD` structure.*
For a type $`DA` bimodule $`{}^B P_A` compatible with right idempotents {lean}`idemA`, and a type
$`DD` structure {lean}`N` over {lean}`A` and {lean}`C` ({name}`TauCeti.TypeDDStructure`), with
orthogonal idempotents on both sides and those of {lean}`C` cycles summing to $`1`, over a ring of
characteristic two: the type $`DD` structure over {lean}`B` and {lean}`C` on the generators
$`y \otimes x` with matching idempotents $`\operatorname{idemA}(y) = \operatorname{idem}(x)_1` of
{lean}`A`. It is the box tensor product over the idempotents of $`A \otimes C`
({name}`TauCeti.TypeDAStructure.boxTensorTypeD`) of the extension $`P \otimes [I_C]`
({name}`TauCeti.TypeDAStructure.rTensor`) with {lean}`N`, as a type $`D` structure over
$`A \otimes C`; the generator $`y \otimes x` lies over the idempotent
$`\iota_B(\operatorname{idem}(y)) \otimes \iota_C(\operatorname{idem}(x)_2)`. It is defined when
{lean}`N` is bounded or the operations of {lean}`P` vanish from some arity on. When {lean}`P` and
{lean}`N` are the bimodules of bordered three-manifolds, the type $`DD` bimodule of the manifold
glued along a boundary component is homotopy equivalent to $`P \boxtimes N` by the pairing theorem
of Lipshitz, Ozsváth and Thurston, which this file does not prove. -/
noncomputable def boxTensorTypeDD (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
    (hsum : ∑ u, ιC u = 1) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDDStructure dB dC ιB ιC {p : Y × X // idemA p.1 = (N.idem p.2).1} :=
  ((P.rTensor ιC hC hι hιι hsum).boxTensorTypeD N (hP.rTensor hιo)
    (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) (hdB.tensorProduct hC)
    (h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩)).reindex
    (boxTensorTypeDDEquiv N)

variable {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0}
  {hιι : ∀ u, ιC u * ιC u = ιC u} {hsum : ∑ u, ιC u = 1} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}
  {h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0}

/-- The generator $`y \otimes x` of $`P \boxtimes N` lies over the idempotent
$`\iota_B(\operatorname{idem}(y)) \otimes \iota_C(\operatorname{idem}(x)_2)`. -/
@[simp]
theorem boxTensorTypeDD_idem (p : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idem p =
      (P.idem p.val.1, (N.idem p.val.2).2) := by
  rw [boxTensorTypeDD, TypeDStructure.reindex_idem, boxTensorTypeD_idem, rTensor_idem]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- *The coefficients of $`P \boxtimes N`* are those of the box tensor product of $`P \otimes [I_C]`
with {lean}`N`, at the generators $`(y \otimes \operatorname{idem}(x)_2) \otimes x`. -/
@[simp]
theorem boxTensorTypeDD_coeff (p q : {p : Y × X // idemA p.1 = (N.idem p.2).1}) :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).coeff p q =
      (P.rTensor ιC hC hι hιι hsum).boxCoeff N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDD, TypeDStructure.reindex_coeff, boxTensorTypeD_coeff]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- *Boundedness of $`P \boxtimes N`.* If the coefficients of {lean}`N` strictly increase a height
on its generators and those of $`\delta^1_1` of {lean}`P` strictly increase a height on its
generators, then the type $`DD` structure $`P \boxtimes N` is bounded. -/
theorem isBounded_boxTensorTypeDD_of_lt [DecidableEq Y] (g : Y → ℕ)
    (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') (k : X → ℕ)
    (hk : ∀ x x', N.coeff x x' ≠ 0 → k x < k x') :
    (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).IsBounded := by
  -- The operation `δ¹₁` of `P ⊗ [I_C]` from `y ⊗ u` to `y' ⊗ u'` is `δ¹₁(y) y' ⊗ ιC u * ιC u'`.
  have hg' (a : Fin 0 → A ⊗[R] C) (p q : Y × U)
      (hpq : (P.rTensor ιC hC hι hιι hsum).coeff 0 a p q ≠ 0) : g p.1 < g q.1 := by
    rw [rTensor_coeff_zero_apply] at hpq
    exact hg _ _ _ fun h0 => hpq (by rw [h0, TensorProduct.zero_tmul])
  refine TypeDStructure.isBounded_of_lt _
    (fun p => (univ.sup (fun p : Y × U => g p.1) + 1) * k p.val.2 + g p.val.1) fun p q hpq => ?_
  rw [boxTensorTypeDD_coeff] at hpq
  exact (P.rTensor ιC hC hι hιι hsum).lt_of_boxCoeff_ne_zero N (fun p => g p.1)
    (fun a p q => hg' a p q) k hk hpq

end BoxTensorTypeDD

/-! ### Homotopy invariance in the type $`DD` structure -/

section Invariance

variable [Fintype Y] [Fintype U] [CharP R 2] {T : Type*}
  {ιA : T → A} (idemA : Y → T) (P : TypeDAStructure dA dB ιB Y) (hC : IsUngradedDGAlgebra dC)
  (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
  {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  (N : TypeDDStructure dA dC ιA ιC X) (N' : TypeDDStructure dA dC ιA ιC X')

/-- The *morphism $`P \boxtimes F`* from $`P \boxtimes N` to $`P \boxtimes N'` induced by a matrix
{lean}`F` from a type $`DD` structure {lean}`N` to a type $`DD` structure {lean}`N'` over {lean}`A`
and {lean}`C`: the morphism $`(P \otimes [I_C]) \boxtimes_I F`
({name}`TauCeti.TypeDAStructure.boxTensorMorphism`) of the box tensor products over the idempotents
of $`A \otimes C`, on the generators $`y \otimes x` with
$`\operatorname{idemA}(y) = \operatorname{idem}(x)_1`, relabelled as for
{name}`TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def boxTensorTypeDDMorphism (F : Matrix X X' (A ⊗[R] C)) :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y × X' // idemA q.1 = (N'.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (boxTensorTypeDDEquiv N) (boxTensorTypeDDEquiv N')
    ((P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N N' F)

/-- *The coefficients of $`P \boxtimes F`* are those of $`(P \otimes [I_C]) \boxtimes F`, at the
generators $`(y \otimes \operatorname{idem}(x)_2) \otimes x`. -/
@[simp]
theorem boxTensorTypeDDMorphism_apply (F : Matrix X X' (A ⊗[R] C))
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y × X' // idemA q.1 = (N'.idem q.2).1}) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F p q =
      (P.rTensor ιC hC hι hιι hsum).boxMorphism N N' F ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N'.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

variable [DecidableEq U] [DecidableEq T] {idemA P N N' hC hι hιι hsum}
  {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}

/-- $`P \boxtimes N` is the box tensor product over the idempotents of $`A \otimes C` of
$`P \otimes [I_C]` with {lean}`N`, relabelled along
{name}`TauCeti.TypeDAStructure.boxTensorTypeDDEquiv`. -/
theorem boxTensorTypeDD_eq_reindex (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h =
      ((P.rTensor ιC hC hι hιι hsum).boxTensorTypeD N (hP.rTensor hιo)
        (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo) (hdB.tensorProduct hC)
        (h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩)).reindex
        (boxTensorTypeDDEquiv N) :=
  (rfl)

/-- *$`P \boxtimes F` is a morphism* from $`P \boxtimes N` to $`P \boxtimes N'`. -/
theorem boxTensorTypeDDMorphism_mem_morphisms
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (F : Matrix X X' (A ⊗[R] C)) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo h') := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms _ _ _ _ _ F

/-- *$`P \boxtimes id = id` for a strictly unital bimodule*: the morphism induced by the identity
morphism of {lean}`N` is the identity morphism of $`P \boxtimes N`. -/
theorem IsStrictlyUnital.boxTensorTypeDDMorphism_idMorphism [DecidableEq Y]
    (hPu : P.IsStrictlyUnital ιA idemA) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N N.idMorphism =
      (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism := by
  rw [boxTensorTypeDD_eq_reindex, TypeDStructure.idMorphism_reindex, boxTensorTypeDDMorphism,
    (hPu.rTensor hιo).boxTensorMorphism_idMorphism]

/-- *$`P \boxtimes -` commutes with the differential of morphisms, for a bounded bimodule.* If the
operations $`\delta^1_{k+1}` of {lean}`P` vanish for $`k \ge K`, then for every morphism {lean}`F`
from {lean}`N` to {lean}`N'` the differential of $`P \boxtimes F` is $`P \boxtimes \partial F`. In
particular $`P \boxtimes F` is a homomorphism when {lean}`F` is. -/
theorem morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F) =
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N'
        (TypeDStructure.morphismDifferential N N' F) := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex,
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_of_coeff_eq_zero _ _ _ _ _
      (fun k hk => P.rTensor_coeff_eq_zero (hPK k hk)) hF,
    boxTensorTypeDDMorphism]

/-- *$`P \boxtimes -` commutes with the differential of morphisms, for bounded type $`DD`
structures.* If heights on the generators of {lean}`N` and of {lean}`N'` strictly increase along
their nonzero coefficients, then for every morphism {lean}`F` from {lean}`N` to {lean}`N'` the
differential of $`P \boxtimes F` is $`P \boxtimes \partial F`, whatever the operations of {lean}`P`.
-/
theorem morphismDifferential_boxTensorTypeDDMorphism_of_lt
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h' : N'.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : X → ℕ)
    (hg : ∀ x y, N.coeff x y ≠ 0 → g x < g y) (g' : X' → ℕ)
    (hg' : ∀ x y, N'.coeff x y ≠ 0 → g' x < g' y) {F : Matrix X X' (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N') :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N' hP hιA hdB hC hι hιι hsum hιo h')
        (P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F) =
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N'
        (TypeDStructure.morphismDifferential N N' F) := by
  rw [boxTensorTypeDD_eq_reindex, boxTensorTypeDD_eq_reindex, boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex,
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_of_lt _ _ _ _ _ g hg g' hg'
      hF,
    boxTensorTypeDDMorphism]

/-- The core of the homotopy invariance theorems: relabelling the homotopy invariance of the box
tensor product {lean}`Q` of $`P \otimes [I_C]` with {lean}`N` over the idempotents of
$`A \otimes C`. -/
private theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq
    [DecidableEq Y] (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    {Q : TypeDStructure (ungradedTensorDifferential dB dC) (fun su : S × U => ιB su.1 ⊗ₜ[R] ιC su.2)
      {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}}
    (hQ : P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h = Q.reindex (boxTensorTypeDDEquiv N))
    {F : Matrix X X' (A ⊗[R] C)} {G : Matrix X' X (A ⊗[R] C)}
    {L : Matrix {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2}
      {p : (Y × U) × X // (idemA p.1.1, p.1.2) = N.idem p.2} (B ⊗[R] C)}
    (hL : L ∈ TypeDStructure.morphisms Q Q)
    (hkey : (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N N' F *
          (P.rTensor ιC hC hι hιι hsum).boxTensorMorphism (fun p => (idemA p.1, p.2)) N' N G +
        Q.idMorphism = TypeDStructure.morphismDifferential Q Q L) :
    ∃ L ∈ TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h) L := by
  refine ⟨Matrix.reindex (boxTensorTypeDDEquiv N) (boxTensorTypeDDEquiv N) L, ?_, ?_⟩
  · rw [hQ, TypeDStructure.reindex_mem_morphisms_reindex_iff]
    exact hL
  · rw [hQ, TypeDStructure.morphismDifferential_reindex, ← hkey,
      TypeDStructure.idMorphism_reindex, boxTensorTypeDDMorphism, boxTensorTypeDDMorphism]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_add,
      Pi.add_apply]

/-- *Homotopy invariance of the box tensor product of a bounded type $`DA` bimodule with a type
$`DD` structure, in the type $`DD` structure.* Over a ring of characteristic two, let {lean}`P` be
strictly unital and compatible with right idempotents {lean}`idemA`, the idempotents of {lean}`A`
and of {lean}`C` orthogonal, those of {lean}`C` cycles summing to $`1`, and the operations
$`\delta^1_{k+1}` of {lean}`P` vanish for $`k \ge K`. Let {lean}`F` from {lean}`N` to {lean}`N'` and
{lean}`G` from {lean}`N'` to {lean}`N` be homomorphisms of type $`DD` structures, and {lean}`H` a
morphism with $`\partial H = F \cdot G + id`. Then $`(P \boxtimes F) \cdot (P \boxtimes G)` is
homotopic to the identity of $`P \boxtimes N`:

$`(P \boxtimes F) \cdot (P \boxtimes G) + id = \partial L`

for a morphism $`L` from $`P \boxtimes N` to itself. Together with the same statement for
$`G \cdot F`, and with $`P \boxtimes F` and $`P \boxtimes G` homomorphisms
({name}`TauCeti.TypeDAStructure.morphismDifferential_boxTensorTypeDDMorphism_of_coeff_eq_zero`), a
homotopy equivalence from {lean}`N` to {lean}`N'` induces one from $`P \boxtimes N` to
$`P \boxtimes N'`. -/
theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_coeff_eq_zero
    [DecidableEq Y] (hPu : P.IsStrictlyUnital ιA idemA) {K : ℕ}
    (hPK : ∀ k, K ≤ k → P.coeff k = 0) {F : Matrix X X' (A ⊗[R] C)}
    {G : Matrix X' X (A ⊗[R] C)} {H : Matrix X X (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    ∃ L ∈ TypeDStructure.morphisms
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)).idMorphism =
      TypeDStructure.morphismDifferential
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩))
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo (Or.inr ⟨K, hPK⟩)) L := by
  set P' := P.rTensor ιC hC hι hιι hsum
  have hPK' : ∀ k, K ≤ k → P'.coeff k = 0 := fun k hk => P.rTensor_coeff_eq_zero (hPK k hk)
  exact exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq
    (Or.inr ⟨K, hPK⟩) (boxTensorTypeDD_eq_reindex _)
    (Submodule.add_mem _ (P'.submatrix_boxCompHomotopy_mem_morphisms _ _ _ _ _ F G)
      (P'.boxTensorMorphism_mem_morphisms _ _ _ _ _ H))
    (P'.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_coeff_eq_zero (hPu.rTensor hιo)
      _ _ _ _ hPK' hF hF' hG hG' hH hH')

/-- *Homotopy invariance of the box tensor product of a type $`DA` bimodule with bounded type $`DD`
structures, in the type $`DD` structure.* Over a ring of characteristic two, let {lean}`P` be
strictly unital and compatible with right idempotents {lean}`idemA`, the idempotents of {lean}`A`
and of {lean}`C` orthogonal, those of {lean}`C` cycles summing to $`1`, and heights on the
generators of {lean}`N` and of {lean}`N'` strictly increase along their nonzero coefficients. Let
{lean}`F` from {lean}`N` to {lean}`N'` and {lean}`G` from {lean}`N'` to {lean}`N` be homomorphisms
of type $`DD` structures, and {lean}`H` a morphism with $`\partial H = F \cdot G + id`. Then

$`(P \boxtimes F) \cdot (P \boxtimes G) + id = \partial L`

for a morphism $`L` from $`P \boxtimes N` to itself, whatever the operations of {lean}`P`. -/
theorem exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_lt
    [DecidableEq Y] (hPu : P.IsStrictlyUnital ιA idemA)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (g : X → ℕ)
    (hg : ∀ x y, N.coeff x y ≠ 0 → g x < g y) (g' : X' → ℕ)
    (hg' : ∀ x y, N'.coeff x y ≠ 0 → g' x < g' y) {F : Matrix X X' (A ⊗[R] C)}
    {G : Matrix X' X (A ⊗[R] C)} {H : Matrix X X (A ⊗[R] C)}
    (hF : F ∈ TypeDStructure.morphisms N N')
    (hF' : TypeDStructure.morphismDifferential N N' F = 0)
    (hG : G ∈ TypeDStructure.morphisms N' N)
    (hG' : TypeDStructure.morphismDifferential N' N G = 0)
    (hH : H ∈ TypeDStructure.morphisms N N)
    (hH' : TypeDStructure.morphismDifferential N N H = F * G + N.idMorphism) :
    ∃ L ∈ TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h),
      P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N N' F *
          P.boxTensorTypeDDMorphism idemA hC hι hιι hsum N' N G +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h).idMorphism =
      TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo h) L := by
  set P' := P.rTensor ιC hC hι hιι hsum
  have hN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0 :=
    h.imp_right fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩
  exact exists_boxTensorTypeDDMorphism_mul_boxTensorTypeDDMorphism_add_idMorphism_of_eq h
    (boxTensorTypeDD_eq_reindex h)
    (Submodule.add_mem _ (P'.submatrix_boxCompHomotopy_mem_morphisms _ _ _ hN hN F G)
      (P'.boxTensorMorphism_mem_morphisms _ _ _ hN hN H))
    (P'.boxTensorMorphism_mul_boxTensorMorphism_add_idMorphism_of_lt (hPu.rTensor hιo) _ _ _ _
      g hg g' hg' hF hF' hG hG' hH hH')

end Invariance

/-! ### The identity bimodule is a unit -/

section Identity

variable [Fintype U] [CharP R 2] {T : Type*} [Fintype T] {ιA : T → A}

/-- *$`[I_A] \otimes [I_C] = [I_{A \otimes C}]`.* The extension of the identity bimodule of
{lean}`A` by the identity of {lean}`C` is the identity bimodule of $`A \otimes C`, for its
idempotents $`\iota_A(t) \otimes \iota_C(u)`: both have the generators $`t \otimes u`, and their
single operation $`\delta^1_2` has the coefficient
$`\iota_A(t) \cdot a \cdot \iota_A(t') \otimes \iota_C(u) \cdot c \cdot \iota_C(u')` from
$`t \otimes u` to $`t' \otimes u'` at the input $`a \otimes c`. -/
theorem rTensor_identity (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    (identity ιA hdA hιA hιAι hsumA).rTensor ιC hC hι hιι hsum =
      identity (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (hdA.tensorProduct hC)
        (fun tu : T × U => ungradedTensorDifferential_tmul_eq_zero (hιA tu.1) (hι tu.2))
        (fun tu : T × U => (IsIdempotentElem.tmul (hιAι tu.1) (hιι tu.2)).eq)
        (Algebra.TensorProduct.sum_tmul_eq_one hsumA hsum) := by
  refine TypeDAStructure.ext (funext fun p => by rw [rTensor_idem, identity_idem, identity_idem])
    (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  ext p q
  rw [rTensor_coeff_tmul_apply]
  rcases eq_or_ne n 1 with rfl | hn
  · simp [Algebra.TensorProduct.tmul_mul_tmul]
  · rw [identity_coeff_eq_zero _ _ _ _ hn, identity_coeff_eq_zero _ _ _ _ hn]
    simp

variable [DecidableEq U] [DecidableEq T] {X : Type*} [Fintype X] [DecidableEq X]

/-- *$`[I] \boxtimes N` is {lean}`N`.* For the identity bimodule $`[I]` of {lean}`A`
({name}`TauCeti.TypeDAStructure.identity`), whose idempotents are orthogonal cycles summing to $`1`,
and a type $`DD` structure {lean}`N` over {lean}`A` and {lean}`C`, the generators of
$`[I] \boxtimes N` are the pairs $`\operatorname{idem}(x)_1 \otimes x`, identified with the
generators $`x` of {lean}`N` by $`p \mapsto p_2`, and this identification carries the coefficients
of $`[I] \boxtimes N` to those of {lean}`N`. It also carries the idempotents
({forward}`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_idem`), so it is an isomorphism of type
$`DD` structures. -/
theorem boxTensorTypeDD_identity_coeff (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) (N : TypeDDStructure dA dC ιA ιC X)
    (p q : {p : T × X // id p.1 = (N.idem p.2).1}) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).coeff p q =
      N.coeff p.val.2 q.val.2 := by
  rw [boxTensorTypeDD_coeff, rTensor_identity hdA hιA hιAι hsumA hC hι hιι hsum,
    boxCoeff_identity (hdA.tensorProduct hC)
      (fun tu : T × U => ungradedTensorDifferential_tmul_eq_zero (hιA tu.1) (hι tu.2))
      (fun tu : T × U => (IsIdempotentElem.tmul (hιAι tu.1) (hιι tu.2)).eq)
      (Algebra.TensorProduct.sum_tmul_eq_one hsumA hsum)
      (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιAo hιo),
    ite_eq_left ⟨Prod.ext p.property rfl, Prod.ext q.property rfl⟩]

/-- The idempotent of a generator $`\operatorname{idem}(x)_1 \otimes x` of $`[I] \boxtimes N` is the
idempotent of $`x`.
-/
theorem boxTensorTypeDD_identity_idem (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) (N : TypeDDStructure dA dC ιA ιC X)
    (p : {p : T × X // id p.1 = (N.idem p.2).1}) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).idem p =
      N.idem p.val.2 := by
  rw [boxTensorTypeDD_idem, identity_idem]
  exact Prod.ext p.property rfl

end Identity

/-! ### Extending morphisms by the identity of the second algebra -/

section MorphismRTensor

variable [Fintype Y] [Fintype Y'] (P : TypeDAStructure dA dB ιB Y)
  (P' : TypeDAStructure dA dB ιB Y')
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))
  [Fintype U] [CharP R 2]

/-- *The differential of morphisms of an extended family.* On pure tensors the differential of
morphisms of the extension of {lean}`φ`, from $`P \otimes [I_C]` to $`P' \otimes [I_C]`, is the
differential of morphisms of {lean}`φ` placed in the blocks of $`c_1 \cdots c_n`, plus twice the
Leibniz expansion of $`\operatorname{dC}(c_1 \cdots c_n)`, once from the differential of the
coefficients and once from the differential terms; it vanishes in characteristic two. Both sides are
multilinear in the inputs, so they agree on all inputs. -/
private theorem morphismDifferential_rTensorFamily (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) (n : ℕ)
    (x : Fin n → A ⊗[R] C) :
    (P.rTensor ιC hC hι hιι hsum).morphismDifferential (P'.rTensor ιC hC hι hιι hsum)
        (rTensorFamily ιC φ) n x =
      rTensorFamily ιC (morphismDifferentialMultilinear P P' φ) n x := by
  rw [← morphismDifferentialMultilinear_apply]
  refine DFunLike.congr_fun (MultilinearMap.ext_tmul fun a c => ?_) x
  rw [morphismDifferentialMultilinear_apply, rTensorFamily_tmul,
    morphismDifferentialMultilinear_apply]
  -- The differential of morphisms of `φ` in the blocks of `c₁ ⋯ cₙ`, and the Leibniz term twice.
  calc _ = blockTensor ιC (P.morphismDifferential P' φ n a) (List.ofFn c).prod +
        (blockTensor ιC (φ n a) (dC (List.ofFn c).prod) +
          blockTensor ιC (φ n a) (dC (List.ofFn c).prod)) := by
        rw [morphismDifferential_def, morphismDifferential_def, Finset.sum_add_distrib,
          Finset.sum_add_distrib, rTensor_coeff, rTensor_coeff,
          sum_rTensorFamily_mul_rTensorFamily_tmul P.coeff hιι hsum φ,
          sum_rTensorFamily_mul_rTensorFamily_tmul φ hιι hsum P'.coeff, rTensorFamily_tmul,
          map_blockTensor hC hι, ungradedStasheffDiff_rTensorFamily_tmul φ hC,
          ungradedStasheffMul_rTensorFamily_tmul]
        simp only [map_add, LinearMap.add_apply]
        abel
    _ = _ := by rw [add_self_eq_zero_of_charTwo R, add_zero]

end MorphismRTensor

end TypeDAStructure

namespace TypeDAHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S U : Type*} {ιB : S → B}
  {ιC : U → C} {Y Y' Y'' : Type*} [Fintype Y] [Fintype Y'] [Fintype Y''] [Fintype U] [CharP R 2]
  {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''}

open TypeDAStructure (rTensorFamily rTensorFamily_tmul blockTensor_apply
  or_exists_rTensorFamily_eq_zero)

section RTensor

variable (ιC) in
/-- *The extension $`f \otimes [I_C]` of a homomorphism of type $`DA` bimodules by the identity of
{lean}`C`*, a homomorphism from $`P \otimes [I_C]` to $`P' \otimes [I_C]`
({name}`TauCeti.TypeDAStructure.rTensor`) with the coefficients

$`(f \otimes [I_C])^1(y \otimes u, a_1 \otimes c_1, \ldots, a_n \otimes c_n) = \sum_{(y', u')} f^1(y, a_1, \ldots, a_n) \otimes \iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`

({forward}`TauCeti.TypeDAHom.rTensor_coeff_tmul_apply`). -/
noncomputable def rTensor (f : TypeDAHom P P') (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    TypeDAHom (P.rTensor ιC hC hι hιι hsum) (P'.rTensor ιC hC hι hιι hsum) where
  coeff := rTensorFamily ιC f.coeff
  idem_mul_coeff := TypeDAStructure.idem_mul_rTensorFamily f.coeff hιι P.idem f.idem_mul_coeff
  coeff_mul_idem := TypeDAStructure.rTensorFamily_mul_idem f.coeff hιι P'.idem f.coeff_mul_idem
  morphismDifferential_eq_zero n x := by
    have h0 : TypeDAStructure.morphismDifferentialMultilinear P P' f.coeff = fun _ => 0 :=
      funext fun k => MultilinearMap.ext fun a => by
        rw [TypeDAStructure.morphismDifferentialMultilinear_apply, f.morphismDifferential_eq_zero,
          _root_.zero_apply]
    rw [TypeDAStructure.morphismDifferential_rTensorFamily, h0,
      TypeDAStructure.rTensorFamily_eq_zero _ rfl, _root_.zero_apply]

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff (f : TypeDAHom P P') :
    (f.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC f.coeff :=
  (rfl)

/-- *The coefficients of $`f \otimes [I_C]` on pure tensors*: from $`y \otimes u` to
$`y' \otimes u'`, the coefficient of {lean}`f` from $`y` to $`y'` tensored with
$`\iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`. -/
@[simp]
theorem rTensor_coeff_tmul_apply (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A) (c : Fin n → C)
    (p : Y × U) (q : Y' × U) :
    (f.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      f.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The coefficients of $`f \otimes [I_C]` of arity {lean}`n` vanish when those of {lean}`f` do. -/
theorem rTensor_coeff_eq_zero {f : TypeDAHom P P'} {n : ℕ} (h : f.coeff n = 0) :
    (f.rTensor ιC hC hι hιι hsum).coeff n = 0 :=
  TypeDAStructure.rTensorFamily_eq_zero _ h

/-- *Right idempotents of $`f \otimes [I_C]`.* If the coefficients of {lean}`f` are compatible with
right idempotents {lean}`idemA` and {lean}`idemA'` and the idempotents of {lean}`C` are orthogonal,
then those of $`f \otimes [I_C]` are compatible with the right idempotents
$`(\operatorname{idemA}(y), u)` and $`(\operatorname{idemA}'(y'), u')` of the generators
$`y \otimes u` and $`y' \otimes u'`, for the idempotents $`\iota_A(t) \otimes \iota_C(u)` of
$`A \otimes C`. -/
theorem isRightIdemCompatibleFamily_rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    {idemA' : Y' → T} {f : TypeDAHom P P'}
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (f.rTensor ιC hC hι hιι hsum).coeff
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)) :=
  TypeDAStructure.isRightIdemCompatibleFamily_rTensorFamily f.coeff hf hιι hιo

/-- *Extending by the identity of {lean}`C` respects composites*: $`(g \circ f) \otimes [I_C]` is
$`(g \otimes [I_C]) \circ (f \otimes [I_C])`. -/
theorem rTensor_comp (hdB : IsUngradedDGAlgebra dB) (g : TypeDAHom P' P'') (f : TypeDAHom P P') :
    (g.comp f hdB).rTensor ιC hC hι hιι hsum =
      (g.rTensor ιC hC hι hιι hsum).comp (f.rTensor ιC hC hι hιι hsum) (hdB.tensorProduct hC) := by
  refine TypeDAHom.ext (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  rw [comp_coeff_apply, rTensor_coeff, rTensorFamily_tmul, comp_coeff_apply]
  exact (TypeDAStructure.sum_rTensorFamily_mul_rTensorFamily_tmul f.coeff hιι hsum g.coeff n a
    c).symm

/-- *Extending by the identity of {lean}`C` preserves identities*: $`id \otimes [I_C]` is the
identity homomorphism of $`P \otimes [I_C]`, when the idempotents of {lean}`C` are orthogonal. -/
theorem rTensor_id [DecidableEq Y] [DecidableEq U] (hιB : ∀ s, IsIdempotentElem (ιB s))
    (hdιB : ∀ s, dB (ιB s) = 0) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    (id P hιB hdιB).rTensor ιC hC hι hιι hsum =
      id (P.rTensor ιC hC hι hιι hsum) (fun su : S × U => (hιB su.1).tmul (hιι su.2))
        (fun su : S × U => ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)) := by
  refine TypeDAHom.ext (funext fun n => MultilinearMap.ext_tmul fun a c => ?_)
  ext p q
  rw [rTensor_coeff_tmul_apply, id_coeff_apply, id_coeff_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, Matrix.diagonal_apply, TypeDAStructure.rTensor_idem, List.ofFn_zero,
      List.prod_nil, mul_one]
    by_cases hy : p.1 = q.1
    · by_cases hu : p.2 = q.2
      · rw [ite_eq_left hy, ite_eq_left (Prod.ext hy hu), hu, hιι]
      · rw [ite_eq_right fun h => hu (congrArg Prod.snd h), hιo _ _ hu, TensorProduct.tmul_zero]
    · rw [ite_eq_right hy, ite_eq_right fun h => hy (congrArg Prod.fst h), TensorProduct.zero_tmul]
  · simp [hn]

end RTensor

namespace Homotopy

variable {f g : TypeDAHom P P'}

variable (ιC) in
/-- *The extension $`H \otimes [I_C]` of a homotopy* between homomorphisms {lean}`f` and {lean}`g`
of type $`DA` bimodules: a homotopy between $`f \otimes [I_C]` and $`g \otimes [I_C]`
({name}`TauCeti.TypeDAHom.rTensor`), with the coefficients of {lean}`H` placed in the idempotent
blocks of the products of the {lean}`C` inputs. -/
noncomputable def rTensor (H : f.Homotopy g) (hC : IsUngradedDGAlgebra dC)
    (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u) (hsum : ∑ u, ιC u = 1) :
    (f.rTensor ιC hC hι hιι hsum).Homotopy (g.rTensor ιC hC hι hιι hsum) where
  coeff := rTensorFamily ιC H.coeff
  idem_mul_coeff := TypeDAStructure.idem_mul_rTensorFamily H.coeff hιι P.idem H.idem_mul_coeff
  coeff_mul_idem := TypeDAStructure.rTensorFamily_mul_idem H.coeff hιι P'.idem H.coeff_mul_idem
  morphismDifferential_eq n x := by
    have hfg : TypeDAStructure.morphismDifferentialMultilinear P P' H.coeff =
        fun k => f.coeff k + g.coeff k :=
      funext fun k => MultilinearMap.ext fun a => by
        rw [TypeDAStructure.morphismDifferentialMultilinear_apply, H.morphismDifferential_eq,
          _root_.add_apply]
    rw [TypeDAStructure.morphismDifferential_rTensorFamily, hfg,
      TypeDAStructure.rTensorFamily_add, _root_.add_apply, TypeDAHom.rTensor_coeff,
      TypeDAHom.rTensor_coeff]

variable {hC : IsUngradedDGAlgebra dC} {hι : ∀ u, dC (ιC u) = 0} {hιι : ∀ u, ιC u * ιC u = ιC u}
  {hsum : ∑ u, ιC u = 1}

private theorem rTensor_coeff (H : f.Homotopy g) :
    (H.rTensor ιC hC hι hιι hsum).coeff = rTensorFamily ιC H.coeff :=
  (rfl)

/-- *The coefficients of $`H \otimes [I_C]` on pure tensors*: from $`y \otimes u` to
$`y' \otimes u'`, the coefficient of {lean}`H` from $`y` to $`y'` tensored with
$`\iota_C(u) \cdot c_1 \cdots c_n \cdot \iota_C(u')`. -/
@[simp]
theorem rTensor_coeff_tmul_apply (H : f.Homotopy g) (n : ℕ) (a : Fin n → A) (c : Fin n → C)
    (p : Y × U) (q : Y' × U) :
    (H.rTensor ιC hC hι hιι hsum).coeff n (fun i => a i ⊗ₜ[R] c i) p q =
      H.coeff n a p.1 q.1 ⊗ₜ[R] (ιC p.2 * (List.ofFn c).prod * ιC q.2) := by
  rw [rTensor_coeff, rTensorFamily_tmul, blockTensor_apply]

/-- The coefficients of $`H \otimes [I_C]` of arity {lean}`n` vanish when those of {lean}`H` do. -/
theorem rTensor_coeff_eq_zero {H : f.Homotopy g} {n : ℕ} (h : H.coeff n = 0) :
    (H.rTensor ιC hC hι hιι hsum).coeff n = 0 :=
  TypeDAStructure.rTensorFamily_eq_zero _ h

/-- *Right idempotents of $`H \otimes [I_C]`.* If the coefficients of {lean}`H` are compatible with
right idempotents {lean}`idemA` and {lean}`idemA'` and the idempotents of {lean}`C` are orthogonal,
then those of $`H \otimes [I_C]` are compatible with the right idempotents
$`(\operatorname{idemA}(y), u)` and $`(\operatorname{idemA}'(y'), u')`. -/
theorem isRightIdemCompatibleFamily_rTensor {T : Type*} {ιA : T → A} {idemA : Y → T}
    {idemA' : Y' → T} {H : f.Homotopy g} (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) :
    IsRightIdemCompatibleFamily (H.rTensor ιC hC hι hιι hsum).coeff
      (fun tu : T × U => ιA tu.1 ⊗ₜ[R] ιC tu.2) (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)) :=
  TypeDAStructure.isRightIdemCompatibleFamily_rTensorFamily H.coeff hH hιι hιo

end Homotopy

/-! ### Homotopy invariance of $`P \boxtimes N` in the type $`DA` bimodule -/

section BoxTensorTypeDD

variable {T : Type*} {ιA : T → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDDStructure dA dC ιA ιC X) (idemA : Y → T) (idemA' : Y' → T)
  (hC : IsUngradedDGAlgebra dC) (hι : ∀ u, dC (ιC u) = 0) (hιι : ∀ u, ιC u * ιC u = ιC u)
  (hsum : ∑ u, ιC u = 1)

/-- The *morphism $`f \boxtimes N`* from $`P \boxtimes N` to $`P' \boxtimes N`
({name}`TauCeti.TypeDAStructure.boxTensorTypeDD`) induced by a homomorphism $`f : P \to P'` of type
$`DA` bimodules: the morphism $`(f \otimes [I_C]) \boxtimes_I N`
({name}`TauCeti.TypeDAHom.boxTensorMorphism`) of the box tensor products over the idempotents of
$`A \otimes C`, on the generators $`y \otimes x` with
$`\operatorname{idemA}(y) = \operatorname{idem}(x)_1` and $`y' \otimes x'` with
$`\operatorname{idemA}'(y') = \operatorname{idem}(x')_1`, relabelled as for
{name}`TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def boxTensorTypeDDMorphism (f : TypeDAHom P P') :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y' × X // idemA' q.1 = (N.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (TypeDAStructure.boxTensorTypeDDEquiv N) (TypeDAStructure.boxTensorTypeDDEquiv N)
    ((f.rTensor ιC hC hι hιι hsum).boxTensorMorphism N (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)))

/-- *The coefficients of $`f \boxtimes N`* are those of $`(f \otimes [I_C]) \boxtimes N`, at the
generators $`(y \otimes \operatorname{idem}(x)_2) \otimes x`. -/
@[simp]
theorem boxTensorTypeDDMorphism_apply (f : TypeDAHom P P')
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y' × X // idemA' q.1 = (N.idem q.2).1}) :
    f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum p q =
      (f.rTensor ιC hC hι hιι hsum).boxMorphism N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

/-- The *morphism $`H \boxtimes N`* from $`P \boxtimes N` to $`P' \boxtimes N` induced by a homotopy
{lean}`H` between homomorphisms of type $`DA` bimodules: the morphism
$`(H \otimes [I_C]) \boxtimes_I N` ({name}`TauCeti.TypeDAHom.Homotopy.boxTensorMorphism`),
relabelled as for {name}`TauCeti.TypeDAStructure.boxTensorTypeDD`. -/
noncomputable def Homotopy.boxTensorTypeDDMorphism {f g : TypeDAHom P P'} (H : f.Homotopy g) :
    Matrix {p : Y × X // idemA p.1 = (N.idem p.2).1} {q : Y' × X // idemA' q.1 = (N.idem q.2).1}
      (B ⊗[R] C) :=
  Matrix.reindex (TypeDAStructure.boxTensorTypeDDEquiv N) (TypeDAStructure.boxTensorTypeDDEquiv N)
    ((H.rTensor ιC hC hι hιι hsum).boxTensorMorphism N (fun p => (idemA p.1, p.2))
      (fun p => (idemA' p.1, p.2)))

/-- *The coefficients of $`H \boxtimes N`* are those of $`(H \otimes [I_C]) \boxtimes N`, at the
generators $`(y \otimes \operatorname{idem}(x)_2) \otimes x`. -/
@[simp]
theorem Homotopy.boxTensorTypeDDMorphism_apply {f g : TypeDAHom P P'} (H : f.Homotopy g)
    (p : {p : Y × X // idemA p.1 = (N.idem p.2).1})
    (q : {q : Y' × X // idemA' q.1 = (N.idem q.2).1}) :
    H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum p q =
      (H.rTensor ιC hC hι hιι hsum).boxMorphism N ((p.val.1, (N.idem p.val.2).2), p.val.2)
        ((q.val.1, (N.idem q.val.2).2), q.val.2) := by
  rw [Homotopy.boxTensorTypeDDMorphism, Matrix.reindex_apply, Matrix.submatrix_apply,
    Homotopy.boxTensorMorphism_apply]
  -- The relabelling sends `y ⊗ x` back to `(y ⊗ (idem x).2) ⊗ x` by definition.
  rfl

variable [DecidableEq U] [DecidableEq T] {N idemA idemA' hC hι hιι hsum} {idemA'' : Y'' → T}
  {hP : P.IsRightIdemCompatible ιA idemA}
  {hP' : P'.IsRightIdemCompatible ιA idemA'} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0}

/-- *$`f \boxtimes N` is a morphism* from $`P \boxtimes N` to $`P' \boxtimes N`. -/
theorem boxTensorTypeDDMorphism_mem_morphisms (f : TypeDAHom P P')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP') := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    boxTensorTypeDDMorphism, TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (f.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms N _ _ _ _ _ _

/-- *$`H \boxtimes N` is a morphism* from $`P \boxtimes N` to $`P' \boxtimes N`. -/
theorem Homotopy.boxTensorTypeDDMorphism_mem_morphisms {f g : TypeDAHom P P'} (H : f.Homotopy g)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) :
    H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum ∈
      TypeDStructure.morphisms (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP') := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    Homotopy.boxTensorTypeDDMorphism, TypeDStructure.reindex_mem_morphisms_reindex_iff]
  exact (H.rTensor ιC hC hι hιι hsum).boxTensorMorphism_mem_morphisms N _ _ _ _ _ _

/-- *A compatible homomorphism of type $`DA` bimodules induces a homomorphism of type $`DD`
structures.* If the coefficients of $`f : P \to P'` are compatible with right idempotents
{lean}`idemA` and {lean}`idemA'`, and {lean}`N` is bounded or the coefficients of {lean}`P`,
{lean}`P'` and {lean}`f` vanish from some arity on, then $`f \boxtimes N` is a cycle of the
differential of morphisms from $`P \boxtimes N` to $`P' \boxtimes N`. -/
theorem morphismDifferential_boxTensorTypeDDMorphism_eq_zero (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP')
        (f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum) = 0 := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    boxTensorTypeDDMorphism, TypeDStructure.morphismDifferential_reindex,
    (f.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_eq_zero N _ _
      (isRightIdemCompatibleFamily_rTensor hf hιo) _ _ _ _
      (or_exists_rTensorFamily_eq_zero hNf)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_zero, Pi.zero_apply]

omit [DecidableEq U] in
/-- *$`(g \circ f) \boxtimes N` is a product.* If the coefficients of {lean}`f` are compatible with
right idempotents {lean}`idemA` and {lean}`idemA'`, the idempotents of {lean}`A` and of {lean}`C`
are orthogonal, and {lean}`N` is bounded or the coefficients of {lean}`f` and {lean}`g` vanish from
some arity on, then $`(g \circ f) \boxtimes N = (f \boxtimes N) \cdot (g \boxtimes N)`. -/
theorem boxTensorTypeDDMorphism_comp (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (g.comp f hdB).boxTensorTypeDDMorphism N idemA idemA'' hC hι hιι hsum =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum *
        g.boxTensorTypeDDMorphism N idemA' idemA'' hC hι hιι hsum := by
  classical
  rw [boxTensorTypeDDMorphism, boxTensorTypeDDMorphism, boxTensorTypeDDMorphism, rTensor_comp,
    boxTensorMorphism_comp N (hdB.tensorProduct hC) _ _
      (isRightIdemCompatibleFamily_rTensor hf hιo)
      (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo)
      (or_exists_rTensorFamily_eq_zero hNf) (or_exists_rTensorFamily_eq_zero hNg)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- *$`id \boxtimes N = id`*: the morphism induced by the identity homomorphism of {lean}`P` is the
identity morphism of $`P \boxtimes N`. -/
theorem boxTensorTypeDDMorphism_id [DecidableEq Y] (hιB : ∀ s, IsIdempotentElem (ιB s))
    (hdιB : ∀ s, dB (ιB s) = 0) (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (id P hιB hdιB).boxTensorTypeDDMorphism N idemA idemA hC hι hιι hsum =
      (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP).idMorphism := by
  rw [boxTensorTypeDDMorphism, rTensor_id hιB hdιB hιo, boxTensorMorphism_id,
    TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDStructure.idMorphism_reindex]

/-- *A compatible homotopy of type $`DA` bimodules induces a homotopy of type $`DD` structures.* If
{lean}`H` is a homotopy between homomorphisms {lean}`f` and {lean}`g` from {lean}`P` to {lean}`P'`
whose coefficients are compatible with right idempotents {lean}`idemA` and {lean}`idemA'`, the
idempotents $`\iota_B(s)` of {lean}`B` are idempotent cycles, and {lean}`N` is bounded or the
coefficients of {lean}`P`, {lean}`P'`, {lean}`f`, {lean}`g` and {lean}`H` vanish from some arity on,
then

$`\partial(H \boxtimes N) = f \boxtimes N + g \boxtimes N`

for the differential of morphisms from $`P \boxtimes N` to $`P' \boxtimes N`. -/
theorem Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_add
    (hιB : ∀ s, IsIdempotentElem (ιB s)) (hdιB : ∀ s, dB (ιB s) = 0) {f g : TypeDAHom P P'}
    (H : f.Homotopy g) (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNP' : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P'.boxTensorTypeDD N hP' hιA hdB hC hι hιι hsum hιo hNP')
        (H.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum) =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum +
        g.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum := by
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, TypeDAStructure.boxTensorTypeDD_eq_reindex,
    Homotopy.boxTensorTypeDDMorphism, TypeDStructure.morphismDifferential_reindex,
    (H.rTensor ιC hC hι hιι hsum).morphismDifferential_boxTensorMorphism_eq_add N
      (fun su : S × U => (hιB su.1).tmul (hιι su.2))
      (fun su : S × U => ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)) _ _
      (Homotopy.isRightIdemCompatibleFamily_rTensor hH hιo) _ _ _ _
      (or_exists_rTensorFamily_eq_zero hNf) (or_exists_rTensorFamily_eq_zero hNg)
      (or_exists_rTensorFamily_eq_zero hNH),
    TypeDAHom.boxTensorTypeDDMorphism, TypeDAHom.boxTensorTypeDDMorphism]
  simp only [Matrix.reindex_apply, Matrix.submatrix_add, Pi.add_apply]

/-- *Homotopy invariance of the box tensor product of a type $`DA` bimodule with a type $`DD`
structure, in the type $`DA` bimodule.* Over a ring of characteristic two, let $`f : P \to P'` and
$`g : P' \to P` be homomorphisms of type $`DA` bimodules and {lean}`H` a homotopy between
$`g \circ f` and the identity of {lean}`P`, with idempotents $`\iota_B(s)` of {lean}`B` that are
idempotent cycles of {lean}`dB`. Suppose that the idempotents of {lean}`A` and of {lean}`C` are
orthogonal and those of {lean}`C` are cycles summing to $`1`, that {lean}`P` is compatible with
right idempotents {lean}`idemA`, that the coefficients of {lean}`f` and of {lean}`H` are compatible
with right idempotents (from {lean}`idemA` to {lean}`idemA'`, and from {lean}`idemA` to itself), and
that the type $`DD` structure {lean}`N` is bounded or the coefficients of {lean}`P`, {lean}`f`,
{lean}`g` and {lean}`H` vanish from some arity on. Then $`H \boxtimes N` is a homotopy between
$`(f \boxtimes N) \cdot (g \boxtimes N)` and the identity of $`P \boxtimes N`:

$`\partial(H \boxtimes N) = (f \boxtimes N) \cdot (g \boxtimes N) + id`.

Applied also with the roles of {lean}`P` and {lean}`P'` exchanged, a homotopy equivalence from
{lean}`P` to {lean}`P'` whose maps and homotopies are compatible with right idempotents induces a
homotopy equivalence of type $`DD` structures from $`P \boxtimes N` to $`P' \boxtimes N`
({name}`TauCeti.TypeDAHom.morphismDifferential_boxTensorTypeDDMorphism_eq_zero`). -/
theorem Homotopy.morphismDifferential_boxTensorTypeDDMorphism_eq_mul_add_idMorphism
    [DecidableEq Y] (hιB : ∀ s, IsIdempotentElem (ιB s)) (hdιB : ∀ s, dB (ιB s) = 0)
    {f : TypeDAHom P P'} {g : TypeDAHom P' P} (H : (g.comp f hdB).Homotopy (id P hιB hdιB))
    (hf : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hH : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA)
    (hNP : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hNf : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hNg : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hNH : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    TypeDStructure.morphismDifferential (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP)
        (H.boxTensorTypeDDMorphism N idemA idemA hC hι hιι hsum) =
      f.boxTensorTypeDDMorphism N idemA idemA' hC hι hιι hsum *
          g.boxTensorTypeDDMorphism N idemA' idemA hC hι hιι hsum +
        (P.boxTensorTypeDD N hP hιA hdB hC hι hιι hsum hιo hNP).idMorphism := by
  have hιB' (su : S × U) : IsIdempotentElem (ιB su.1 ⊗ₜ[R] ιC su.2) := (hιB su.1).tmul (hιι su.2)
  have hdιB' (su : S × U) : ungradedTensorDifferential dB dC (ιB su.1 ⊗ₜ[R] ιC su.2) = 0 :=
    ungradedTensorDifferential_tmul_eq_zero (hdιB su.1) (hι su.2)
  -- `H ⊗ [I_C]`, as a homotopy between `(g ⊗ [I_C]) ∘ (f ⊗ [I_C])` and the identity.
  have key := Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism N hιB' hdιB'
    (hdB.tensorProduct hC)
    ((H.rTensor ιC hC hι hιι hsum).cast (rTensor_comp hdB g f) (rTensor_id hιB hdιB hιo))
    (hP.rTensor hιo) (TypeDAHom.isRightIdemCompatibleFamily_rTensor hf hιo)
    (by rw [Homotopy.cast_coeff]; exact Homotopy.isRightIdemCompatibleFamily_rTensor hH hιo)
    (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιA hιo)
    (or_exists_rTensorFamily_eq_zero hNP) (or_exists_rTensorFamily_eq_zero hNf)
    (or_exists_rTensorFamily_eq_zero hNg)
    (by rw [Homotopy.cast_coeff]; exact or_exists_rTensorFamily_eq_zero hNH)
  rw [Homotopy.boxTensorMorphism_cast] at key
  rw [TypeDAStructure.boxTensorTypeDD_eq_reindex, Homotopy.boxTensorTypeDDMorphism,
    TypeDStructure.morphismDifferential_reindex, key, TypeDStructure.idMorphism_reindex,
    TypeDAHom.boxTensorTypeDDMorphism, TypeDAHom.boxTensorTypeDDMorphism]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_add,
    Pi.add_apply]

end BoxTensorTypeDD

end TypeDAHom

end TauCeti
