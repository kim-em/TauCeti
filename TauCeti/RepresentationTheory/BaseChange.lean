/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Hom
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.PermutationModule
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.RestrictScalars
-- Non-public: flat base change of kernels (`LinearMap.tensorKerEquiv`) and, through this import,
-- of finite products (`TensorProduct.piRight`) are used only to construct the invariant and
-- intertwiner comparisons.
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.GroupTheory.GroupAction.Closure
-- Non-public: the finite-product tensor criterion is used only in the fixed-vector proof.
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
-- Non-public: bijectivity of the base-changed quotient map (`QuotSMulTop.baseChange_mkQ_bijective`)
-- is used only to construct `Representation.baseChangeQuotSMulTopEquiv`.
import TauCeti.LinearAlgebra.TensorProduct.Quotient
-- Non-public: the torsion criterion `TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder` is used only
-- in the proof of `Representation.one_tmul_mem_invariants_baseChange_iff`.
import TauCeti.LinearAlgebra.TensorProduct.Torsion
-- Non-public: the `FGModuleCat`-level projection lemmas `FGModuleCat.hom_hom_ofHom` and
-- `FGModuleCat.hom_hom_add` are used only inside the proofs of the `FDRep` base-change API.
import TauCeti.Algebra.Category.FGModuleCat.Basic
-- Non-public: the bundling lemmas `FDRep.character_of` and `FDRep.character_ρ`, the projection
-- lemmas `FDRep.hom_hom_hom_comm`, `FDRep.tensorUnit_ρ` and `FDRep.tensor_ρ`, and the isomorphism
-- constructor `LinearEquiv.toFDRepIso` are used only inside proofs and definition bodies.
import TauCeti.RepresentationTheory.FDRep.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of representations

This file extends a representation's scalars to a possibly noncommutative algebra by base-changing
each linear endomorphism. A nonzero common fixed vector after scalar extension to an algebra free
over the base semiring descends to a nonzero common fixed vector over that semiring. Freeness is
inferred automatically for ring algebras over a field. For a semiring algebra $`A` over a field
$`K`, first install {tactic}`let : AddCommGroup A := Module.addCommMonoidToAddCommGroup K`.

Two invariants survive the extension unchanged. The *character* is the trace of a linear map, and
the trace of a base-changed endomorphism is the image of the trace
({name}`LinearMap.trace_baseChange`), so the character of $`L \otimes_{K} V` is the character of
$`V` read in $`L`. The *intertwiner space* between two representations of a finite monoid commutes
with flat scalar extension of commutative rings when the source is finite free. An intertwiner is a
linear map killed by the finite family of conditions $`\sigma(g) \circ f = f \circ \rho(g)`, so its
space is a kernel, and flat extension commutes with that kernel ({name}`LinearMap.tensorKerEquiv`).
The version for any monoid and a free coefficient algebra, and the resulting invariance of
intertwiner dimensions over a field, are in
{module -checked}`TauCeti.RepresentationTheory.BaseChange.Intertwiner`.

For a group finitely generated as a monoid, the invariant submodule commutes with flat scalar
extension of commutative rings. Invariants are the kernel of the finite family of maps
$`\rho(g) - 1` indexed by a generating set. Flatness preserves that kernel, and the finite product
comparison identifies the base-changed family with the invariance conditions after scalar extension.
For an arbitrary group the natural comparison map $`A \otimes_R V^G \to (A \otimes_R V)^G` is still
injective when $`A` is flat over $`R`, since it is the scalar extension of the inclusion
$`V^G \to V`.

*Permutation representations are preserved outright.* A $`G`-set $`X` gives the free module $`R[X]`
with $`G` permuting its basis, and extending the scalars along $`R \to A` gives $`A[X]` with the
same permutation: both sides are free on the basis $`X`, and the identification matches the basis
vectors, which the two actions permute in the same way. The permutation module also occurs in the
unbundled form $`X \to_0 R` with the {name}`DistribMulAction` that pushes the support forward
({name}`Finsupp.comapDistribMulAction`); that form is the same representation read on coefficients
({name}`TauCeti.ofDistribMulActionComapEquiv`, in
{module}`TauCeti.RepresentationTheory.PermutationModule`), so its scalar extension is a permutation
representation too. Over $`R = \mathbb{Z}` this says that the reduction of a permutation lattice
$`\mathbb{Z}[X]` modulo a prime is $`k[X]` and its rationalization is $`\mathbb{Q}[X]`.

Scalar extension is also an additive functor on finitely generated representations over commutative
rings, with comparison isomorphisms for tensor units and tensor products. These constructions apply
to torsion modules and do not require the coefficient algebra to be flat.

## Main declarations

* {forward}`Representation.baseChange`: scalar extension of a representation.
* {forward}`Representation.ker_baseChange`: scalar extension to a faithful algebra keeps the kernel
  of a representation on a flat module.
* {forward}`Representation.asAlgebraHom_baseChange_mapAlgHom`: an element of $`R[G]`, with its
  coefficients mapped to $`A`, acts on $`A \otimes_R V` as the base change of its action on $`V`.
* {forward}`Representation.invariantsBaseChangeEquiv`: flat scalar extension of commutative rings
  commutes with taking the invariants of a group finitely generated as a monoid.
* {forward}`Representation.invariantsBaseChangeMap`: the comparison map
  $`A \otimes_R V^G \to (A \otimes_R V)^G` for commutative rings, injective for flat $`A`
  ({forward}`Representation.invariantsBaseChangeMap_injective`).
* {forward}`Representation.averageMap_baseChange`: the averaging projection commutes with scalar
  extension.
* {forward}`Representation.one_tmul_mem_invariants_baseChange_iff`: over a field of characteristic
  zero, $`1 \otimes v` is invariant under the base change of a $`\mathbb{Z}`-representation exactly
  when $`v` is fixed up to torsion.
* {forward}`Representation.equivFinsuppOfBasisLeft_apply_fixed_of_baseChange`: the coordinates of a
  fixed vector of a free scalar extension are fixed.
* {forward}`Representation.exists_common_fixed_vector_of_baseChange`: descent of a nonzero common
  fixed vector.
* {forward}`Representation.character_baseChange`: the character of a base-changed representation is
  the image of the character.
* {forward}`FDRep.character_baseChange`: the same for the scalar extension of an object of
  {name}`FDRep`.
* {forward}`TauCeti.ClassFunction.ofFDRep_baseChange`: the same as class functions, the coefficients
  changed along {name}`algebraMap` from $`K` to $`L`.
* {forward}`Representation.intertwiningDefectAt_baseChange` and
  {forward}`Representation.intertwiningDefectAt_homBaseChangeEquiv`: the intertwining defect
  {name}`Representation.intertwiningDefectAt` commutes with scalar extension.
* {forward}`Representation.intertwiningMapBaseChangeEquiv`: flat scalar extension of commutative
  rings commutes with intertwiner spaces for finite monoids and finite free source modules.
* {forward}`Representation.baseChangeLinHomEquiv`: for a finite projective source, scalar extension
  of the representation $`\operatorname{linHom}(\rho, \sigma)` on $`\operatorname{Hom}(V, W)` is
  {name}`Representation.linHom` of the scalar extensions.
* {forward}`Representation.IntertwiningMap.baseChange`: base change transports an intertwining map.
* {forward}`Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange`: the module map of
  a base-changed intertwining map $`f` is $`A \otimes f`.
* {forward}`Representation.Equiv.baseChange`: base change transports an equivalence of
  representations.
* {forward}`Representation.baseChangeSelfEquiv`: extension of scalars to the coefficient ring itself
  is equivalent to the original representation.
* {forward}`LinearMap.isIntertwiningMap_liftBaseChange_iff`: the $`A`-linear extension of an
  $`R`-linear map intertwines the base-changed representation exactly when the map intertwines on
  $`V`.
* {forward}`Representation.baseChangeQuotSMulTopEquiv`: if $`r` maps to $`0` in $`A`, the base
  change of $`\rho` is the base change of its reduction {name}`Representation.quotSMulTop` of ρ and
  r modulo $`r`.
* {forward}`TauCeti.baseChangeOfMulActionEquiv`: the base change of $`R[X]` is $`A[X]`.
* {forward}`TauCeti.baseChangeOfMulActionEquiv_one_tmul`: on $`1 \otimes x` the identification
  $`A \otimes_R R[G] \cong A[G]` extends the coefficients of $`x` to $`A`.
* {forward}`TauCeti.coeff_baseChangeOfMulActionEquiv_one_tmul`: the identification
  $`A \otimes_R R[X] \cong A[X]` maps $`1 \otimes v` to $`v` with its coefficients mapped to $`A`.
* {forward}`TauCeti.baseChangeComapEquiv`: the base change of the permutation module $`X \to_0 R` is
  $`A[X]`.
* {forward}`Representation.baseChangeRestrictScalarsIntEquiv`: a
  {forward_lean}`ZMod n`-representation is its own reduction,
  $`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} \operatorname{restrictScalars}_{\mathbb{Z}}(\rho) \cong \rho`.
* {forward}`TauCeti.baseChangeFDRepHom` and {forward}`TauCeti.baseChangeFDRep`: scalar extension of
  an equivariant map, and scalar extension as an additive functor
  $`\operatorname{FDRep}(k, G) \to \operatorname{FDRep}(k', G)`.
* {forward}`TauCeti.baseChangeFDRepUnitIso` and {forward}`TauCeti.baseChangeFDRepTensorIso`: the
  comparison isomorphisms $`k' \otimes_{k} k \cong k'` and
  $`k' \otimes_{k} (V \otimes W) \cong (k' \otimes_{k} V) \otimes (k' \otimes_{k} W)`, which make
  the functor compatible with the monoidal structures.
-/

public section

section RepresentationBaseChange

open TensorProduct

universe u v w x y

namespace Representation

noncomputable section

variable {G : Type w} {V : Type x} [Monoid G]

section BaseChange

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

/-- Extend the scalars of a representation by base-changing each linear endomorphism. -/
def baseChange (A : Type v) [Semiring A] [Algebra R A]
    (ρ : Representation R G V) : Representation A G (A ⊗[R] V) :=
  ((Module.End.baseChangeHom R A V :
      Module.End R V →ₐ[R] Module.End A (A ⊗[R] V)) :
    Module.End R V →* Module.End A (A ⊗[R] V)).comp ρ

/-- The action of a base-changed representation is the base change of the original action. -/
@[simp]
theorem baseChange_apply (ρ : Representation R G V) (g : G) :
    baseChange A ρ g = (ρ g).baseChange A := by
  rw [baseChange, MonoidHom.comp_apply]
  rfl


/-- Scalar extension commutes with precomposition of a representation. -/
@[simp]
theorem baseChange_comp {H : Type*} [Monoid H]
    (ρ : Representation R G V) (φ : H →* G) :
    baseChange A (ρ.comp φ) = (baseChange A ρ).comp φ := by
  simp only [baseChange, MonoidHom.comp_assoc]

/-- Extension of scalars can only enlarge the kernel. -/
theorem ker_le_ker_baseChange {G : Type*} [Group G] (A : Type v) [Semiring A] [Algebra R A]
    (ρ : Representation R G V) : ρ.ker ≤ (baseChange A ρ).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker] at hg ⊢
  simp [baseChange_apply, hg, Module.End.one_eq_id]

/-- Extension of scalars to a faithful algebra does not change the kernel of a representation on a
flat module, since $`v \mapsto 1 \otimes v` is then injective. -/
@[simp]
theorem ker_baseChange {G : Type*} [Group G] (A : Type v) [Semiring A] [Algebra R A]
    [FaithfulSMul R A] [Module.Flat R V] (ρ : Representation R G V) :
    (baseChange A ρ).ker = ρ.ker := by
  refine le_antisymm (fun g hg ↦ ?_) (ker_le_ker_baseChange A ρ)
  rw [MonoidHom.mem_ker, baseChange_apply] at hg
  rw [MonoidHom.mem_ker]
  ext v
  exact Module.Flat.tensorProduct_mk_injective R V A
    (by simpa using LinearMap.congr_fun hg (1 ⊗ₜ v))

/-- *Extension of scalars to the coefficient ring itself is trivial*: $`R \otimes_{R} V \simeq V`,
$`r \otimes v \mapsto r \cdot v` (Mathlib's {name}`TensorProduct.lid`), is an equivalence of
representations. -/
def baseChangeSelfEquiv (ρ : Representation R G V) : (baseChange R ρ).Equiv ρ :=
  .mk (_root_.TensorProduct.lid R V) fun g ↦ by ext; simp

/-- The identification $`R \otimes_{R} V \simeq V` is the scalar multiplication on pure tensors. -/
@[simp]
theorem baseChangeSelfEquiv_tmul (ρ : Representation R G V) (r : R) (v : V) :
    ρ.baseChangeSelfEquiv (r ⊗ₜ v) = r • v :=
  _root_.TensorProduct.lid_tmul v r

/-- The inverse of the identification $`R \otimes_{R} V \simeq V` sends {lean}`v` to $`1 \otimes v`.
-/
@[simp]
theorem baseChangeSelfEquiv_symm_apply (ρ : Representation R G V) (v : V) :
    ρ.baseChangeSelfEquiv.symm v = 1 ⊗ₜ v :=
  _root_.TensorProduct.lid_symm_apply v

end BaseChange

section BaseChangeProd

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable {W : Type x} [AddCommMonoid W] [Module R W] {X : Type y} [AddCommMonoid X] [Module R X]

/-- The base change of a product representation is the product of the base changes, as
representations: the underlying linear equivalence is {name}`TensorProduct.prodRight`. -/
noncomputable def baseChangeProdEquiv
    (ρ : Representation R G W) (σ : Representation R G X) :
    Representation.Equiv ((ρ.prod σ).baseChange A)
      ((ρ.baseChange A).prod (σ.baseChange A)) where
  toLinearEquiv := TensorProduct.prodRight R A A W X
  isIntertwining' g := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      simp [TensorProduct.prodRight_tmul, Representation.baseChange_apply,
        LinearMap.baseChange_tmul]
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]

/-- The base change of a product representation sends a pure tensor $`a \otimes (w, x)` to the pair
of pure tensors $`(a \otimes w, a \otimes x)`. -/
@[simp]
theorem baseChangeProdEquiv_tmul (ρ : Representation R G W) (σ : Representation R G X)
    (a : A) (w : W) (x : X) :
    baseChangeProdEquiv ρ σ (a ⊗ₜ[R] (w, x)) = (a ⊗ₜ[R] w, a ⊗ₜ[R] x) :=
  TensorProduct.prodRight_tmul R A A W X a (w, x)

end BaseChangeProd

section AsAlgebraHom

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

/-- An element of $`R[G]`, read in $`A[G]` by mapping its coefficients to {lean}`A`, acts on the
base change of {lean}`ρ` as the base change of its action on {lean}`V`. -/
@[simp]
theorem asAlgebraHom_baseChange_mapAlgHom (ρ : Representation R G V) (a : MonoidAlgebra R G) :
    (baseChange A ρ).asAlgebraHom (MonoidAlgebra.mapAlgHom G (Algebra.ofId R A) a) =
      (ρ.asAlgebraHom a).baseChange A := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.baseChange_add]
  | single g c => simp [asAlgebraHom_single, LinearMap.baseChange_smul, algebraMap_smul]

/-- The action of a basis element of the monoid algebra on a pure tensor in a base-changed
representation: {lean}`MonoidAlgebra.single g b` sends $`c \otimes v` to
$`(b \cdot c) \otimes (\rho(g, v))`. -/
theorem asAlgebraHom_baseChange_single_tmul (ρ : Representation R G V) (g : G) (b c : A)
    (v : V) :
    (ρ.baseChange A).asAlgebraHom (MonoidAlgebra.single g b) (c ⊗ₜ[R] v) =
      (b * c) ⊗ₜ[R] (ρ g v) := by
  rw [asAlgebraHom_single, baseChange_apply, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

end AsAlgebraHom

/-- A vector fixed by the elements of a monoid generating set is fixed by the whole monoid. -/
private theorem fixed_iff_of_closure_eq_top {k : Type*} [Semiring k] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) {T : Set G}
    (hT : Submonoid.closure T = ⊤) (v : V) :
    (∀ g : T, ρ g v = v) ↔ ∀ g, ρ g v = v := by
  let _ : MulAction G V := MulAction.compHom V ρ
  have h := TauCeti.Submonoid.forall_smul_eq_self_iff_of_closure_eq_top hT (x := v)
  exact ⟨fun hv ↦ h.mpr (fun g hg ↦ hv ⟨g, hg⟩), fun hv g ↦ hv g⟩

section FixedVectors

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable [AddCommGroup V] [Module R V]

/-- If membership in a submodule is characterized by fixedness under a finitely generated monoid
action, then after flat scalar extension to a possibly noncommutative algebra, the range of the
tensored inclusion is exactly the submodule of fixed vectors. -/
theorem mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg [Module.Flat R A] [Monoid.FG G]
    (ρ : Representation R G V) (P : Submodule R V)
    (hP : ∀ v, v ∈ P ↔ ∀ g, ρ g v = v) {x : A ⊗[R] V} :
    x ∈ LinearMap.range (P.subtype.lTensor A) ↔ ∀ g, baseChange A ρ g x = x := by
  obtain ⟨T, hT, hfinite⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  have : Finite T := hfinite
  let defect : V →ₗ[R] (T → V) := LinearMap.pi fun g ↦ ρ g - LinearMap.id
  have hEq : LinearMap.ker defect = P := by
    ext v
    rw [hP, ← ρ.fixed_iff_of_closure_eq_top hT v]
    simp only [defect, LinearMap.mem_ker, LinearMap.pi_apply, funext_iff, Pi.zero_apply,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hPi := TensorProduct.lTensor_pi_eq_tmul_iff
    (fun g : T ↦ ρ g - LinearMap.id) x (0 : A) (0 : T → V)
  simp only [zero_tmul, ← LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_sub,
    LinearMap.baseChange_id, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    ← baseChange_apply] at hPi
  have hmem : x ∈ LinearMap.ker (AlgebraTensorModule.lTensor R A defect) ↔
      ∀ g, baseChange A ρ g x = x := by
    rw [LinearMap.mem_ker, AlgebraTensorModule.coe_lTensor,
      ← (ρ.baseChange A).fixed_iff_of_closure_eq_top hT x]
    exact hPi
  rw [Module.Flat.ker_lTensor_eq, hEq] at hmem
  simpa only [LinearMap.mem_range, AlgebraTensorModule.coe_lTensor] using hmem

end FixedVectors

section Invariants

variable {G : Type w} [Group G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module.Flat R A]

omit [Module.Flat R A] in
/-- The natural comparison map $`A \otimes_R V^G \to (A \otimes_R V)^G`, the base change of the
inclusion of the invariants. Applied to the restriction of {lean}`ρ` to a subgroup $`U`, it is
$`A \otimes_R V^U \to (A \otimes_R V)^U` ({name}`Representation.baseChange_comp`). No flatness and
no finiteness of {lean}`G` is needed to define it. -/
noncomputable def invariantsBaseChangeMap (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants →ₗ[A] (baseChange A ρ).invariants :=
  (AlgebraTensorModule.lTensor A A ρ.invariants.subtype).codRestrict _ fun x ↦ by
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a v =>
      exact (mem_invariants _ _).2 fun g ↦ by
        simp [mem_invariants _ _ |>.1 v.property g]

omit [Module.Flat R A] in
/-- The comparison map is the scalar extension of the inclusion of the invariant submodule. -/
@[simp]
theorem coe_invariantsBaseChangeMap (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeMap x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x :=
  (rfl)

omit [Module.Flat R A] in
theorem coe_invariantsBaseChangeMap_tmul (ρ : Representation R G V) (a : A) (v : ρ.invariants) :
    (ρ.invariantsBaseChangeMap (a ⊗ₜ[R] v) : A ⊗[R] V) = a ⊗ₜ[R] (v : V) :=
  (rfl)

/-- *The comparison map is injective for flat coefficients.* -/
theorem invariantsBaseChangeMap_injective (ρ : Representation R G V) :
    Function.Injective (ρ.invariantsBaseChangeMap (A := A)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [coe_invariantsBaseChangeMap, coe_invariantsBaseChangeMap] at h'
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) ρ.invariants.subtype
    ρ.invariants.injective_subtype h'

/-- For a group finitely generated as a monoid and a flat extension of commutative rings,
the invariant comparison map is bijective. -/
theorem invariantsBaseChangeMap_bijective [Monoid.FG G] (ρ : Representation R G V) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  refine ⟨ρ.invariantsBaseChangeMap_injective, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (ρ.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg
    ρ.invariants (mem_invariants ρ)).2 ((mem_invariants _ _).1 y.property)
  exact ⟨x, Subtype.ext ((ρ.coe_invariantsBaseChangeMap x).trans hx)⟩

/-- For a flat extension of commutative rings $`R \to A` and a group {lean}`G` finitely generated as
a monoid, the canonical comparison identifies the scalar extension of the invariant submodule of
{lean}`ρ` with the invariants of the scalar-extended representation. -/
noncomputable def invariantsBaseChangeEquiv [Monoid.FG G] (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ ρ.invariantsBaseChangeMap_bijective

/-- The flat base-change equivalence of invariants has the canonical comparison as its
linear map. -/
@[simp]
theorem toLinearMap_invariantsBaseChangeEquiv [Monoid.FG G] (ρ : Representation R G V) :
    (ρ.invariantsBaseChangeEquiv (A := A)).toLinearMap = ρ.invariantsBaseChangeMap :=
  LinearMap.ext (LinearEquiv.ofBijective_apply _)

/-- The base-change equivalence is the canonical scalar extension of the inclusion of the
invariant submodule into the ambient representation. -/
@[simp]
theorem coe_invariantsBaseChangeEquiv [Monoid.FG G]
    (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    ((ρ.invariantsBaseChangeEquiv (A := A) x :
        (baseChange A ρ).invariants) : A ⊗[R] V) =
      ρ.invariants.subtype.lTensor A x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquiv,
    coe_invariantsBaseChangeMap]

end Invariants

section Average

variable {G : Type w} [Group G] [Fintype G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [Invertible (Fintype.card G : R)] [Invertible (Fintype.card G : A)]
variable [AddCommGroup V] [Module R V]

/-- *Averaging commutes with scalar extension.* When {lean}`Fintype.card G` is invertible, the
averaging projection of the scalar-extended representation is the scalar extension of the averaging
projection. No flatness of {lean}`A` over {lean}`R` is needed. -/
theorem averageMap_baseChange (ρ : Representation R G V) :
    (baseChange A ρ).averageMap = ρ.averageMap.baseChange A := by
  -- The inverse of `#G` in `A` is the image of its inverse in `R`.
  have hinv : (⅟(Fintype.card G : A)) = algebraMap R A ⅟(Fintype.card G : R) :=
    invOf_eq_right_inv <| by rw [← map_natCast (algebraMap R A), ← map_mul, mul_invOf_self, map_one]
  simp only [averageMap, GroupAlgebra.average, MonoidAlgebra.of_apply]
  rw [map_smul, map_smul, map_sum, map_sum]
  simp only [asAlgebraHom_single_one, baseChange_apply, LinearMap.baseChange_smul, hinv,
    algebraMap_smul]
  exact congrArg _ (map_sum (LinearMap.baseChangeHom R A V V) _ _).symm

end Average

section Torsion

variable {G : Type w} [Group G] {A : Type v} [Field A] [CharZero A]
variable [AddCommGroup V] [Module ℤ V]

/-- *Vectors fixed up to torsion*: for a representation {lean}`ρ` over $`\mathbb{Z}` and a field
{lean}`A` of characteristic zero, $`1 \otimes v` is invariant under the scalar extension of
{lean}`ρ` to {lean}`A` exactly when every $`\rho g v - v` has finite additive order, since
$`1 \otimes m` vanishes in $`A \otimes_{\mathbb{Z}} V` exactly when $`m` is torsion. -/
theorem one_tmul_mem_invariants_baseChange_iff (ρ : Representation ℤ G V) (v : V) :
    (1 : A) ⊗ₜ[ℤ] v ∈ (baseChange A ρ).invariants ↔ ∀ g, IsOfFinAddOrder (ρ g v - v) := by
  simp only [mem_invariants, baseChange_apply, LinearMap.baseChange_tmul,
    ← TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder (A := A), TensorProduct.tmul_sub, sub_eq_zero]

end Torsion

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [Module.Free R A] [AddCommMonoid V] [Module R V]

omit [Module.Free R A] in
/-- If $`w \in A \otimes_{R} V` is fixed by the scalar extension of {lean}`ρ`, then so is each
coordinate of {lean}`w` in a basis of {lean}`A`: writing $`w = \sum_i b_i \otimes v_i`, the group
acts on the coefficients $`v_i`. -/
theorem equivFinsuppOfBasisLeft_apply_fixed_of_baseChange {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι R A) (ρ : Representation R G V) {w : A ⊗[R] V}
    (hfixed : ∀ g, baseChange A ρ g w = w) (i : ι) (g : G) :
    ρ g (TensorProduct.equivFinsuppOfBasisLeft b w i) =
      TensorProduct.equivFinsuppOfBasisLeft b w i := by
  rw [← Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply, ← LinearMap.baseChange_eq_lTensor,
    ← baseChange_apply, hfixed g]

/-- A nonzero common fixed vector after scalar extension to an algebra free over the base
semiring descends to a nonzero common fixed vector over the base semiring. Neither commutativity
nor nontriviality of the coefficient algebra is needed.

Freeness is inferred automatically for ring algebras over a field. For a semiring algebra {lean}`A`
over a field $`K`, first install
{tactic}`let : AddCommGroup A := Module.addCommMonoidToAddCommGroup K`. -/
theorem exists_common_fixed_vector_of_baseChange
    (ρ : Representation R G V) {w : A ⊗[R] V} (hw : w ≠ 0)
    (hfixed : ∀ g, baseChange A ρ g w = w) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let b := Module.Free.chooseBasis R A
  let e := TensorProduct.equivFinsuppOfBasisLeft b (N := V)
  have he : e w ≠ 0 := fun h ↦ hw (e.map_eq_zero_iff.mp h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
  simp only [FunLike.coe_zero, Pi.zero_apply] at hi
  exact ⟨e w i, hi, equivFinsuppOfBasisLeft_apply_fixed_of_baseChange b ρ hfixed i⟩

end

end Representation

section Character

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]
variable {V : Type*} [AddCommGroup V] [Module K V]

namespace Representation

/-- *The character is unchanged by base change*, read through the structure map: the character of
$`L \otimes_{K} V` at {lean}`g` is the image in {lean}`L` of the character of {lean}`V` at
{lean}`g`, because the trace of a base-changed endomorphism is the image of its trace. -/
@[simp]
theorem character_baseChange {G : Type*} [Monoid G]
    (ρ : Representation K G V) (g : G) :
    (baseChange L ρ).character g = algebraMap K L (ρ.character g) := by
  by_cases hV : FiniteDimensional K V
  · simp [character, baseChange_apply, LinearMap.trace_baseChange]
  · -- Both traces are `0`: `L ⊗[K] V` is finite-dimensional over `L` only if `V` is over `K`.
    have hL : ¬ FiniteDimensional L (L ⊗[K] V) := fun h => hV (by
      have h' := Module.rank_lt_aleph0_iff.2 h
      rw [Module.rank_baseChange, Cardinal.lift_lt_aleph0] at h'
      exact Module.rank_lt_aleph0_iff.1 h')
    have hK : ¬ ∃ s : Finset V, Nonempty (Module.Basis s K V) :=
      fun ⟨_, ⟨b⟩⟩ => hV (Module.Finite.of_basis b)
    have hL' : ¬ ∃ s : Finset (L ⊗[K] V), Nonempty (Module.Basis s L (L ⊗[K] V)) :=
      fun ⟨_, ⟨b⟩⟩ => hL (Module.Finite.of_basis b)
    simp [character, LinearMap.trace, hK, hL']

end Representation

namespace FDRep

/-- *The character of a scalar extension in {name}`FDRep`* is the character of the original
representation read in the larger field:
$`\chi_{L \otimes_K V} = \operatorname{algebraMap}(K, L) \circ \chi_V`.

Not {attr}`@[simp]`: its left-hand side is not in simp normal form, since {tactic}`simp` already
rewrites it with {name}`FDRep.character_of` and then the pointwise
{name}`Representation.character_baseChange`. -/
theorem character_baseChange {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type*} [Monoid G] (V : FDRep K G) :
    (FDRep.of (Representation.baseChange L V.ρ)).character =
      algebraMap K L ∘ V.character := by
  funext g
  rw [FDRep.character_of, Representation.character_baseChange, Function.comp_apply,
    FDRep.character_ρ]

end FDRep

namespace TauCeti.ClassFunction

/-- *The class function of a scalar extension in {name}`FDRep`* is the class function of the
original representation with its coefficients changed along {lean}`algebraMap K L`. -/
@[simp]
theorem ofFDRep_baseChange {K L : Type u} [Field K] [Field L]
    [Algebra K L] {G : Type*} [Group G] (V : FDRep K G) :
    ClassFunction.ofFDRep (FDRep.of (Representation.baseChange L V.ρ)) =
      ClassFunction.map (algebraMap K L) (ClassFunction.ofFDRep V) :=
  Subtype.ext (funext fun g => by
    rw [ClassFunction.ofFDRep_apply, ClassFunction.map_apply, ClassFunction.ofFDRep_apply,
      FDRep.character_baseChange, Function.comp_apply])

end TauCeti.ClassFunction

end Character

end RepresentationBaseChange

section BaseChangeConstructions

section Transport

open TensorProduct

variable {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
  {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

namespace Representation.IntertwiningMap

/-- *Base change transports an intertwining map*:
$`A \otimes f : A \otimes_{R} V \to A \otimes_{R} W` intertwines the base-changed representations,
because the extension acts on the second factor, where {lean}`f` already intertwines the two
actions. -/
def baseChange (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    IntertwiningMap (Representation.baseChange A ρ) (Representation.baseChange A σ) where
  toLinearMap := f.toLinearMap.baseChange A
  isIntertwining' g := by
    ext a
    simp [f.isIntertwining]

/-- A base-changed intertwining map acts on the second factor of a pure tensor. -/
@[simp]
theorem baseChange_tmul (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A]
    (a : A) (v : V) : f.baseChange A (a ⊗ₜ[R] v) = a ⊗ₜ[R] f v :=
  (rfl)

/-- The linear map underlying a base-changed intertwining map is the base change of the
underlying linear map. -/
@[simp]
theorem toLinearMap_baseChange
    (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    (f.baseChange A).toLinearMap = f.toLinearMap.baseChange A :=
  (rfl)

/-- A base-changed intertwining map has the same underlying function as the base change of the
underlying linear map. Not {attr}`@[simp]`: it would rewrite the left-hand side of
{name}`Representation.IntertwiningMap.baseChange_tmul`. -/
theorem coe_baseChange (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    ⇑(f.baseChange A) = f.toLinearMap.baseChange A :=
  (rfl)

/-- The $`A[G]`-linear map attached to a base-changed intertwining map {lean}`f` is $`A \otimes f`
on the underlying types: {name}`Representation.IntertwiningMap.equivLinearMapAsModule` keeps the
underlying function ({name}`Representation.IntertwiningMap.equivLinearMapAsModule_apply`). -/
theorem coe_equivLinearMapAsModule_baseChange (f : IntertwiningMap ρ σ) (A : Type*)
    [CommSemiring A] [Algebra R A] :
    ⇑(equivLinearMapAsModule _ _ (f.baseChange A)) = f.toLinearMap.lTensor A := by
  funext x
  rw [equivLinearMapAsModule_apply, ← LinearMap.baseChange_eq_lTensor]
  -- `x : asModule` is an element of `A ⊗[R] V`, and `f.baseChange A` is
  -- `f.toLinearMap.baseChange A` (`Representation.IntertwiningMap.toLinearMap_baseChange`).
  rfl

/-- *Base change preserves composition*: the base change of $`g \circ f` is the composite of the
base changes $`A \otimes g \circ A \otimes f`. -/
@[simp]
theorem baseChange_comp {U : Type*} [AddCommMonoid U]
    [Module R U] {τ : Representation R G U}
    (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ)
    (A : Type*) [Semiring A] [Algebra R A] :
    (g.comp f).baseChange A = (g.baseChange A).comp (f.baseChange A) :=
  ext (LinearMap.baseChange_comp ..)

/-- *Base change preserves a scalar composite*: if $`g \circ f` is multiplication by $`r : R`, then
so is the composite of the base changes $`A \otimes g \circ A \otimes f`. -/
theorem baseChange_apply_baseChange_apply_of_comp_eq_smul
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ ρ}
    {r : R} (hgf : ∀ v, g (f v) = r • v) (A : Type*) [Semiring A] [Algebra R A]
    (x : A ⊗[R] V) : g.baseChange A (f.baseChange A x) = r • x := by
  have hcomp : g.toLinearMap ∘ₗ f.toLinearMap = r • LinearMap.id := LinearMap.ext hgf
  have h := congrArg (fun φ ↦ φ.toLinearMap) (baseChange_comp g f A)
  rw [toLinearMap_baseChange, comp_toLinearMap, hcomp,
    LinearMap.baseChange_smul, LinearMap.baseChange_id] at h
  exact (LinearMap.congr_fun h x).symm

/-- An intertwining map with two scalar inverse composites becomes bijective after base
change whenever both scalars become units in the new coefficient semiring. -/
theorem baseChange_bijective_of_comp_eq_smul
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ ρ}
    {r s : R} (hgf : ∀ v, g (f v) = r • v) (hfg : ∀ w, f (g w) = s • w)
    (A : Type*) [Semiring A] [Algebra R A] (hr : IsUnit (algebraMap R A r))
    (hs : IsUnit (algebraMap R A s)) :
    Function.Bijective (f.baseChange A) :=
  LinearMap.baseChange_bijective_of_comp_eq_smul (LinearMap.ext hgf) (LinearMap.ext hfg) A hr hs

end Representation.IntertwiningMap

namespace Representation.Equiv

/-- *Base change transports an equivalence of representations*: an equivariant isomorphism
$`\rho \simeq \sigma` becomes an equivariant isomorphism $`A \otimes_{R} V \simeq A \otimes_{R} W`
after extending the scalars, because the extension acts on the second factor, where the equivalence
already intertwines the two actions. -/
def baseChange (φ : ρ.Equiv σ) (A : Type*) [Semiring A] [Algebra R A] :
    (Representation.baseChange A ρ).Equiv (Representation.baseChange A σ) :=
  .mk (AlgebraTensorModule.congr (LinearEquiv.refl A A) φ.toLinearEquiv) fun g => by
    ext a
    simp [φ.toIntertwiningMap.isIntertwining]

/-- A base-changed equivalence acts on the second factor of a pure tensor. -/
@[simp]
theorem baseChange_tmul (φ : ρ.Equiv σ) (A : Type*) [Semiring A]
    [Algebra R A] (a : A) (v : V) : φ.baseChange A (a ⊗ₜ[R] v) = a ⊗ₜ[R] φ v := by
  simp only [baseChange, mk_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    toLinearEquiv_apply, coe_toIntertwiningMap]

/-- The inverse of a base-changed equivalence acts by the inverse on the second factor of a pure
tensor. -/
@[simp]
theorem baseChange_symm_tmul (φ : ρ.Equiv σ) (A : Type*)
    [Semiring A] [Algebra R A] (a : A) (w : W) :
    (φ.baseChange A).symm (a ⊗ₜ[R] w) = a ⊗ₜ[R] φ.symm w := by
  have h : φ.baseChange A (a ⊗ₜ[R] φ.symm w) = a ⊗ₜ[R] w := by
    rw [baseChange_tmul, apply_symm_apply]
  rw [← h, symm_apply_apply]

end Representation.Equiv

namespace LinearMap

/-- *The {lean}`A`-linear extension of an {lean}`R`-linear map intertwines exactly when the map
does*: for a representation {lean}`σ` on an {lean}`A`-module {lean}`U`, the extension
$`A \otimes_{R} V \to U` of $`c : V \to U` intertwines the base change of {lean}`ρ` with {lean}`σ`
if and only if $`c(\rho(g, v)) = \sigma(g, c(v))` for all $`g` and $`v`. -/
theorem isIntertwiningMap_liftBaseChange_iff {A : Type*} [CommSemiring A]
    [Algebra R A] {U : Type*} [AddCommMonoid U] [Module R U] [Module A U] [IsScalarTower R A U]
    (ρ : Representation R G V) (σ : Representation A G U) (c : V →ₗ[R] U) :
    (Representation.baseChange A ρ).IsIntertwiningMap σ (c.liftBaseChange A) ↔
      ∀ g v, c (ρ g v) = σ g (c v) := by
  refine ⟨fun h g v ↦ by simpa using h.isIntertwining g (1 ⊗ₜ v), fun h ↦ ⟨fun g x ↦ ?_⟩⟩
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearMap

end Transport

section QuotSMulTop

variable {R A G V : Type*} [CommRing R] [Ring A] [Algebra R A] [Monoid G] [AddCommGroup V]
  [Module R V]

namespace Representation

/-- *Base change only sees the reduction modulo a vanishing scalar.* If $`r : R` maps to $`0` in the
{lean}`R`-algebra {lean}`A`, the base change of the quotient map $`V \to V / rV` is an equivalence
$`A \otimes_R V \simeq A \otimes_R (V / rV)` between the base changes of {lean}`ρ` and of its
reduction {lean}`ρ.quotSMulTop r`. For $`R = \mathbb{Z}` and {lean}`A` of characteristic
$`\mathcal{l}`, the reduction $`A \otimes_{\mathbb{Z}} V` of a {lean}`G`-module is that of
$`V / \ell V`. -/
noncomputable def baseChangeQuotSMulTopEquiv
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) :
    (baseChange A ρ).Equiv (baseChange A (ρ.quotSMulTop r)) :=
  Equiv.mk (LinearEquiv.ofBijective _ (QuotSMulTop.baseChange_mkQ_bijective hr)) fun g ↦ by
    ext v
    simp

/-- {name}`Representation.baseChangeQuotSMulTopEquiv` reduces the second factor of a pure tensor. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_tmul (ρ : Representation R G V)
    {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    ρ.baseChangeQuotSMulTopEquiv hr (a ⊗ₜ[R] v) = a ⊗ₜ[R] Submodule.Quotient.mk v :=
  (rfl)

/-- The inverse of {name}`Representation.baseChangeQuotSMulTopEquiv` lifts the second factor of a
pure tensor along the quotient map. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_symm_tmul
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    (ρ.baseChangeQuotSMulTopEquiv hr).symm (a ⊗ₜ[R] Submodule.Quotient.mk v) = a ⊗ₜ[R] v := by
  rw [← baseChangeQuotSMulTopEquiv_tmul ρ hr, Equiv.symm_apply_apply]

end Representation

end QuotSMulTop

section Intertwiner

open TensorProduct

variable {K : Type*} {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
variable {G : Type*} [Monoid G]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

namespace Representation

/-- *The intertwining defect of a base-changed map is the base change of its defect*: the
intertwining defect at {lean}`g` of {lean}`f.baseChange L` for the base-changed representations is
the base change of the defect of {lean}`f`. -/
theorem intertwiningDefectAt_baseChange (ρ : Representation K G V) (σ : Representation K G W)
    (g : G) (f : V →ₗ[K] W) :
    intertwiningDefectAt (baseChange L ρ) (baseChange L σ) g (f.baseChange L)
      = (intertwiningDefectAt ρ σ g f).baseChange L := by
  rw [intertwiningDefectAt_apply, intertwiningDefectAt_apply, LinearMap.baseChange_sub,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, baseChange_apply, baseChange_apply]

/-- The *intertwining defect* of a linear map $`f`, $`K`-linear from $`V` to $`W`: the family
$`g \mapsto \sigma(g) \circ f - f \circ \rho(g)`, whose vanishing is exactly the intertwining
condition. Writing the intertwiner space as the kernel of a single linear map is what makes it
visibly compatible with base change, $`L` being flat over {lean}`K`. -/
private def intertwiningDefect (ρ : Representation K G V) (σ : Representation K G W) :
    (V →ₗ[K] W) →ₗ[K] (G → (V →ₗ[K] W)) :=
  LinearMap.pi (intertwiningDefectAt ρ σ)

private theorem mem_ker_intertwiningDefect {ρ : Representation K G V}
    {σ : Representation K G W} {f : V →ₗ[K] W} :
    f ∈ LinearMap.ker (intertwiningDefect ρ σ) ↔ ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun g => ?_
  rw [intertwiningDefect, LinearMap.pi_apply, Pi.zero_apply, intertwiningDefectAt_eq_zero_iff]

/-- The intertwiner space is the kernel of the intertwining defect. -/
private def intertwiningMapEquivKerDefect (ρ : Representation K G V)
    (σ : Representation K G W) :
    IntertwiningMap ρ σ ≃ₗ[K] LinearMap.ker (intertwiningDefect ρ σ) where
  toFun f := ⟨f.toLinearMap, mem_ker_intertwiningDefect.mpr f.isIntertwining'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.val, mem_ker_intertwiningDefect.mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification
$`L \otimes_{K} \operatorname{Hom}_K(V, W) \simeq \operatorname{Hom}_L(L \otimes V, L \otimes W)`
carries the scalar extension of the intertwining defect at {lean}`g` to the intertwining defect at
{lean}`g` of the base-changed representations. -/
theorem intertwiningDefectAt_homBaseChangeEquiv [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) (g : G) (x : L ⊗[K] (V →ₗ[K] W)) :
    intertwiningDefectAt (baseChange L ρ) (baseChange L σ) g
        ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv x) =
      (LinearMap.isBaseChange_baseChangeHom K L V W).equiv
        ((intertwiningDefectAt ρ σ g).lTensor L x) := by
  induction x with
  | tmul a h =>
    simp only [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, LinearMap.baseChangeHom_apply,
      map_smul, intertwiningDefectAt_baseChange]
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]

variable [Module.Free K V] [Module.Finite K V]

/-- The intertwining defect commutes with scalar extension. -/
private theorem intertwiningDefect_homBaseChangeEquiv [Fintype G] [DecidableEq G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (x : L ⊗[K] (V →ₗ[K] W)) :
    intertwiningDefect (baseChange L ρ) (baseChange L σ)
        ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv x)
      = ((TensorProduct.piRight K L L _).trans
          (LinearEquiv.piCongrRight fun _ ↦ (LinearMap.isBaseChange_baseChangeHom K L V W).equiv))
          (TensorProduct.AlgebraTensorModule.lTensor L L (intertwiningDefect ρ σ) x) := by
  funext g
  simp only [intertwiningDefect, LinearMap.pi_apply, intertwiningDefectAt_homBaseChangeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, TensorProduct.piRight_apply]
  -- `x ↦ (L ⊗ defect) x g` is `L ⊗ (defect at g)`
  congr 1
  induction x <;> simp_all

/-- Pulling back the base-changed intertwining kernel along scalar extension of linear maps gives
the kernel of the scalar-extended defect. -/
private theorem comap_ker_intertwiningDefect_baseChange [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Submodule.comap ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv :
        L ⊗[K] (V →ₗ[K] W) →ₗ[L] _)
        (LinearMap.ker (intertwiningDefect (baseChange L ρ) (baseChange L σ)))
      = LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor L L
          (intertwiningDefect ρ σ)) := by
  classical
  let _ := Fintype.ofFinite G
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    intertwiningDefect_homBaseChangeEquiv]
  exact ((TensorProduct.piRight K L L (fun _ : G ↦ V →ₗ[K] W)).trans
    (LinearEquiv.piCongrRight fun _ : G ↦
      (LinearMap.isBaseChange_baseChangeHom K L V W).equiv)).map_eq_zero_iff

/-- Flat scalar extension commutes with the intertwiner space for a finite monoid and a finite
free source module. On pure tensors this is scalar multiplication of the base-changed
intertwining map ({forward}`Representation.intertwiningMapBaseChangeEquiv_tmul`). -/
noncomputable def intertwiningMapBaseChangeEquiv
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl L L)
      (intertwiningMapEquivKerDefect ρ σ)).trans <|
    (LinearMap.tensorKerEquiv L L (intertwiningDefect ρ σ)).trans <|
      (LinearEquiv.ofEq _ _ (comap_ker_intertwiningDefect_baseChange ρ σ).symm).trans <|
        (LinearEquiv.ofSubmodule' (LinearMap.isBaseChange_baseChangeHom K L V W).equiv _).trans
          (intertwiningMapEquivKerDefect (baseChange L ρ) (baseChange L σ)).symm

/-- Scalar extension of the intertwiner space sends a pure tensor to the corresponding scalar
multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquiv_tmul
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (a : L) (f : IntertwiningMap ρ σ) :
    ρ.intertwiningMapBaseChangeEquiv σ (a ⊗ₜ[K] f) = a • f.baseChange L := by
  ext v
  simp [intertwiningMapBaseChangeEquiv, intertwiningMapEquivKerDefect, IsBaseChange.equiv_tmul]

/-- The inverse comparison sends a base-changed intertwining map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquiv_symm_baseChange
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (f : IntertwiningMap ρ σ) :
    (ρ.intertwiningMapBaseChangeEquiv σ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquiv_tmul, one_smul]

end Representation

end Intertwiner

section LinHom

open TensorProduct

variable {K : Type*} {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

namespace Representation

/-- *Scalar extension commutes with the representation on $`\operatorname{Hom}`.* For {lean}`V`
finite projective, the identification
$`L \otimes_K \operatorname{Hom}_K(V, W) \simeq \operatorname{Hom}_L(L \otimes_K V, L \otimes_K W)`
intertwines the scalar extension of {lean}`linHom ρ σ` with {name}`linHom` of the scalar extensions.
-/
noncomputable def baseChangeLinHomEquiv [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) :
    (baseChange L (linHom ρ σ)).Equiv (linHom (baseChange L ρ) (baseChange L σ)) :=
  .mk (LinearMap.isBaseChange_baseChangeHom K L V W).equiv fun g ↦ LinearMap.ext fun x ↦ by
    induction x with
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul a f =>
      ext v
      simp [IsBaseChange.equiv_tmul, linHom_apply, LinearMap.baseChange_comp]

/-- {name}`Representation.baseChangeLinHomEquiv` sends $`a \otimes f` to {lean}`a` times the scalar
extension of {lean}`f`. -/
@[simp]
theorem baseChangeLinHomEquiv_tmul [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) (a : L) (f : V →ₗ[K] W) :
    baseChangeLinHomEquiv ρ σ (a ⊗ₜ f) = a • f.baseChange L := by
  simp [baseChangeLinHomEquiv, IsBaseChange.equiv_tmul]

end Representation

end LinHom

namespace TauCeti

section PermutationRepresentation

section PermutationModule

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

/-- *The base change of a permutation representation is the permutation representation over the
target ring*: extending the scalars of $`R[X]` along the structure map $`R \to A` of an
{lean}`R`-algebra {lean}`A` gives $`A[X]`, equivariantly for a monoid acting on {lean}`X`. Nothing
is asked of that structure map — {lean}`A` need not contain {lean}`R` — beyond its being an
{lean}`R`-algebra. Both sides are free on the basis {lean}`X` and the identification matches those
basis vectors, which the two actions permute in the same way. -/
noncomputable def baseChangeOfMulActionEquiv :
    (Representation.baseChange A (Representation.ofMulAction R G X)).Equiv
      (Representation.ofMulAction A G X) :=
  Representation.Equiv.mk
    (((MonoidAlgebra.basis X R).baseChange A).equiv (MonoidAlgebra.basis X A) (Equiv.refl X))
    fun g => by
      have h (x : X) :
          ((MonoidAlgebra.basis X R).baseChange A).equiv (MonoidAlgebra.basis X A)
              (Equiv.refl X) (1 ⊗ₜ[R] MonoidAlgebra.single x 1) = MonoidAlgebra.single x 1 := by
        simpa only [Module.Basis.baseChange_apply, MonoidAlgebra.basis_apply, Equiv.refl_apply]
          using (((MonoidAlgebra.basis X R).baseChange A).equiv_apply x
            (MonoidAlgebra.basis X A) (Equiv.refl X))
      apply ((MonoidAlgebra.basis X R).baseChange A).ext
      intro x
      simp [Module.Basis.baseChange_apply, h]

variable {R A X}

/-- {name}`TauCeti.baseChangeOfMulActionEquiv` on the pure tensors spanning the scalar extension. -/
@[simp]
theorem baseChangeOfMulActionEquiv_tmul_single (a : A) (x : X) (r : R) :
    baseChangeOfMulActionEquiv R A G X (a ⊗ₜ[R] MonoidAlgebra.single x r)
      = MonoidAlgebra.single x (r • a) := by
  have h : baseChangeOfMulActionEquiv R A G X (1 ⊗ₜ[R] MonoidAlgebra.single x 1) =
      MonoidAlgebra.single x 1 := by
    simpa only [baseChangeOfMulActionEquiv, Representation.Equiv.mk_apply,
      Module.Basis.baseChange_apply, MonoidAlgebra.basis_apply, Equiv.refl_apply]
      using (((MonoidAlgebra.basis X R).baseChange A).equiv_apply x
        (MonoidAlgebra.basis X A) (Equiv.refl X))
  have ht : a ⊗ₜ[R] MonoidAlgebra.single x r =
      (r • a) • (1 ⊗ₜ[R] MonoidAlgebra.single x 1) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [TensorProduct.smul_tmul]
    simp only [MonoidAlgebra.smul_single', mul_one]
  rw [ht, map_smul, h]
  simp only [MonoidAlgebra.smul_single', mul_one]

/-- {name}`TauCeti.baseChangeOfMulActionEquiv` carries the element of $`A[X]` supported at {lean}`x`
with coefficient {lean}`a` back to the pure tensor $`a \otimes \operatorname{single}(x, 1)`; at
$`a = 1` this matches the two bases. -/
@[simp]
theorem baseChangeOfMulActionEquiv_symm_single (a : A) (x : X) :
    (baseChangeOfMulActionEquiv R A G X).symm (MonoidAlgebra.single x a)
      = a ⊗ₜ[R] MonoidAlgebra.single x 1 := by
  have h : baseChangeOfMulActionEquiv R A G X (a ⊗ₜ[R] MonoidAlgebra.single x 1)
      = MonoidAlgebra.single x a := by
    rw [baseChangeOfMulActionEquiv_tmul_single, one_smul]
  rw [← h, Representation.Equiv.symm_apply_apply]

/-- On $`1 \otimes x` the identification $`A \otimes_R R[G] \cong A[G]` extends the coefficients of
{lean}`x` along the structure map $`R \to A`. -/
theorem baseChangeOfMulActionEquiv_one_tmul (x : MonoidAlgebra R G) :
    baseChangeOfMulActionEquiv R A G G (1 ⊗ₜ x) =
      MonoidAlgebra.mapAlgHom G (Algebra.ofId R A) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  | single g r => simp [Algebra.smul_def]

/-- The identification $`A \otimes_R R[X] \cong A[X]` maps $`1 \otimes v` to {lean}`v` with its
coefficients mapped to {lean}`A`. -/
@[simp]
theorem coeff_baseChangeOfMulActionEquiv_one_tmul (v : MonoidAlgebra R X) (x : X) :
    (baseChangeOfMulActionEquiv R A G X (1 ⊗ₜ v)).coeff x = algebraMap R A (v.coeff x) := by
  classical
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [TensorProduct.tmul_add, map_add, MonoidAlgebra.coeff_add, add_apply, hv,
      hw]
  | single y r =>
    rw [baseChangeOfMulActionEquiv_tmul_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp [Algebra.smul_def]

end PermutationModule

section Comap

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

/-- *The base change of a permutation module is a permutation representation.* At $`R = \mathbb{Z}`
this says that extending the scalars of the permutation lattice
$`\mathbb{Z}[X] = X \to_0 \mathbb{Z}` along $`\mathbb{Z} \to A` gives the permutation representation
$`A[X]`: the reduction of $`\mathbb{Z}[X]` modulo a prime is $`k[X]`, and its rationalization is
$`\mathbb{Q}[X]`. It is {name}`TauCeti.ofDistribMulActionComapEquiv` base-changed along
{name}`Representation.Equiv.baseChange` and followed by {name}`TauCeti.baseChangeOfMulActionEquiv`.
-/
noncomputable def baseChangeComapEquiv :
    (Representation.baseChange A
        (Representation.ofDistribMulAction R G (X →₀ R))).Equiv
      (Representation.ofMulAction A G X) :=
  ((ofDistribMulActionComapEquiv R G X).baseChange A).trans (baseChangeOfMulActionEquiv R A G X)

variable {R A X}

/-- {name}`TauCeti.baseChangeComapEquiv` on the pure tensors spanning the scalar extension. -/
@[simp]
theorem baseChangeComapEquiv_tmul_single (a : A) (x : X) (r : R) :
    baseChangeComapEquiv R A G X (a ⊗ₜ[R] Finsupp.single x r)
      = MonoidAlgebra.single x (r • a) := by
  simp only [baseChangeComapEquiv, Representation.Equiv.trans_apply,
    Representation.Equiv.baseChange_tmul, ofDistribMulActionComapEquiv_apply,
    MonoidAlgebra.ofCoeff_single, baseChangeOfMulActionEquiv_tmul_single]

/-- {name}`TauCeti.baseChangeComapEquiv` carries the element of $`A[X]` supported at {lean}`x` with
coefficient {lean}`a` back to the pure tensor $`a \otimes \operatorname{single}(x, 1)`. -/
@[simp]
theorem baseChangeComapEquiv_symm_single (a : A) (x : X) :
    (baseChangeComapEquiv R A G X).symm (MonoidAlgebra.single x a)
      = a ⊗ₜ[R] Finsupp.single x 1 := by
  have h : baseChangeComapEquiv R A G X (a ⊗ₜ[R] Finsupp.single x 1)
      = MonoidAlgebra.single x a := by
    rw [baseChangeComapEquiv_tmul_single, one_smul]
  rw [← h, Representation.Equiv.symm_apply_apply]

end Comap

end PermutationRepresentation

section FDRepBaseChange

open CategoryTheory MonoidalCategory TensorProduct

universe u v

variable {k : Type u} (k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
  {G : Type v} [Monoid G]

/-- *Base change of an equivariant map.* An equivariant map $`V \to W` extends to the equivariant
map $`k' \otimes_{k} V \to k' \otimes_{k} W` that acts on the second factor. -/
noncomputable def baseChangeFDRepHom {V W : FDRep k G} (φ : V ⟶ W) :
    (FDRep.of (Representation.baseChange k' V.ρ) : FDRep k' G) ⟶
      FDRep.of (Representation.baseChange k' W.ρ) where
  hom := FGModuleCat.ofHom (LinearMap.baseChange k' φ.hom.hom.hom)
  comm g := FGModuleCat.hom_ext <| by
    rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
      FDRep.hom_hom_action_ρ, FDRep.of_ρ', FDRep.of_ρ', Representation.baseChange_apply,
      Representation.baseChange_apply, FGModuleCat.hom_hom_ofHom,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange k') (FDRep.hom_hom_hom_comm φ g)

/-- The linear map underlying the base change of an equivariant map is the base change of the
linear map underlying it. -/
@[simp]
theorem baseChangeFDRepHom_hom_hom_hom {V W : FDRep k G} (φ : V ⟶ W) :
    (baseChangeFDRepHom k' φ).hom.hom.hom = LinearMap.baseChange k' φ.hom.hom.hom := (rfl)

-- Proved by `TauCeti.baseChangeFDRepHom_hom_hom_hom` followed by
-- `LinearMap.baseChange_eq_lTensor`. This is the reading
-- `TauCeti.shortExact_map_baseChangeFDRep` needs, the flatness lemmas being stated for
-- `LinearMap.lTensor`.
/-- *The function underlying the base change of an equivariant map is {name}`LinearMap.lTensor`
applied to $`k'`* of the function underlying it, the two maps differing only in the ring they are
linear over. -/
theorem coe_baseChangeFDRepHom_hom_hom_hom {V W : FDRep k G} (φ : V ⟶ W) :
    ⇑(baseChangeFDRepHom k' φ).hom.hom.hom = ⇑(LinearMap.lTensor k' φ.hom.hom.hom) := by
  rw [baseChangeFDRepHom_hom_hom_hom, LinearMap.baseChange_eq_lTensor]

/-- *Base change of equivariant maps is additive.* -/
theorem baseChangeFDRepHom_add {V W : FDRep k G} (φ ψ : V ⟶ W) :
    baseChangeFDRepHom k' (φ + ψ) = baseChangeFDRepHom k' φ + baseChangeFDRepHom k' ψ :=
  Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by simp [LinearMap.baseChange_add]

-- The body is exposed because the type of `(baseChangeFDRep k').map φ` mentions
-- `(baseChangeFDRep k').obj`, so `TauCeti.baseChangeFDRep_map` does not even typecheck against an
-- opaque `obj`. The body of `TauCeti.baseChangeFDRepHom` remains unexposed, with its underlying
-- linear map described by `TauCeti.baseChangeFDRepHom_hom_hom_hom`.
/-- *Scalar extension as a functor on finitely generated representations.* Over commutative rings,
it sends a representation $`V` of {lean}`G` over {lean}`k` to $`k' \otimes_{k} V` with $`g` acting
by $`1 \otimes \rho_V(g)`, and an equivariant map to its base change. -/
@[expose]
noncomputable def baseChangeFDRep : FDRep k G ⥤ FDRep k' G where
  obj V := FDRep.of (Representation.baseChange k' V.ρ)
  map φ := baseChangeFDRepHom k' φ
  map_id V := Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by simp [LinearMap.baseChange_id]
  map_comp φ ψ := Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by
    simp [LinearMap.baseChange_comp]

-- Deliberately not a `simp` lemma: it is an equation between *objects* of `FDRep k' G`, which
-- has no business in the global `simp` set.
/-- The functor takes a representation to its scalar extension. -/
theorem baseChangeFDRep_obj (V : FDRep k G) :
    (baseChangeFDRep k').obj V = FDRep.of (Representation.baseChange k' V.ρ) := (rfl)

-- Deliberately not a `simp` lemma, for two independent reasons. At default priority it pre-empts
-- `Functor.map_id`, `Functor.map_comp` and `Functor.map_add`. And even at low priority, rewriting
-- with it leaves the surrounding implicit object arguments as `(baseChangeFDRep k').obj _`, while
-- the right-hand side has objects `FDRep.of _`; these agree only above reducible transparency, so
-- `eq_self` and `baseChangeFDRepHom_hom_hom_hom` no longer match.
/-- The functor takes an equivariant map to its base change. -/
theorem baseChangeFDRep_map {V W : FDRep k G} (φ : V ⟶ W) :
    (baseChangeFDRep k').map φ = baseChangeFDRepHom k' φ := (rfl)

instance : (baseChangeFDRep (k := k) k' (G := G)).Additive where
  map_add {_ _ φ ψ} := baseChangeFDRepHom_add k' φ ψ

/-- *The tensor unit is preserved*: $`k' \otimes_{k} k` is the trivial representation on {lean}`k'`.
-/
noncomputable def baseChangeFDRepUnitIso :
    (FDRep.of (Representation.baseChange k' (𝟙_ (FDRep k G)).ρ) : FDRep k' G) ≅
      𝟙_ (FDRep k' G) :=
  (AlgebraTensorModule.rid k k' k').toFDRepIso fun g z => by
    rw [FDRep.of_ρ', Representation.baseChange_apply, FDRep.tensorUnit_ρ, FDRep.tensorUnit_ρ]
    induction z using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y _ _ => simp_all

/-- *Tensor products are preserved*: extending the scalars of a tensor product of
representations gives the tensor product over {lean}`k'` of the extensions. -/
noncomputable def baseChangeFDRepTensorIso (X Y : FDRep k G) :
    (FDRep.of (Representation.baseChange k' (X ⊗ Y).ρ) : FDRep k' G) ≅
      FDRep.of (Representation.baseChange k' X.ρ) ⊗
        FDRep.of (Representation.baseChange k' Y.ρ) :=
  (AlgebraTensorModule.distribBaseChange k k' X Y).toFDRepIso fun g z => by
    rw [FDRep.of_ρ', Representation.baseChange_apply, FDRep.tensor_ρ, FDRep.tensor_ρ,
      FDRep.of_ρ', FDRep.of_ρ', Representation.baseChange_apply, Representation.baseChange_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
        induction x using TensorProduct.inductionOn with
        | tmul p q =>
            rw [LinearMap.baseChange_tmul, TensorProduct.map_tmul,
              AlgebraTensorModule.distribBaseChange_tmul,
              AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
              LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
    | add x y hx hy => simp_all

end FDRepBaseChange

end TauCeti

end BaseChangeConstructions

/-! ### {forward_lean}`ZMod n`-representations as their own reductions -/

open TensorProduct

namespace Representation

variable {n : ℕ} {G : Type*} [Monoid G] {W : Type*} [AddCommGroup W] [Module (ZMod n) W]

/-- *The reduction of a {lean}`ZMod n`-module is itself*: $`r \otimes w \mapsto r \cdot w` is a
{lean}`G`-equivariant {lean}`ZMod n`-linear isomorphism
$`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} W \simeq W` for every representation {lean}`ρ` of
{lean}`G` over {lean}`ZMod n`. It is Mathlib's {name}`TensorProduct.lidOfCompatibleSMul`, which
applies because every element of {lean}`ZMod n` is the image of an integer. -/
noncomputable def baseChangeRestrictScalarsIntEquiv (ρ : Representation (ZMod n) G W) :
    (baseChange (ZMod n) (ρ.restrictScalars ℤ)).Equiv ρ :=
  haveI : CompatibleSMul ℤ (ZMod n) (ZMod n) W :=
    .of_algebraMap_surjective _ _ ZMod.intCast_surjective
  .mk (TensorProduct.lidOfCompatibleSMul ℤ (ZMod n) W) fun g ↦ by
    ext w
    simp [TensorProduct.lidOfCompatibleSMul_tmul, baseChange_apply]

/-- The equivalence $`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} W \simeq W` is the scalar
multiplication on pure tensors. -/
@[simp]
theorem baseChangeRestrictScalarsIntEquiv_tmul (ρ : Representation (ZMod n) G W) (r : ZMod n)
    (w : W) : ρ.baseChangeRestrictScalarsIntEquiv (r ⊗ₜ w) = r • w := by
  rw [baseChangeRestrictScalarsIntEquiv, Equiv.mk_apply, TensorProduct.lidOfCompatibleSMul_tmul]

end Representation
