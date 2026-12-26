/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the column module carries the matrix action of `Mathlib.LinearAlgebra.Matrix.Action`,
-- and the length of the regular module appears in the exported statements.
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.RingTheory.Length
-- Non-public: used only inside proofs.  Reindexing a matrix ring, and the comparison of simple
-- modules over a simple Artinian ring (which brings with it simplicity and semisimplicity of a
-- matrix ring over a division ring) are the engines of the arguments below; neither is mentioned
-- by an exported statement.  Invariance of length under a bijective semilinear map comes from
-- `TauCeti.RingTheory.Length`.
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Semisimple.SimpleArtinian
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree and the division ring of a matrix presentation are invariants

Artin--Wedderburn presents a simple Artinian ring as a matrix ring $`\operatorname{Mat}_i(D)` over a
division ring, and a semisimple ring as a finite product of such blocks. Mathlib supplies the
presentation but says nothing about how much of it is determined by the ring:
{name (scope := "TauCeti.RingTheory.Semisimple.BlockCount")}`RingEquiv.card_blocks_eq` shows the
_number_ of blocks is an invariant and
{name (scope := "TauCeti.RingTheory.Semisimple.Wedderburn.Blocks")}`RingEquiv.exists_simpleSubmodule_of_pi`
matches the blocks with the simple modules, but both are silent about the two remaining pieces of
data, the size $`\iota` of a block and its division ring $`D`. This file determines both, for a
_single_ block: it does not treat a product of blocks;
{name (scope := "TauCeti.RingTheory.Semisimple.Wedderburn.Uniqueness")}`RingEquiv.wedderburn_blocks_unique`
applies the result here after matching the factors of two product presentations.

The content is a description of those two data of $`A = \operatorname{Mat}_i(D)` in terms that
transport along a ring isomorphism. The *column module* $`\iota \to D`, on which $`A` acts by
{name}`Matrix.mulVec`, is a simple $`A`-module ({forward}`TauCeti.Matrix.isSimpleModule_pi`), its
endomorphism ring is $`D^{mop}` ({forward}`TauCeti.Matrix.mulOppositeRingEquivEnd`), and the regular
module is the direct sum of the $`\operatorname{card}(\iota)` columns
({forward}`TauCeti.Matrix.linearEquivPi`). So the _size_ is the length of the regular module, and
the _division ring_ is the opposite endomorphism ring of a minimal left ideal. Both are manifestly
invariant, and a ring isomorphism $`f : R \simeq_{+*} \operatorname{Mat}_i(D)`, read through
{name}`RingEquiv.toSemilinearEquiv` as an $`f`-semilinear isomorphism of regular modules, carries
them back to $`R`. For a $`K`-algebra presentation, the same transport is upgraded to an algebra
equivalence of endomorphism rings, so the resulting comparison keeps the chosen base algebra fixed.

## Main results

* {forward}`TauCeti.Matrix.isSimpleModule_pi`, {forward}`TauCeti.Matrix.mulOppositeRingEquivEnd`,
  {forward}`TauCeti.Matrix.mulOppositeAlgEquivEnd`, {forward}`TauCeti.Matrix.linearEquivPi`: the
  column module of $`\operatorname{Mat}_i(D)` is simple with endomorphism ring $`D^{mop}`, as a ring
  and over any shared base algebra, and the regular module is $`\operatorname{card}(\iota)` copies
  of it.
* {forward}`TauCeti.Matrix.mopLinearEquivPi`: dually, the regular right module
  $`\operatorname{Mat}_i(D)^{mop}` is $`\operatorname{card}(\iota)` copies of the row module
  $`\iota \to D`.
* {forward}`TauCeti.length_eq_card_of_ringEquiv_matrix`: a ring presented as
  $`\operatorname{Mat}_i(D)` has regular module of length $`\operatorname{card}(\iota)`.
* {forward}`TauCeti.nonempty_end_ringEquiv_of_ringEquiv_matrix` and
  {forward}`TauCeti.nonempty_end_algEquiv_of_algEquiv_matrix`: for a ring presented as
  $`\operatorname{Mat}_i(D)`, the endomorphism ring of any simple left ideal is $`D^{mop}`, with an
  algebra-linear form over a shared base.
* {forward}`TauCeti.card_eq_of_ringEquiv_matrix`,
  {forward}`TauCeti.nonempty_ringEquiv_of_ringEquiv_matrix` and the packaged
  {forward}`TauCeti.wedderburn_data_unique`: *two matrix presentations of the same ring have the
  same size and isomorphic division rings.* Their algebra-linear counterparts are
  {forward}`TauCeti.nonempty_algEquiv_of_algEquiv_matrix` and
  {forward}`TauCeti.nonempty_algEquiv_matrix_iff`.
* {forward}`TauCeti.nonempty_ringEquiv_matrix_iff`: the resulting classification, that
  $`\operatorname{Mat}_i(D) \simeq_{+*} \operatorname{Mat}_\kappa(E)` holds exactly when $`\iota`
  and $`\kappa` have the same cardinality and $`D \simeq_{+*} E`, with
  {forward}`TauCeti.nonempty_algEquiv_matrix_iff` its algebra-linear counterpart.

## Implementation notes

The index type $`\iota` is an arbitrary {name}`Fintype`, not {forward_lean}`Fin n`; the
{forward_lean}`Fin n` shape that the Artin--Wedderburn theorems produce is the corollary
{forward}`TauCeti.wedderburn_data_unique`. {forward_lean}`Nonempty ι` is essential and not
decoration wherever the division ring is involved: $`\operatorname{Mat}_\emptyset(D)` is the trivial
ring for every $`D`, so an empty block determines no $`D` at all. It is the hypothesis $`n \ne 0`
supplies in {name}`IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing` and in
{name (scope := "TauCeti.RingTheory.Semisimple.BlockCount")}`RingEquiv.card_blocks_eq`. The
statements about the size alone hold for every $`\iota`, the empty case saying that the trivial ring
has regular module of length $`0`, and are stated without it. When two presentations are compared,
nonemptiness is needed for one of them only: it makes the ring nontrivial, and the other index is
then nonempty as well.

The Artin--Wedderburn invariance results are stated for the _left_ regular module, matching the
convention of {name}`IsSemisimpleRing`, so the simple module is the column module -- on which a
matrix acts by {name}`Matrix.mulVec` -- and the endomorphism ring, acting on the other side, comes
out as $`D^{mop}` rather than $`D`. This is also Mathlib's convention in
{name}`IsSimpleRing.exists_ringEquiv_matrix_end_mulOpposite`. The _right_ regular module appears
only in {forward}`TauCeti.Matrix.mopLinearEquivPi`, which decomposes it into rows -- on which a
matrix acts by {name}`Matrix.vecMul` -- for the right-module Morita isomorphism
{name (scope := "TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Matrix")}`TauCeti.KZero.matrixEquiv`.

Note that {forward_lean}`DecidableEq ι` is needed to make $`\operatorname{Mat}_i(D)` a ring, but not
to state the ring-equivalence transport results, whose types mention only the multiplication and
addition of $`\operatorname{Mat}_i(D)`; those are therefore stated without it and use
{tactic}`classical` internally. The algebra-equivalence counterparts do assume
{forward_lean}`DecidableEq ι`, because the $`K`-{name}`Algebra` instance on
$`\operatorname{Mat}_i(D)` uses the full matrix-ring structure.

The matching of the blocks of two product presentations is proved downstream in
{module -checked}`TauCeti.RingTheory.Semisimple.Wedderburn.Uniqueness`: the coordinate central
idempotents recover the factor permutation, and the theorem in this file then identifies the data in
each factor.

## References

See T. Y. Lam, _A First Course in Noncommutative Rings_, GTM 131, §3, or C. W. Curtis and
I. Reiner, _Representation Theory of Finite Groups and Associative Algebras_, §26.
-/

public section

namespace TauCeti

open Matrix

section Block

variable {ι : Type*} [Fintype ι] {D : Type*}

section DivisionSemiring

variable [DivisionSemiring D]

/-- *A nonzero column vector generates the column module.* Over a division semiring one can solve
$`A v = w` for $`A` as soon as $`v \ne 0`: put {lean}`w` in the column of $`A` indexed by a
coordinate where {lean}`v` does not vanish, scaled by the inverse of that coordinate. -/
theorem Matrix.exists_mulVec_eq {v : ι → D} (hv : v ≠ 0) (w : ι → D) :
    ∃ A : Matrix ι ι D, A *ᵥ v = w := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  rw [Pi.zero_apply] at hj
  refine ⟨Matrix.of fun i k ↦ if k = j then w i * (v j)⁻¹ else 0, funext fun i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [mul_assoc, inv_mul_cancel₀ hj]
  · intro k _ hk
    simp [hk]
  · simp

end DivisionSemiring

section Semiring

variable [DecidableEq ι] [Semiring D]

/-- Right multiplication by an element of {lean}`D` on column vectors.  It commutes with left
multiplication by a matrix, so it is an endomorphism of the column module, and these are all of
them ({forward}`TauCeti.Matrix.mulOppositeRingEquivEnd`). -/
def Matrix.rightMul (d : D) : Module.End (Matrix ι ι D) (ι → D) where
  toFun v i := v i * d
  map_add' u v := funext fun i ↦ add_mul ..
  map_smul' A v := funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

-- The definitions in this file are deliberately not `@[expose]`d: the `simp` lemmas below are the
-- interface, and they are proved through the equation lemmas rather than by `rfl`.
@[simp]
theorem Matrix.rightMul_apply (d : D) (v : ι → D) (i : ι) : Matrix.rightMul d v i = v i * d := by
  simp [Matrix.rightMul]

variable (ι D) in
/-- *The regular module of a matrix ring is the direct sum of its columns.* Left multiplication acts
on each column separately, so $`\operatorname{Mat}_i(D)` is {lean}`Fintype.card ι` copies of the
column module. -/
def Matrix.linearEquivPi : Matrix ι ι D ≃ₗ[Matrix ι ι D] (ι → (ι → D)) where
  toFun A j i := A i j
  invFun f := Matrix.of fun i j ↦ f j i
  map_add' _ _ := rfl
  map_smul' B A := funext fun j ↦ funext fun i ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Matrix.linearEquivPi_apply (A : Matrix ι ι D) (j i : ι) :
    Matrix.linearEquivPi ι D A j i = A i j := by
  simp only [Matrix.linearEquivPi]
  rfl

@[simp]
theorem Matrix.linearEquivPi_symm_apply (f : ι → ι → D) (i j : ι) :
    (Matrix.linearEquivPi ι D).symm f i j = f j i := by
  simp only [Matrix.linearEquivPi]
  rfl

variable (ι D) in
/-- *The regular right module of a matrix ring is the direct sum of its rows.* Right multiplication
acts on each row separately, so $`\operatorname{Mat}_i(D)^{mop}`, the right regular module, is
{lean}`Fintype.card ι` copies of the row module $`\iota \to D`, on which matrices act by
{name}`Matrix.vecMul`. -/
def Matrix.mopLinearEquivPi : (Matrix ι ι D)ᵐᵒᵖ ≃ₗ[(Matrix ι ι D)ᵐᵒᵖ] (ι → (ι → D)) where
  toFun A i j := A.unop i j
  invFun f := MulOpposite.op (Matrix.of f)
  map_add' _ _ := rfl
  map_smul' B A := funext fun i ↦ funext fun j ↦ by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem Matrix.mopLinearEquivPi_apply (A : (Matrix ι ι D)ᵐᵒᵖ) (i j : ι) :
    Matrix.mopLinearEquivPi ι D A i j = A.unop i j := by
  simp only [Matrix.mopLinearEquivPi]
  rfl

@[simp]
theorem Matrix.mopLinearEquivPi_symm_apply (f : ι → ι → D) :
    (Matrix.mopLinearEquivPi ι D).symm f = MulOpposite.op (Matrix.of f) := by
  simp only [Matrix.mopLinearEquivPi]
  rfl

end Semiring

section DivisionRing

variable [DecidableEq ι] [DivisionRing D]

/-- *The column module of a matrix ring over a division ring is simple.* This is the simple module
of the Wedderburn block $`\operatorname{Mat}_i(D)`; since a matrix ring over a division ring is
simple Artinian, every simple $`\operatorname{Mat}_i(D)`-module is isomorphic to it. -/
instance Matrix.isSimpleModule_pi [Nonempty ι] :
    IsSimpleModule (Matrix ι ι D) (ι → D) := by
  have : IsSimpleOrder (Submodule (Matrix ι ι D) (ι → D)) := by
    refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_⟩
    obtain ⟨v, hvN, hv⟩ := N.exists_mem_ne_zero_of_ne_bot hN
    refine eq_top_iff.mpr fun w _ ↦ ?_
    obtain ⟨A, hA⟩ := Matrix.exists_mulVec_eq hv w
    exact hA ▸ N.smul_mem A hvN
  exact ⟨⟩

variable (ι D) in
/-- *The endomorphism ring of the column module of $`\operatorname{Mat}_i(D)` is $`D^{mop}`.* An
endomorphism commutes with the matrices carrying one coordinate to another, so it is right
multiplication by the single scalar recording its value at a standard basis vector. The
multiplication is reversed because the scalars act on the side opposite to the matrices. -/
noncomputable def Matrix.mulOppositeRingEquivEnd [Nonempty ι] :
    Dᵐᵒᵖ ≃+* Module.End (Matrix ι ι D) (ι → D) :=
  RingEquiv.ofBijective
    ({ toFun d := Matrix.rightMul d.unop
       map_one' := by ext v i; simp
       map_mul' d e := by ext v i; simp [mul_assoc]
       map_zero' := by ext v i; simp
       map_add' d e := by ext v i; simp [mul_add] } :
      Dᵐᵒᵖ →+* Module.End (Matrix ι ι D) (ι → D)) <| by
    obtain ⟨j⟩ := ‹Nonempty ι›
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
      have := congrFun
        (congrArg (fun g : Module.End (Matrix ι ι D) (ι → D) ↦ g (Pi.single j 1)) hd) j
      simpa using this
    · -- The value of `f` at the `j`-th standard basis vector determines `f`.
      intro f
      refine ⟨MulOpposite.op (f (Pi.single j 1) j), ?_⟩
      ext v i
      -- Each `v` is the image of that basis vector under the matrix with `v` in the `j`-th column.
      have hA : Matrix.mulVec (Matrix.of fun i k ↦ if k = j then v i else 0)
          (Pi.single j (1 : D)) = v := by
        refine funext fun i ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] <;> simp +contextual
      have hf := congrFun
        (f.map_smul (Matrix.of fun i k ↦ if k = j then v i else 0) (Pi.single j 1)) i
      rw [Matrix.smul_eq_mulVec, hA] at hf
      rw [hf]
      simp [Matrix.mulVec, dotProduct]

@[simp]
theorem Matrix.mulOppositeRingEquivEnd_apply [Nonempty ι] (d : Dᵐᵒᵖ) :
    Matrix.mulOppositeRingEquivEnd ι D d = Matrix.rightMul d.unop := by
  simp [Matrix.mulOppositeRingEquivEnd]

variable (K : Type*) [CommSemiring K] [Algebra K D]

variable (ι D) in
/-- *The endomorphism algebra of the column module of $`\operatorname{Mat}_i(D)` is $`D^{mop}`.*

This is the algebra-linear refinement of {name}`TauCeti.Matrix.mulOppositeRingEquivEnd`. The scalar
from {lean}`K` acts on a column on the left, while the displayed endomorphism acts on the right;
these agree because the image of {lean}`K` is central in every {lean}`K`-algebra. -/
noncomputable def Matrix.mulOppositeAlgEquivEnd [Nonempty ι] :
    Dᵐᵒᵖ ≃ₐ[K] Module.End (Matrix ι ι D) (ι → D) :=
  AlgEquiv.ofCommutes (R := K) (e := Matrix.mulOppositeRingEquivEnd ι D) fun k => by
    ext v i
    simpa [Matrix.rightMul_apply, Algebra.smul_def] using (Algebra.commutes k (v i)).symm

/-- The algebra equivalence with the endomorphisms of the column module sends {lean}`d` to right
multiplication by {lean}`d.unop`. -/
@[simp]
theorem Matrix.mulOppositeAlgEquivEnd_apply [Nonempty ι] (d : Dᵐᵒᵖ) :
    Matrix.mulOppositeAlgEquivEnd ι D K d = Matrix.rightMul d.unop := by
  simp [Matrix.mulOppositeAlgEquivEnd]

variable (ι D) in
/-- *The regular module of $`\operatorname{Mat}_i(D)` has length {lean}`Fintype.card ι`*: it is the
direct sum of its {lean}`Fintype.card ι` columns, and each column is simple. For empty {lean}`ι`
both sides are $`0`, the ring being trivial. -/
theorem Matrix.length_self_eq_card :
    Module.length (Matrix ι ι D) (Matrix ι ι D) = Fintype.card ι := by
  rw [(Matrix.linearEquivPi ι D).length_eq, Module.length_pi_of_fintype]
  rcases isEmpty_or_nonempty ι with h | h <;> simp

end DivisionRing

end Block

section Transport

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {D : Type*} [DivisionRing D]

/-- *The size of a matrix presentation is the length of the regular module*, hence an invariant of
the ring: a ring isomorphism $`f : R \simeq_{+*} \operatorname{Mat}_i(D)` is an {lean}`f`-semilinear
isomorphism of regular modules, so it identifies the two lattices of left ideals. -/
theorem length_eq_card_of_ringEquiv_matrix (f : R ≃+* Matrix ι ι D) :
    Module.length R R = Fintype.card ι := by
  classical
  have hpair := RingHomInvPair.of_ringEquiv f
  have := hpair.symm
  rw [← Matrix.length_self_eq_card ι D]
  exact f.toSemilinearEquiv.toLinearMap.length_eq_of_bijective f.toSemilinearEquiv.bijective

section Algebra

variable {K : Type*} [CommSemiring K] [Algebra K R] [Algebra K D]

private noncomputable def conjAlgEquivOfAlgEquiv
    {S M N : Type*} [Semiring S] [Algebra K S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    [Module K M] [Module K N] [IsScalarTower K R M] [IsScalarTower K S N]
    (f : R ≃ₐ[K] S)
    [RingHomInvPair (f.toRingEquiv : R →+* S) f.toRingEquiv.symm]
    [RingHomInvPair (f.toRingEquiv.symm : S →+* R) f.toRingEquiv]
    (e : M ≃ₛₗ[(f.toRingEquiv : R →+* S)] N) :
    Module.End R M ≃ₐ[K] Module.End S N :=
  AlgEquiv.ofCommutes (R := K) (e := e.conjRingEquiv) fun k => by
    apply LinearMap.ext
    intro x
    simp only [LinearEquiv.conjRingEquiv_apply_apply, Module.algebraMap_end_apply]
    rw [← IsScalarTower.algebraMap_smul R k (e.symm x),
      ← IsScalarTower.algebraMap_smul S k x]
    simp only [e.map_smulₛₗ, e.apply_symm_apply, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv, f.commutes]

/-- *The endomorphism algebra of a simple left ideal determines the division algebra in an
algebra presentation.*

This is the algebra-linear refinement of
{forward}`TauCeti.nonempty_end_ringEquiv_of_ringEquiv_matrix`. Conjugation along the semilinear
transport of the ideal preserves {lean}`K` because the presentation is a {lean}`K`-algebra
equivalence; conjugation between the two simple modules is already linear over the matrix algebra.
-/
theorem nonempty_end_algEquiv_of_algEquiv_matrix
    (f : R ≃ₐ[K] Matrix ι ι D) (I : Submodule R R) [IsSimpleModule R I] :
    Nonempty (Module.End R I ≃ₐ[K] Dᵐᵒᵖ) := by
  classical
  have : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    have : Subsingleton R := f.toEquiv.subsingleton
    have := Module.subsingleton R I
    have := IsSimpleModule.nontrivial R I
    exact not_subsingleton I inferInstance
  have hpair := RingHomInvPair.of_ringEquiv f.toRingEquiv
  have := hpair.symm
  have key : IsSimpleModule (Matrix ι ι D)
      (Submodule.orderIsoMapComap f.toRingEquiv.toSemilinearEquiv I) :=
    isSimpleModule_iff_isAtom.mpr
      (((Submodule.orderIsoMapComap f.toRingEquiv.toSemilinearEquiv).isAtom_iff I).mpr
        (isSimpleModule_iff_isAtom.mp ‹_›))
  obtain ⟨g⟩ := IsIsotypicOfType.of_isSimpleRing (Matrix ι ι D) (ι → D) (Matrix ι ι D)
    (Submodule.orderIsoMapComap f.toRingEquiv.toSemilinearEquiv I)
  let e := f.toRingEquiv.toSemilinearEquiv.submoduleMap I
  exact ⟨((conjAlgEquivOfAlgEquiv f e).trans (g.conjAlgEquiv K)).trans
    (Matrix.mulOppositeAlgEquivEnd ι D K).symm⟩

end Algebra

/-- *The division ring of a matrix presentation is the opposite endomorphism ring of any simple
left ideal*, hence an invariant of the ring.

The {lean}`f`-semilinear isomorphism of regular modules carries {lean}`I` to a simple left ideal of
$`\operatorname{Mat}_i(D)` and identifies the two endomorphism rings; over the simple Artinian ring
$`\operatorname{Mat}_i(D)` that ideal is isomorphic to the column module, whose endomorphism ring is
$`D^{mop}`. -/
theorem nonempty_end_ringEquiv_of_ringEquiv_matrix (f : R ≃+* Matrix ι ι D)
    (I : Submodule R R) [IsSimpleModule R I] :
    Nonempty (Module.End R I ≃+* Dᵐᵒᵖ) := by
  classical
  obtain ⟨e⟩ := nonempty_end_algEquiv_of_algEquiv_matrix f.toIntAlgEquiv I
  exact ⟨e.toRingEquiv⟩

end Transport

section Uniqueness

variable {R : Type*} [Ring R]
  {ι : Type*} [Fintype ι] {D : Type*} [DivisionRing D]
  {κ : Type*} [Fintype κ] {E : Type*} [DivisionRing E]

/-- *The size of a matrix presentation is unique*: two presentations of one ring as a matrix ring
over a division ring have equally many rows. -/
theorem card_eq_of_ringEquiv_matrix (f : R ≃+* Matrix ι ι D) (g : R ≃+* Matrix κ κ E) :
    Fintype.card ι = Fintype.card κ := by
  have h := (length_eq_card_of_ringEquiv_matrix f).symm.trans
    (length_eq_card_of_ringEquiv_matrix g)
  exact_mod_cast h

section Algebra

variable {K : Type*} [CommSemiring K] [Algebra K R]
variable [Algebra K D] [Algebra K E]

/-- *The division algebra in a matrix presentation of a {lean}`K`-algebra is unique up to
{lean}`K`-algebra isomorphism.*

Both division algebras are obtained as the opposite endomorphism algebra of one minimal left
ideal of {lean}`R`. The common ideal makes the resulting isomorphism preserve the specified copy of
{lean}`K`, which need not follow from ring-level Wedderburn uniqueness alone. -/
theorem nonempty_algEquiv_of_algEquiv_matrix [Nonempty ι]
    (f : R ≃ₐ[K] Matrix ι ι D) (g : R ≃ₐ[K] Matrix κ κ E) : Nonempty (D ≃ₐ[K] E) := by
  classical
  have : IsSimpleRing R := IsSimpleRing.of_ringEquiv f.symm.toRingEquiv inferInstance
  have : IsSemisimpleRing R := f.symm.toRingEquiv.isSemisimpleRing
  obtain ⟨I, hI⟩ := IsAtomic.exists_atom (Submodule R R)
  rw [← isSimpleModule_iff_isAtom] at hI
  obtain ⟨eD⟩ := nonempty_end_algEquiv_of_algEquiv_matrix f I
  obtain ⟨eE⟩ := nonempty_end_algEquiv_of_algEquiv_matrix g I
  exact ⟨AlgEquiv.unop (eD.symm.trans eE)⟩

/-- *Matrix algebras over division algebras are classified over their shared base.* They are
isomorphic as {lean}`K`-algebras exactly when their index types have the same cardinality and their
coefficient division algebras are isomorphic as {lean}`K`-algebras. -/
theorem nonempty_algEquiv_matrix_iff [Nonempty ι] :
    Nonempty (Matrix ι ι D ≃ₐ[K] Matrix κ κ E) ↔
      Fintype.card ι = Fintype.card κ ∧ Nonempty (D ≃ₐ[K] E) := by
  classical
  constructor
  · rintro ⟨f⟩
    let r : Matrix ι ι D ≃ₐ[K] Matrix ι ι D := AlgEquiv.refl
    exact ⟨card_eq_of_ringEquiv_matrix r.toRingEquiv f.toRingEquiv,
      nonempty_algEquiv_of_algEquiv_matrix r f⟩
  · rintro ⟨hcard, ⟨d⟩⟩
    exact ⟨(Matrix.reindexAlgEquiv K D (Fintype.equivOfCardEq hcard)).trans d.mapMatrix⟩

end Algebra

/-- *The division ring of a matrix presentation is unique up to isomorphism*: two presentations of
one ring as a matrix ring over a division ring have isomorphic division rings.

Both division rings are computed from a single minimal left ideal of the ring, so no comparison of
choices is needed: they are the two readings of one and the same endomorphism ring. -/
theorem nonempty_ringEquiv_of_ringEquiv_matrix [Nonempty ι]
    (f : R ≃+* Matrix ι ι D) (g : R ≃+* Matrix κ κ E) : Nonempty (D ≃+* E) := by
  classical
  obtain ⟨e⟩ := nonempty_algEquiv_of_algEquiv_matrix f.toIntAlgEquiv g.toIntAlgEquiv
  exact ⟨e.toRingEquiv⟩

/-- *Matrix rings over division rings are classified by their size and their division ring.*  Two
of them are isomorphic exactly when they have equally many rows and isomorphic division rings.

The forward direction is the uniqueness above, applied to the two presentations of
$`\operatorname{Mat}_i(D)` given by the identity and by the isomorphism; the converse reindexes
along an equivalence of the two index types ({name}`Matrix.reindexRingEquiv`) and then transports
the entries ({name}`RingEquiv.mapMatrix`). -/
theorem nonempty_ringEquiv_matrix_iff [Nonempty ι] :
    Nonempty (Matrix ι ι D ≃+* Matrix κ κ E) ↔
      Fintype.card ι = Fintype.card κ ∧ Nonempty (D ≃+* E) := by
  classical
  constructor
  · rintro ⟨f⟩
    obtain ⟨hcard, ⟨d⟩⟩ := (nonempty_algEquiv_matrix_iff (K := ℤ)).mp ⟨f.toIntAlgEquiv⟩
    exact ⟨hcard, ⟨d.toRingEquiv⟩⟩
  · rintro ⟨hcard, ⟨d⟩⟩
    obtain ⟨f⟩ := (nonempty_algEquiv_matrix_iff (K := ℤ)).mpr
      ⟨hcard, ⟨d.toIntAlgEquiv⟩⟩
    exact ⟨f.toRingEquiv⟩

/-- *Uniqueness of the Wedderburn data of a simple Artinian ring.*  Two presentations of a ring as
a matrix ring over a division ring have the same degree and isomorphic division rings.

This is the {lean}`Fin n` shape produced by
{name}`IsSimpleRing.exists_ringEquiv_matrix_divisionRing`; the positivity hypothesis
{lean}`NeZero n` is the one that theorem supplies, and it is essential, since
$`\operatorname{Mat}_0(D)` is the trivial ring for every {lean}`D`. Only one presentation needs it:
the equality $`n = m` forces {lean}`m` to be positive as well. -/
theorem wedderburn_data_unique {n m : ℕ} [NeZero n]
    (f : R ≃+* Matrix (Fin n) (Fin n) D) (g : R ≃+* Matrix (Fin m) (Fin m) E) :
    n = m ∧ Nonempty (D ≃+* E) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨by simpa using card_eq_of_ringEquiv_matrix f g, ?_⟩
  obtain ⟨e⟩ := nonempty_algEquiv_of_algEquiv_matrix f.toIntAlgEquiv g.toIntAlgEquiv
  exact ⟨e.toRingEquiv⟩

end Uniqueness

end TauCeti
