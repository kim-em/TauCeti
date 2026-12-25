/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, `Matrix.GeneralLinearGroup.det` and `Matrix.GeneralLinearGroup.scalar` occur in the
-- statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Basis` occurs in the statements below.
public import Mathlib.LinearAlgebra.Basis.Defs
-- `Algebra.leftMulMatrix` is the body of `TauCeti.unitsLeftMulMatrix`, so it must be imported
-- publicly.
public import Mathlib.LinearAlgebra.Matrix.ToLin
-- `Basis.baseChange` and `Algebra.TensorProduct` occur in the base-change statements below.
public import Mathlib.LinearAlgebra.TensorProduct.Basis
-- `Algebra.norm` and `Algebra.trace` occur in the statements below.
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
-- `glMapMulAut` and `GeneralLinearGroup.map` occur in the base-change statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- `Algebra.leftMulMatrix_algebraMap` and `Algebra.leftMulMatrix_map` are used in proofs below.
import TauCeti.LinearAlgebra.Matrix.ToLin
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit group of an algebra inside a general linear group

Let $`S` be an algebra over a commutative semiring $`R`, free with basis $`b`, a
{name}`Module.Basis` of $`S` over $`R` indexed by $`\iota`. Multiplication by $`x : S` is an
$`R`-linear endomorphism of $`S`, and its matrix in the basis $`b` is Mathlib's
{name}`Algebra.leftMulMatrix` of $`b` and $`x`. When $`x` is a *unit* that matrix is invertible, so
the regular representation restricts to a group homomorphism

the monoid homomorphism {forward}`TauCeti.unitsLeftMulMatrix` $`b` from $`S^x` to
$`\operatorname{GL}_{\iota}(R)`.

It is injective, it sends a unit of the base ring to the corresponding scalar matrix, and it
converts the two standard invariants of an element of $`S` into the two standard invariants of a
matrix: its determinant is the algebra norm and its trace is the algebra trace. Only these last two
ask for a ring, the level {name}`Algebra.norm` and {name}`Algebra.trace` are stated at; the
embedding itself lives over a semiring.

The motivating instance is a degree-$`2` field extension $`E/F`, where this embeds $`E^x` in
$`\operatorname{GL}_{2}(F)` as the *non-split torus*; see
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Basic`. Compare
{name}`Matrix.GeneralLinearGroup.diagonal`, which embeds the _split_ torus.

We also characterize the range of {forward}`TauCeti.unitsLeftMulMatrix` $`b` as the invertible
matrices in the range of {name}`Algebra.leftMulMatrix` $`b`, and record the equivariance and descent
of {forward}`TauCeti.unitsLeftMulMatrix` for the base change of $`b` to $`R'` under scalar extension
$`R \to R'` and $`R`-algebra automorphisms of $`R'`.

## Main definitions

* {forward}`TauCeti.unitsLeftMulMatrix`: the units of $`S` acting on $`S` by left multiplication,
  read in a basis as elements of $`\operatorname{GL} \iota R`.

## Main results

* {forward}`TauCeti.unitsLeftMulMatrix_injective`: the embedding is injective.
* {forward}`TauCeti.toMatrix_algHom_mul_leftMulMatrix`: the matrix of an algebra homomorphism
  of $`R`-algebras from $`S` to $`T` intertwines left multiplication on $`S` and on $`T`.
* {forward}`TauCeti.unitsLeftMulMatrix_algEquiv`: an algebra isomorphism of $`R`-algebras between
  $`S` and $`T` conjugates the embedding of $`S^x` into that of $`T^x`, by its matrix.
* {forward}`TauCeti.val_det_unitsLeftMulMatrix`: its determinant is {name}`Algebra.norm` $`R`.
* {forward}`TauCeti.trace_unitsLeftMulMatrix`: its trace is {name}`Algebra.trace` $`R` $`S`.
* {forward}`TauCeti.mem_range_unitsLeftMulMatrix_iff`: an invertible matrix lies in
  the range of {forward}`TauCeti.unitsLeftMulMatrix` $`b` iff its underlying matrix lies in
  the range of {name}`Algebra.leftMulMatrix` $`b`.
* {forward}`TauCeti.unitsLeftMulMatrix_baseChange_glMapMulAut`: entrywise action of
  an $`R`-algebra automorphism $`\tau` of $`R'` on the map {forward}`TauCeti.unitsLeftMulMatrix`
  for the base change of $`b` to $`R'` agrees with $`\tau \otimes 1` on $`(R' \otimes_{R} S)^x`.
* {forward}`TauCeti.leftMulMatrix_baseChange_one_tmul` and
  {forward}`TauCeti.unitsLeftMulMatrix_baseChange_includeRight`: the map
  {name}`Algebra.leftMulMatrix` for the base change of $`b` to $`R'` and the map
  {forward}`TauCeti.unitsLeftMulMatrix` for the base change of $`b` to $`R'` on $`1 \otimes y` agree
  with entrywise scalar extension.
* {forward}`TauCeti.exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map` and
  {forward}`TauCeti.mem_range_unitsLeftMulMatrix_baseChange_map_iff`: for injective the map
  {name}`algebraMap` from $`R` to $`R'`, the image of $`g` under entrywise {name}`algebraMap` from
  $`R` to $`R'` lies in the range of {forward}`TauCeti.unitsLeftMulMatrix` for the base change of
  $`b` to $`R'` iff $`g` lies in the range of {forward}`TauCeti.unitsLeftMulMatrix` $`b`.

## References

* C. Bonnafé, _Representations of $`\operatorname{SL}_2(\mathbb{F}_q)`_ (2011), Chapter 1.
-/

public section

open Matrix

namespace TauCeti

variable {R S ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [CommSemiring R] [Semiring S] [Algebra R S] (b : Module.Basis ι R S)

/-- The units of {lean}`S`, embedded in {lean}`GL ι R` by left multiplication read in the basis
{lean}`b`. -/
noncomputable def unitsLeftMulMatrix : Sˣ →* GL ι R :=
  Units.map (Algebra.leftMulMatrix b).toRingHom.toMonoidHom

/-- The matrix underlying {lean}`unitsLeftMulMatrix b x` is {lean}`Algebra.leftMulMatrix b x`. -/
@[simp, grind =]
theorem coe_unitsLeftMulMatrix (x : Sˣ) :
    (unitsLeftMulMatrix b x : Matrix ι ι R) = Algebra.leftMulMatrix b (x : S) := by
  rfl

-- Not a `simp` lemma: `simp` rewrites the coercion on the left-hand side through
-- `coe_unitsLeftMulMatrix` first, so this lemma would never fire.
/-- The entries of {lean}`unitsLeftMulMatrix b x` are the coordinates of {lean}`x * b j` in the
basis {lean}`b`. -/
theorem unitsLeftMulMatrix_apply (x : Sˣ) (i j : ι) :
    (unitsLeftMulMatrix b x : Matrix ι ι R) i j = b.repr ((x : S) * b j) i :=
  Algebra.leftMulMatrix_eq_repr_mul b (x : S) i j

/-- Left multiplication by a unit determines the unit. -/
theorem unitsLeftMulMatrix_injective : Function.Injective (unitsLeftMulMatrix b) := fun _ _ h =>
  Units.ext (Algebra.leftMulMatrix_injective b (congrArg Units.val h))

/-- A unit of the base ring is sent to the corresponding scalar matrix. -/
@[simp, grind =]
theorem unitsLeftMulMatrix_map_algebraMap (r : Rˣ) :
    unitsLeftMulMatrix b (Units.map (algebraMap R S : R →* S) r) =
      Matrix.GeneralLinearGroup.scalar ι r := by
  ext : 1
  rw [coe_unitsLeftMulMatrix, Units.coe_map, MonoidHom.coe_ofClass,
    Algebra.leftMulMatrix_algebraMap, Matrix.GeneralLinearGroup.coe_scalar]

variable {T : Type*} [Semiring T] [Algebra R T]

/-- The matrix of an algebra homomorphism {lean}`f : S →ₐ[R] T`, in bases {lean}`b` and {lean}`bT`,
intertwines left multiplication by {lean}`x` and by {lean}`f x`. -/
theorem toMatrix_algHom_mul_leftMulMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (bT : Module.Basis κ R T) (f : S →ₐ[R] T) (x : S) :
    LinearMap.toMatrix b bT f.toLinearMap * Algebra.leftMulMatrix b x =
      Algebra.leftMulMatrix bT (f x) * LinearMap.toMatrix b bT f.toLinearMap := by
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp]
  congr 1
  exact LinearMap.ext fun y ↦ by simp

/-- Conjugating by the matrix {lean}`g` of an algebra isomorphism {lean}`e : S ≃ₐ[R] T`, in bases
{lean}`b` and {lean}`bT`, carries left multiplication by a unit {lean}`u` to left multiplication by
its image under {lean}`e`. -/
theorem unitsLeftMulMatrix_algEquiv (bT : Module.Basis ι R T) (e : S ≃ₐ[R] T) {g : GL ι R}
    (hg : (g : Matrix ι ι R) = LinearMap.toMatrix b bT e.toLinearMap) (u : Sˣ) :
    unitsLeftMulMatrix bT (Units.map (e : S →* T) u) = g * unitsLeftMulMatrix b u * g⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext : 1
  rw [Units.val_mul, Units.val_mul, coe_unitsLeftMulMatrix, coe_unitsLeftMulMatrix, Units.coe_map,
    MonoidHom.coe_ofClass, hg]
  exact (toMatrix_algHom_mul_leftMulMatrix b bT e.toAlgHom u).symm

end Semiring

section CommRing

open scoped TensorProduct

variable [CommRing R]

-- Not a `simp` lemma, for the same reason `Algebra.norm_eq_matrix_det` is not: the left-hand side
-- mentions a choice of basis, which `simp` normalizes away through `coe_unitsLeftMulMatrix`.
/-- The determinant of the matrix of left multiplication by {lean}`x` is the algebra norm of
{lean}`x`. -/
theorem val_det_unitsLeftMulMatrix [Ring S] [Algebra R S] (b : Module.Basis ι R S) (x : Sˣ) :
    (Matrix.GeneralLinearGroup.det (unitsLeftMulMatrix b x) : R) = Algebra.norm R (x : S) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_unitsLeftMulMatrix, Algebra.norm_eq_matrix_det b]

-- Not a `simp` lemma, for the same reason `Algebra.trace_eq_matrix_trace` is not.
/-- The trace of the matrix of left multiplication by {lean}`x` is the algebra trace of {lean}`x`.
-/
theorem trace_unitsLeftMulMatrix [CommRing S] [Algebra R S] (b : Module.Basis ι R S) (x : Sˣ) :
    Matrix.trace (unitsLeftMulMatrix b x : Matrix ι ι R) = Algebra.trace R S (x : S) := by
  rw [coe_unitsLeftMulMatrix, Algebra.trace_eq_matrix_trace b]

/-- A matrix {lean}`g : GL ι R` lies in {lean}`(unitsLeftMulMatrix b).range` if and only if its
underlying matrix lies in {lean}`(Algebra.leftMulMatrix b).range`. -/
theorem mem_range_unitsLeftMulMatrix_iff [Ring S] [Algebra R S] (b : Module.Basis ι R S)
    (g : GL ι R) :
    g ∈ (unitsLeftMulMatrix b).range ↔ (g : Matrix ι ι R) ∈ (Algebra.leftMulMatrix b).range := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, coe_unitsLeftMulMatrix b u⟩
  · rintro ⟨a, ha⟩
    have ha_unit : IsUnit a := by
      have hg : IsUnit (Algebra.leftMulMatrix b a) := ha.symm ▸ g.isUnit
      rw [Algebra.leftMulMatrix_apply, LinearMap.isUnit_toMatrix_iff] at hg
      exact (Algebra.lmul_isUnit_iff (R := R)).mp hg
    obtain ⟨u, rfl⟩ := ha_unit
    exact ⟨u, Units.ext (by simpa [coe_unitsLeftMulMatrix] using ha)⟩

/-- Applying {lean}`τ : R' ≃ₐ[R] R'` to the first tensor factor of $`R' \otimes_{R} S` corresponds
under {lean}`unitsLeftMulMatrix (b.baseChange R')` to applying {lean}`τ` entrywise to the matrix. -/
theorem unitsLeftMulMatrix_baseChange_glMapMulAut {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (τ : R' ≃ₐ[R] R') (u : (R' ⊗[R] S)ˣ) :
    unitsLeftMulMatrix (b.baseChange R')
        (Units.mapEquiv (Algebra.TensorProduct.congr τ (AlgEquiv.refl : S ≃ₐ[R] S)).toMulEquiv u) =
      glMapMulAut ι R' (R' ≃ₐ[R] R') τ (unitsLeftMulMatrix (b.baseChange R') u) := by
  ext i j
  have h := Algebra.leftMulMatrix_map (b.baseChange R') (b.baseChange R') τ.toRingHom
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : S ≃ₐ[R] S)).toRingHom
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (fun a ↦ by simp [Module.Basis.baseChange_apply]) u.val
  simpa [coe_unitsLeftMulMatrix, coe_glMapMulAut_apply] using congrFun (congrFun h i) j

/-- {lean}`Algebra.leftMulMatrix (b.baseChange R')` on $`1 \otimes y` equals
{lean}`(Algebra.leftMulMatrix b y).map (algebraMap R R')`. -/
theorem leftMulMatrix_baseChange_one_tmul {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (y : S) :
    Algebra.leftMulMatrix (b.baseChange R') ((1 : R') ⊗ₜ[R] y) =
      (Algebra.leftMulMatrix b y).map (algebraMap R R') :=
  Algebra.leftMulMatrix_map b (b.baseChange R') (algebraMap R R')
    (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (fun a ↦ by simp [Module.Basis.baseChange_apply]) y

/-- {name}`unitsLeftMulMatrix` intertwines
{lean}`(Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S)` with entrywise scalar extension
{lean}`GL ι R → GL ι R'`. -/
theorem unitsLeftMulMatrix_baseChange_includeRight {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (b : Module.Basis ι R S) (y : Sˣ) :
    unitsLeftMulMatrix (b.baseChange R')
        (Units.map (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toMonoidHom y) =
      Matrix.GeneralLinearGroup.map (algebraMap R R') (unitsLeftMulMatrix b y) := by
  ext i j
  simpa [coe_unitsLeftMulMatrix] using
    congrFun (congrFun (leftMulMatrix_baseChange_one_tmul (R' := R') b y.val) i) j

/-- If $`v : (R' \otimes_{R} S)^x` has left-multiplication matrix in {lean}`b.baseChange R'` equal
to {lean}`M.map (algebraMap R R')` (for injective {lean}`algebraMap R R'`), then $`v = 1 \otimes y`
for some $`y : S` with $`\operatorname{leftMulMatrix}(b, y) = M`. -/
theorem exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map {R' : Type*} [CommRing R']
    [Algebra R R'] [Ring S] [Algebra R S] (hinj : Function.Injective (algebraMap R R'))
    (b : Module.Basis ι R S) (v : (R' ⊗[R] S)ˣ) (M : Matrix ι ι R)
    (hM : (unitsLeftMulMatrix (b.baseChange R') v : Matrix ι ι R') = M.map (algebraMap R R')) :
    ∃ y : S, (1 : R') ⊗ₜ[R] y = v.val ∧ Algebra.leftMulMatrix b y = M := by
  let B := b.baseChange R'
  let y : S := b.equivFun.symm (M *ᵥ b.repr 1)
  have hy_tmul : (1 : R') ⊗ₜ[R] y = v.val := by
    apply B.ext_elem; intro i
    have h1 : B.repr (1 : R' ⊗[R] S) =
        Finsupp.mapRange (algebraMap R R') (map_zero _) (b.repr 1) := by
      ext j; simp [B, Algebra.TensorProduct.one_def, Algebra.smul_def]
    have hmul_repr : B.repr v.val i = (Algebra.leftMulMatrix B v.val *ᵥ B.repr 1) i := by
      rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
    have hy_repr : B.repr ((1 : R') ⊗ₜ[R] y) i = algebraMap R R' (b.repr y i) := by
      simp [B, Algebra.smul_def]
    have hby : b.repr y i = (M *ᵥ b.repr 1) i := by
      rw [← b.equivFun_apply]
      exact congrFun (b.equivFun.apply_symm_apply (M *ᵥ b.repr 1)) i
    rw [hy_repr, hby, hmul_repr, ← coe_unitsLeftMulMatrix, hM, h1]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine ⟨y, hy_tmul, ?_⟩
  have hmap : (Algebra.leftMulMatrix b y).map (algebraMap R R') = M.map (algebraMap R R') := by
    rw [← leftMulMatrix_baseChange_one_tmul b y, hy_tmul, ← coe_unitsLeftMulMatrix, hM]
  exact Matrix.ext fun i j ↦ hinj (by simpa using congrFun (congrFun hmap i) j)

/-- For a faithful extension of commutative rings $`R \to R'` and an {lean}`R`-basis {lean}`b` of an
{lean}`R`-algebra {lean}`S`, a matrix {lean}`g : GL ι R` maps into
{lean}`(unitsLeftMulMatrix (b.baseChange R')).range` if and only if
{lean}`g ∈ (unitsLeftMulMatrix b).range`. -/
theorem mem_range_unitsLeftMulMatrix_baseChange_map_iff {R' : Type*} [CommRing R'] [Algebra R R']
    [Ring S] [Algebra R S] (hinj : Function.Injective (algebraMap R R')) (b : Module.Basis ι R S)
    (g : GL ι R) :
    Matrix.GeneralLinearGroup.map (algebraMap R R') g ∈
        (unitsLeftMulMatrix (b.baseChange R')).range ↔
      g ∈ (unitsLeftMulMatrix b).range := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, _, hyM⟩ := exists_one_tmul_eq_of_unitsLeftMulMatrix_baseChange_eq_map hinj b u g.val
      (by simpa using congrArg Units.val hu)
    exact (mem_range_unitsLeftMulMatrix_iff b g).mpr ⟨y, hyM⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Units.map (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toMonoidHom y,
      unitsLeftMulMatrix_baseChange_includeRight b y⟩

end CommRing

end TauCeti
