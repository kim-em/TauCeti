/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Curved.Opposite
public import TauCeti.CategoryTheory.AInfinity.Curved.Basic
public import TauCeti.CategoryTheory.AInfinity.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# The opposite of a curved A-infinity category

The *opposite* of a curved $`A_\infty` category $`\mathcal{C}` on a graded linear quiver $`C` is the
curved $`A_\infty` category on the opposite quiver $`C^{\mathrm{op}}`, whose morphisms
$`op X \longrightarrow op Y` are the morphisms $`Y \longrightarrow X` of $`\mathcal{C}`, whose
operations read their inputs in the reverse order, and whose curvature at $`\operatorname{op} X` is
the negative $`-m_0(X)` of the curvature of $`X`. On a composable string of homogeneous morphisms of
degrees $`d_0, \ldots, d_{n-1}` of $`C^{\mathrm{op}}`, $`n \ge 1`,

$`m_n^{\mathrm{op}}(x_0, \ldots, x_{n-1}) = (-1)^{\sum_{i < j} d_i d_j + \binom{n-1}{2}} \cdot m_n(x_{n-1}, \ldots, x_0)`,

as for the opposite {name}`TauCeti.AInfinityCategory.op` of an uncurved $`A_\infty` category. The
sign of the curvature is forced by the arity-one identity: for $`a : X \longrightarrow Y`, read as
$`op Y \longrightarrow op X`, the identity $`m_1(m_1(a)) = m_2(a, m_0(X)) - m_2(m_0(Y), a)` of
$`\mathcal{C}` becomes
$`m_1^{\mathrm{op}}(m_1^{\mathrm{op}}(a)) = m_2^{\mathrm{op}}(a, -m_0(Y)) - m_2^{\mathrm{op}}(-m_0(X), a)`
in the opposite. This is the many-object form of the opposite of a curved $`A_\infty` algebra
({name}`TauCeti.CurvedAInfinityAlgebra.op`).

The curved Stasheff identities of the opposite are checked on the total module of morphisms of $`C`:
there the operations of positive arity are the opposite operations
{name}`TauCeti.AInfinity.opOperation`, whose Stasheff sums and curvature insertions on a composable
string of $`C^{\mathrm{op}}` are, up to a sign, those of $`\mathcal{C}` on the reversed string,
which is composable in $`C` ({name}`TauCeti.AInfinity.stasheffSum_opOperation`,
{name}`TauCeti.AInfinity.curvatureInsertionSum_opOperation`).

## Main definitions

* {forward}`TauCeti.CurvedAInfinityCategory.op`: the opposite of a curved $`A_\infty` category.

## Main results

* {forward}`TauCeti.CurvedAInfinityCategory.curvature_op`: the curvature of the opposite at
  $`\operatorname{op} X` is $`-m_0(X)`.
* {forward}`TauCeti.CurvedAInfinityCategory.op_m_apply`: the operations of the opposite on
  homogeneous morphisms are the reversed operations of $`\mathcal{C}`, with the opposite sign.
* {forward}`TauCeti.CurvedAInfinityCategory.op_m_one_apply`: the opposite has the same unary
  operation.
* {forward}`TauCeti.CurvedAInfinityCategory.endAlgebra_op`: the endomorphism algebra of
  $`\operatorname{op} X` in the opposite is the opposite of the endomorphism algebra of $`X`.
* {forward}`TauCeti.AInfinityCategory.toCurvedAInfinityCategory_op`: on uncurved $`A_\infty`
  categories, the curved opposite is the uncurved one.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Section 3.2, for curved
  (filtered) $`A_\infty` algebras.
* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.1 and 7.1, for the
  operations and signs of $`A_\infty` categories.
-/

public section

open Opposite

namespace TauCeti

universe u v w

open GradedLinearQuiver AInfinity

namespace CurvedAInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : CurvedAInfinityCategory R C)

/-- The operations of the opposite: the opposite operations of {lean}`𝒞` on the total module of
morphisms of {lean}`C`, transported to that of $`C^{\mathrm{op}}`. -/
private noncomputable def opOperation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R Cᵒᵖ) (TotalHom R Cᵒᵖ) :=
  (opTotalHomEquiv R C).toLinearMap.compMultilinearMap
    ((AInfinity.opOperation (totalGrading R C) 𝒞.m n).compLinearMap
      fun _ ↦ (opTotalHomEquiv R C).symm.toLinearMap)

/-- On the total module of morphisms of {lean}`C`, the operations of the opposite are the opposite
operations of {lean}`𝒞`. -/
private theorem symm_opOperation_apply {n : ℕ} (x : Fin n → TotalHom R Cᵒᵖ) :
    (opTotalHomEquiv R C).symm (𝒞.opOperation n x) =
      AInfinity.opOperation (totalGrading R C) 𝒞.m n fun i ↦ (opTotalHomEquiv R C).symm (x i) := by
  simp [opOperation]

/-- The operations of the opposite on homogeneous inputs. -/
private theorem opOperation_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    𝒞.opOperation n x = negOnePowCast R (AInfinity.opExp n d) • reverseOperation (𝒞.m n) x := by
  rw [← (opTotalHomEquiv R C).symm.injective.eq_iff, symm_opOperation_apply,
    AInfinity.opOperation_apply d _ fun i ↦ ?_, reverseOperation_apply, map_smul,
    LinearEquiv.symm_apply_apply]
  rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
  exact hx i

/-- The curved Stasheff identities of the opposite on a homogeneous composable string of
$`C^{\mathrm{op}}`. On the total module of morphisms of {lean}`C`, its Stasheff sum and curvature
insertions are, up to the opposite sign of the word, those of {lean}`𝒞` on the reversed string,
which is composable in {lean}`C`, with the curvature $`-(-m_0(X)) = m_0(X)` inserted. -/
private theorem stasheff_opOperation (n : ℕ) (X : ℕ → Cᵒᵖ) (d : ℕ → ℤ)
    (x : ℕ → TotalHom R Cᵒᵖ)
    (hX : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i)))
    (hd : ∀ i < n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    stasheffSum 𝒞.opOperation d x n +
        curvatureInsertionSum 𝒞.opOperation x
          (fun p ↦ homInclusion (X p) (X p) (-𝒞.curvature (unop (X p)))) n = 0 := by
  let e := (opTotalHomEquiv R C).symm
  have he (k : ℕ) (y : Fin k → TotalHom R Cᵒᵖ) :
      e.toLinearMap (𝒞.opOperation k y) =
        AInfinity.opOperation (totalGrading R C) 𝒞.m k fun i ↦ e.toLinearMap (y i) :=
    𝒞.symm_opOperation_apply y
  apply e.injective
  rw [map_add, map_zero, ← LinearEquiv.coe_toLinearMap, map_stasheffSum _ _ _ e.toLinearMap _ he,
    map_curvatureInsertionSum _ _ e.toLinearMap _ he]
  simp only [LinearEquiv.coe_toLinearMap, e, opTotalHomEquiv_symm_homInclusion, map_neg]
  -- The inputs, on the total module of morphisms of `C`.
  have hy : ∀ i < n, e (x i) ∈ (totalGrading R C).piece (d i) := fun i hi ↦ by
    rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
    exact hd i hi
  have hc (p : ℕ) : -homInclusion (unop (X p)) (unop (X p)) (𝒞.curvature (unop (X p))) ∈
      (totalGrading R C).piece 2 :=
    neg_mem ((homInclusion_mem_totalGrading_piece_iff _ _).2 (𝒞.curvature_mem _))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Arity zero: `m₁(-m₀(X)) = 0`.
    let w := homInclusion (unop (X 0)) (unop (X 0)) (𝒞.curvature (unop (X 0)))
    have h : (fun i : Fin 1 ↦ ![-w] i.rev) = Function.update ![w] 0 ((-1 : R) • w) := by
      ext i
      fin_cases i
      simp
    rw [stasheffSum_zero, curvatureInsertionSum_zero, zero_add,
      AInfinity.opOperation_apply (fun _ ↦ 2) ![-w] fun i ↦ by fin_cases i; exact hc 0, h,
      MultilinearMap.map_update_smul]
    have hw : Function.update ![w] 0 w = ![w] := by
      ext i
      fin_cases i
      rfl
    simp [hw, w]
  rw [AInfinity.stasheffSum_opOperation 𝒞.m_degree n d _ hy,
    AInfinity.curvatureInsertionSum_opOperation hn d _ hy _ fun p _ ↦ hc p, ← smul_add]
  -- The reversed string is a composable string of `C`.
  have h := 𝒞.stasheff n (fun i ↦ unop (X (n - i))) (fun i ↦ d (n - 1 - i))
    (fun i ↦ e (x (n - 1 - i))) (fun i hi ↦ ?_) fun i hi ↦ hy _ (by omega)
  · simp only [neg_neg]
    rw [h, smul_zero]
  · rw [show n - (i + 1) = n - 1 - i by omega, show n - i = n - 1 - i + 1 by omega]
    obtain ⟨f, hf⟩ := hX (n - 1 - i) (by omega)
    exact ⟨f, by rw [← hf, opTotalHomEquiv_symm_homInclusion]⟩

/-- The *opposite* of a curved $`A_\infty` category: the curved $`A_\infty` category on the opposite
quiver $`C^{\mathrm{op}}` whose curvature at $`\operatorname{op} X` is $`-m_0(X)`, and whose
operation of positive arity $`n` on homogeneous inputs of degrees $`d` is
$`(-1)^{\operatorname{opExp}(n, d)}` times the operation of {lean}`𝒞` on the reversed inputs. -/
noncomputable def op : CurvedAInfinityCategory R Cᵒᵖ where
  m := 𝒞.opOperation
  m_zero := MultilinearMap.ext fun x ↦ (opTotalHomEquiv R C).symm.injective <| by
    rw [symm_opOperation_apply, AInfinity.opOperation_zero, 𝒞.m_zero]
    simp
  m_degree n hn := by
    refine MultilinearMap.isHomogeneous_def.2 fun d x hx ↦ ?_
    have h := (AInfinity.isHomogeneous_opOperation (𝒞.m_degree n hn)).map_mem d
      (fun i ↦ (opTotalHomEquiv R C).symm (x i)) fun i ↦ by
        rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
        exact hx i
    rwa [← symm_opOperation_apply, ← opTotalHomEquiv_mem_totalGrading_piece_iff,
      LinearEquiv.apply_symm_apply] at h
  isPathCompatible_m_of_pos n _ := by
    have hr := (𝒞.isPathCompatible_m n).reverse
    refine isPathCompatible_of_homogeneous (fun X x d hx ↦ ?_) fun s t x d hx i j hij hne ↦ ?_
    · rw [𝒞.opOperation_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
        fun i ↦ by simpa using hx i]
      exact Submodule.smul_mem _ _ (hr.mem_range_homInclusion X x)
    · rw [𝒞.opOperation_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
        fun i ↦ by simpa using hx i, hr.eq_zero_of_ne s t x i j hij hne, smul_zero]
  curvature X := -𝒞.curvature (unop X)
  curvature_mem X := neg_mem (𝒞.curvature_mem (unop X))
  stasheff := 𝒞.stasheff_opOperation

/-- *The curvature of the opposite* at $`\operatorname{op} X` is the negative $`-m_0(X)` of the
curvature of {lean}`X`. -/
@[simp]
theorem curvature_op (X : C) : 𝒞.op.curvature (Opposite.op X) = -𝒞.curvature X := (rfl)

/-- *The operations of the opposite* on homogeneous morphisms of degrees {lean}`d`: the operation of
{lean}`𝒞` on the reversed inputs, with the sign $`(-1)^{\operatorname{opExp}(n, d)}`. -/
theorem op_m_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    𝒞.op.m n x = negOnePowCast R (AInfinity.opExp n d) •
      opTotalHomEquiv R C (𝒞.m n fun i ↦ (opTotalHomEquiv R C).symm (x i.rev)) := by
  rw [← reverseOperation_apply]
  exact 𝒞.opOperation_apply d x hx

/-- *The opposite has the same unary operation*, along the identification of the total modules
of morphisms. -/
theorem op_m_one_apply (x : Fin 1 → TotalHom R Cᵒᵖ) :
    𝒞.op.m 1 x = opTotalHomEquiv R C (𝒞.m 1 fun i ↦ (opTotalHomEquiv R C).symm (x i)) := by
  rw [← (opTotalHomEquiv R C).symm.injective.eq_iff, LinearEquiv.symm_apply_apply]
  exact (𝒞.symm_opOperation_apply x).trans (by rw [AInfinity.opOperation_one])

/-- The endomorphism algebra of $`\operatorname{op} X` in the opposite is the opposite of the
endomorphism algebra of {lean}`X`: the morphisms $`op X \longrightarrow op X` are the morphisms
$`X \longrightarrow X`. -/
@[simp]
theorem endAlgebra_op (X : C) : 𝒞.op.endAlgebra (Opposite.op X) = (𝒞.endAlgebra X).op := by
  refine CurvedAInfinityAlgebra.ext (by simp) (funext fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext y
    simp
  refine InternalGrading.multilinearMap_ext_nat (grading (R := R) X X) fun d y hy ↦ ?_
  apply homInclusion_injective X X
  -- Both sides are the reversed operation of `𝒞` on the included endomorphisms of `X`.
  have hl := 𝒞.op.homInclusion_endAlgebra_m (Opposite.op X) hn y
  rw [op_m_apply 𝒞 d _ fun i ↦ (homInclusion_mem_totalGrading_piece_iff _ _).2 (hy i)] at hl
  have hr := congrArg (homInclusion X X)
    ((𝒞.endAlgebra X).op_m_apply hn.ne' d y (by simpa using hy))
  rw [map_smul, 𝒞.homInclusion_endAlgebra_m X hn] at hr
  have hinc (z : homModule (R := R) X X) : homInclusion X X z =
      (opTotalHomEquiv R C).symm (homInclusion (Opposite.op X) (Opposite.op X) z) :=
    (opTotalHomEquiv_symm_homInclusion _ _ _).symm
  rw [hr, hinc, hl, map_smul, LinearEquiv.symm_apply_apply]
  simp only [opTotalHomEquiv_symm_homInclusion]

end CurvedAInfinityCategory

namespace AInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- *The curved opposite extends the uncurved one*: the opposite of an uncurved $`A_\infty`
category, regarded as a curved one of zero curvature, is its opposite as a curved $`A_\infty`
category. -/
@[simp]
theorem toCurvedAInfinityCategory_op (𝒞 : AInfinityCategory R C) :
    𝒞.op.toCurvedAInfinityCategory = 𝒞.toCurvedAInfinityCategory.op := by
  refine CurvedAInfinityCategory.ext (funext fun n ↦ ?_) (funext fun X ↦ ?_)
  · refine InternalGrading.multilinearMap_ext_nat (totalGrading R Cᵒᵖ) fun d x hx ↦ ?_
    rw [toCurvedAInfinityCategory_m, op_m_apply 𝒞 d x hx,
      CurvedAInfinityCategory.op_m_apply _ d x hx, toCurvedAInfinityCategory_m]
  · rw [curvature_toCurvedAInfinityCategory, ← Opposite.op_unop X,
      CurvedAInfinityCategory.curvature_op, curvature_toCurvedAInfinityCategory, neg_zero]

end AInfinityCategory

end TauCeti
