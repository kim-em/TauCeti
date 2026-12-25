/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel and rank of Gram matrices of bilinear forms

Given a finite family $`v : \iota \to N` in an $`R`-module $`N` equipped with a bilinear form
$`\omega`, the Gram matrix $`\varepsilon = ` {name}`LinearMap.BilinForm.toMatrixAux` applied to $`v`
and $`\omega` acts on $`x : \iota \to R` via $`(\varepsilon *_v x)(i) = \omega(v(i), V(x))`, where
$`V`, the map {name}`Fintype.linearCombination` for $`R` and $`v`.

Over a commutative semiring, when $`\omega` is right-separating and $`v` spans $`N`, the kernel of
{name}`Matrix.mulVecLin` applied to $`\varepsilon` equals {name}`LinearMap.ker` of $`V`. Over a
commutative ring the rank of $`\varepsilon` then equals $`\operatorname{finrank}_R N`. For a domain
$`R` with fraction field $`K`, it suffices that the image of $`v` spans $`K \otimes_{R} N` over
$`K`. Right separation then gives the kernel equality over $`R`, and the Gram matrix mapped to
$`K` has rank $`\operatorname{finrank}_R N`. For example, an integral family need only span after
extension from $`\mathbb{Z}` to $`\mathbb{Q}`.

## Main results

* {forward}`LinearMap.BilinForm.toMatrixAux_mulVec_apply`:
  $`(\varepsilon *_v x)(i) = \omega(v(i), V(x))`.
* {forward}`LinearMap.BilinForm.ker_toMatrixAux_mulVecLin_eq_ker_linearCombination` and
  {forward}`LinearMap.BilinForm.rank_toMatrixAux_eq_finrank`: kernel over a commutative semiring and
  rank over a commutative ring.
* {forward}`LinearMap.BilinForm.ker_toMatrixAux_mulVecLin_eq_ker_linearCombination_of_span_baseChange`
  and {forward}`LinearMap.BilinForm.rank_toMatrixAux_map_eq_finrank`: kernel over a domain $`R` and
  rank over its fraction field $`K`.

## References

* Y. Mizuno, _q-Painlevé equations on cluster Poisson varieties via toric geometry_, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
-/

public section

open Matrix Module TensorProduct

namespace LinearMap.BilinForm

/-- Multiplying the Gram matrix $`\varepsilon_{i l} = \omega(v(i), v(l))` by {lean}`x` computes
$`\omega(v(i), V(x))`. -/
@[simp]
theorem toMatrixAux_mulVec_apply {R N ι : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
    [Fintype ι] (ω : LinearMap.BilinForm R N) (v : ι → N) (x : ι → R) (i : ι) :
    (BilinForm.toMatrixAux v ω *ᵥ x) i =
      ω (v i) (Fintype.linearCombination R v x) := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]

/-- If {lean}`ω` is right-separating and {lean}`v` spans {lean}`N`, then the kernel of the Gram
matrix $`\varepsilon` equals $`\ker V`. -/
theorem ker_toMatrixAux_mulVecLin_eq_ker_linearCombination {R N ι : Type*}
    [CommSemiring R] [AddCommMonoid N] [Module R N] [Fintype ι]
    {ω : LinearMap.BilinForm R N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span R (Set.range v) = ⊤) :
    LinearMap.ker (BilinForm.toMatrixAux v ω).mulVecLin =
      LinearMap.ker (Fintype.linearCombination R v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    apply LinearMap.separatingRight_iff_linear_flip_nontrivial.mp hω
    exact LinearMap.ext_on_range hspan fun i ↦ by simpa using congrFun hx i
  · intro hx
    ext i
    simp [hx]

/-- Over a commutative ring, if {lean}`ω` is right-separating and {lean}`v` spans {lean}`N`, then
the Gram matrix $`\varepsilon` has rank equal to {lean}`finrank R N`. -/
theorem rank_toMatrixAux_eq_finrank {R N ι : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] [Finite ι]
    {ω : LinearMap.BilinForm R N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span R (Set.range v) = ⊤) :
    (BilinForm.toMatrixAux v ω).rank = Module.finrank R N := by
  have := Fintype.ofFinite ι
  let eval : N →ₗ[R] (ι → R) := LinearMap.pi fun i ↦ ω (v i)
  have heval : (BilinForm.toMatrixAux v ω).mulVecLin =
      eval.comp (Fintype.linearCombination R v) := by
    ext x i
    simp [eval]
  have hinj : Function.Injective eval := by
    intro x y h
    apply hω.flip_injective
    exact LinearMap.ext_on_range hspan fun i ↦ by simpa [eval] using congrFun h i
  rw [← Matrix.finrank_range_mulVecLin, heval, LinearMap.range_comp_of_range_eq_top,
    LinearMap.finrank_range_of_inj hinj]
  rw [Fintype.range_linearCombination, hspan]

section FractionField

variable {R K N ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup N] [Module R N] [Fintype ι]

/-- Over {lean}`R`, if {lean}`ω` is right-separating and the image of {lean}`v` spans
$`K \otimes_{R} N` over {lean}`K`, then the kernel of the Gram matrix $`\varepsilon` equals
$`\ker V`. -/
theorem ker_toMatrixAux_mulVecLin_eq_ker_linearCombination_of_span_baseChange
    {ω : LinearMap.BilinForm R N}
    (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[R] v i) = ⊤) :
    LinearMap.ker (BilinForm.toMatrixAux v ω).mulVecLin =
      LinearMap.ker (Fintype.linearCombination R v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine hω _ fun u ↦ IsFractionRing.injective R K ?_
    let vQ : ι → K ⊗[R] N := fun i ↦ (1 : K) ⊗ₜ[R] v i
    let xQ : ι → K := fun i ↦ algebraMap R K (x i)
    have hV : Fintype.linearCombination K vQ xQ =
        (1 : K) ⊗ₜ[R] Fintype.linearCombination R v x :=
      by
        simp [Fintype.linearCombination_apply, vQ, xQ, TensorProduct.tmul_sum,
          TensorProduct.tmul_smul, algebraMap_smul]
    have hωQ : (ω.baseChange K).SeparatingRight :=
      hω.baseChange_of_isLocalization K (nonZeroDivisors R)
    have hmem : xQ ∈ LinearMap.ker (BilinForm.toMatrixAux vQ (ω.baseChange K)).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      have hi : ω (v i) (Fintype.linearCombination R v x) = 0 := by
        simpa using congrFun hx i
      simp [vQ, hV, LinearMap.BilinForm.baseChange_tmul, hi]
    rw [ker_toMatrixAux_mulVecLin_eq_ker_linearCombination hωQ hspan,
      LinearMap.mem_ker, hV] at hmem
    have hu : (ω.baseChange K) ((1 : K) ⊗ₜ[R] u)
        ((1 : K) ⊗ₜ[R] Fintype.linearCombination R v x) = 0 := by
      rw [hmem, map_zero]
    simpa [LinearMap.BilinForm.baseChange_tmul] using hu
  · intro hx
    ext i
    simp [hx]

omit [Fintype ι] in
/-- If {lean}`ω` is right-separating and the image of {lean}`v` spans $`K \otimes_{R} N` over
{lean}`K`, then the Gram matrix over the fraction field has rank equal to {lean}`finrank R N`. -/
theorem rank_toMatrixAux_map_eq_finrank [Finite ι]
    {ω : LinearMap.BilinForm R N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[R] v i) = ⊤) :
    ((BilinForm.toMatrixAux v ω).map (algebraMap R K)).rank = Module.finrank R N := by
  have := Fintype.ofFinite ι
  have hωQ : (ω.baseChange K).SeparatingRight :=
    LinearMap.SeparatingRight.baseChange_of_isLocalization K (nonZeroDivisors R) hω
  have hmat :
      (BilinForm.toMatrixAux v ω).map (algebraMap R K) =
        BilinForm.toMatrixAux (fun i ↦ (1 : K) ⊗ₜ[R] v i) (ω.baseChange K) := by
    ext a b
    simp [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  rw [hmat, rank_toMatrixAux_eq_finrank hωQ hspan, (TensorProduct.isBaseChange R N K).finrank_eq]

end FractionField

/-! ### Concrete checks -/

section Checks

-- For a constant sequence of rays `fun _ ↦ u` and an alternating form `ω`, the Gram matrix `ε`
-- vanishes identically.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (m : ℕ) (u : N) :
    BilinForm.toMatrixAux (fun _ : Fin m ↦ u) ω = 0 := by
  ext i l; simp [hω.self_eq_zero]

end Checks

end LinearMap.BilinForm
