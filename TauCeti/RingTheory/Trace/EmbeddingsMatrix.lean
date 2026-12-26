/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence of the rows of an embeddings matrix

Let $`K` be a finite-dimensional algebra over a field $`F` and $`\Omega` an integral domain over
$`F` (typically a field). For a family $`\alpha : \iota \to K`, Mathlib's
$`\operatorname{embeddingsMatrix}(F, \Omega, \alpha)` is the matrix whose $`(i, \sigma)` entry is
$`\sigma(\alpha(i))`, the column index $`\sigma` running over the $`F`-algebra maps from $`K` to
$`\Omega` over $`F`. When there are at least as many of these maps as the degree $`[K : F]` (there
are never more, {name}`card_algHom_le_finrank`; for instance when $`K / F` is a separable field
extension and $`\Omega` is algebraically closed, {name}`AlgHom.card`), the rows of this matrix are
linearly independent over $`\Omega` exactly when $`\alpha` is linearly independent over $`F`. The
forward implication only needs $`\Omega` to have no zero divisors, which also admits the zero ring,
over which every family is independent.

The proof passes to the fraction field $`L` of $`\Omega`. Since there are at most $`[K : F]` algebra
maps from $`K` to $`L` over $`F` ({name}`card_algHom_le_finrank`), composing with $`\Omega \to L`
identifies them with the maps from $`K` to $`\Omega` over $`F`. These $`[K : F]` maps are linearly
independent over $`L` (Dedekind's lemma, {name}`linearIndependent_algHom_toLinearMap`) and hence
form an $`L`-basis of the space of $`F`-linear maps from $`K` to $`L`, whose dimension is
$`[K : F]`. A linear relation between the rows is then a linear relation
$`\sum_i c_i \varphi(\alpha_i) = 0` valid for every $`F`-linear $`\varphi : K \to L`, and
choosing $`\varphi` dual to $`\alpha` forces $`c = 0`.

For a number field $`K` and $`\Omega = \mathbb{C}` this says that $`\mathbb{Q}`-linearly independent
numbers $`\alpha_1, \ldots, \alpha_n \in K` have $`\mathbb{C}`-linearly independent vectors of
conjugates $`(\sigma(\alpha_i))_{\sigma}`, the input to the general position of conjugate linear
forms in the theory of norm form equations.

Over any commutative ring, the embeddings matrix of a family factors through its coordinate matrix
in a basis and the embeddings matrix of that basis. It is additive in the family, and a family
indexed by a sum gives the stacked matrix. For a basis $`b` of a finite separable extension and
embeddings $`\sigma`, $`\tau` into any field,
$`\sum_i \sigma(b(i)) \, \tau(\operatorname{traceDual}(b)(i)) = \delta_{\sigma\tau}`, with
{name}`Module.Basis.traceDual`; for an algebraically closed target, where the matrices are square,
this says that the embeddings matrices of $`b` and of its trace dual are inverse to each other up to
transposition.

## Main results

* {forward}`Algebra.linearIndependent_embeddingsMatrix_row`: if $`\alpha` is linearly independent
  over $`F`, the rows of $`\operatorname{embeddingsMatrix}(F, \Omega, \alpha)` are linearly
  independent over $`\Omega`.
* {forward}`Algebra.linearIndependent_embeddingsMatrix_row_iff`: the converse also holds.
* {forward}`Module.Basis.embeddingsMatrix_eq_transpose_mul`: the embeddings matrix of $`y` is the
  transposed coordinate matrix of $`y` in a basis $`b` times the embeddings matrix of $`b`.
* {forward}`Algebra.embeddingsMatrix_add`, {forward}`Algebra.embeddingsMatrix_sumElim`,
  {forward}`Algebra.embeddingsMatrix_comp`: the embeddings matrix of a sum of families, of a family
  indexed by a sum, and of a reindexed family.
* {forward}`Algebra.conjTranspose_mul_self_embeddingsMatrix_comp_equiv`: reindexing a family along
  an equivalence keeps the Gram matrix of its embeddings matrix.
* {forward}`Module.Basis.sum_apply_mul_apply_traceDual`: the duality of embeddings for a basis and
  its trace dual.

## References

* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), Chapter 7, Lemma 7.10.
-/

public section

namespace Algebra

variable {F K Ω ι : Type*} [Field F] [CommRing K] [Algebra F K] [CommRing Ω] [Algebra F Ω]

/-- *Conjugate vectors of independent elements are independent.* If {lean}`Ω` has no zero divisors,
there are at least $`[K : F]` algebra maps {lean}`K →ₐ[F] Ω` and {lean}`α` is linearly independent
over {lean}`F`, then the vectors $`(\sigma (\alpha i))_{\sigma}` are linearly independent over
{lean}`Ω`. -/
theorem linearIndependent_embeddingsMatrix_row [NoZeroDivisors Ω] [FiniteDimensional F K]
    (hcard : Module.finrank F K ≤ Nat.card (K →ₐ[F] Ω)) {α : ι → K}
    (hα : LinearIndependent F α) : LinearIndependent Ω (embeddingsMatrix F Ω α).row := by
  classical
  nontriviality Ω
  have := NoZeroDivisors.to_isDomain Ω
  -- Pass to the fraction field `L` of `Ω`: composing with `j : Ω → L` is a bijection
  -- `(K →ₐ[F] Ω) ≃ (K →ₐ[F] L)`, since there are at most `[K : F]` maps `K →ₐ[F] L`.
  let L := FractionRing Ω
  let j : Ω →ₐ[F] L := IsScalarTower.toAlgHom F Ω L
  have hj : Function.Injective j := IsFractionRing.injective Ω L
  have hinj : Function.Injective (j.comp : (K →ₐ[F] Ω) → K →ₐ[F] L) := fun σ τ h ↦
    AlgHom.ext fun x ↦ hj (DFunLike.congr_fun h x)
  have hcardL : Nat.card (K →ₐ[F] L) = Module.finrank F K :=
    le_antisymm (card_algHom_le_finrank F K L) (hcard.trans (Nat.card_le_card_of_injective _ hinj))
  have hsurj := (hinj.bijective_of_nat_card_le (hcardL.le.trans hcard)).2
  have := Fintype.ofFinite (K →ₐ[F] L)
  -- The `[K : F]` algebra maps span the `[K : F]`-dimensional space `K →ₗ[F] L` over `L`.
  have hspan : Submodule.span L
      (Set.range (AlgHom.toLinearMap : (K →ₐ[F] L) → K →ₗ[F] L)) = ⊤ :=
    (linearIndependent_algHom_toLinearMap F K L).span_eq_top_of_card_eq_finrank' <| by
      rw [Module.finrank_linearMap_self, ← hcardL, Nat.card_eq_fintype_card]
  -- A family of `F`-linear maps `K → F` dual to `α`.
  obtain ⟨ψ, hψ⟩ := (Finsupp.linearCombination F α).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hα)
  have hψα (i : ι) : ψ (α i) = Finsupp.single i 1 := by
    simpa using LinearMap.congr_fun hψ (Finsupp.single i 1)
  rw [linearIndependent_iff']
  intro s c hc k hk
  -- The `L`-linear functional `φ ↦ ∑ᵢ cᵢ φ(αᵢ)` vanishes on the algebra maps, hence everywhere.
  let Λ : (K →ₗ[F] L) →ₗ[L] L :=
    { toFun φ := ∑ i ∈ s, j (c i) * φ (α i)
      map_add' φ φ' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' a φ := by simp [Finset.mul_sum, mul_left_comm] }
  have hΛ : Λ = 0 := LinearMap.ext_on_range hspan fun τ ↦ by
    obtain ⟨σ, rfl⟩ := hsurj τ
    simpa [Λ, Finset.sum_apply, Matrix.row] using congr_arg j (congr_fun hc σ)
  apply hj
  simpa [Λ, hψα, Finsupp.single_apply, hk] using
    LinearMap.congr_fun hΛ ((Algebra.linearMap F L).comp ((FunLike.evalLinearMap _ _ k).comp ψ))

/-- If {lean}`Ω` is an integral domain and there are at least $`[K : F]` algebra maps
{lean}`K →ₐ[F] Ω`, the vectors $`(\sigma (\alpha i))_{\sigma}` are linearly independent over
{lean}`Ω` exactly when {lean}`α` is linearly independent over {lean}`F`. -/
theorem linearIndependent_embeddingsMatrix_row_iff [IsDomain Ω] [FiniteDimensional F K]
    (hcard : Module.finrank F K ≤ Nat.card (K →ₐ[F] Ω)) {α : ι → K} :
    LinearIndependent Ω (embeddingsMatrix F Ω α).row ↔ LinearIndependent F α := by
  refine ⟨fun h ↦ ?_, linearIndependent_embeddingsMatrix_row hcard⟩
  -- The rows are the images of `α` under the `F`-linear map `x ↦ (σ x)_σ`.
  exact (h.restrict_scalars' F).of_comp (LinearMap.pi fun σ : K →ₐ[F] Ω ↦ σ.toLinearMap)

section Families

variable {A B C ι κ : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

/-- The embeddings matrix of a sum of two families is the sum of their embeddings matrices. -/
@[simp]
theorem embeddingsMatrix_add (u w : ι → B) :
    embeddingsMatrix A C (u + w) = embeddingsMatrix A C u + embeddingsMatrix A C w := by
  ext i σ
  simp

/-- The embeddings matrix of a family indexed by a sum stacks the two embeddings matrices. -/
@[simp]
theorem embeddingsMatrix_sumElim (u : ι → B) (v : κ → B) :
    embeddingsMatrix A C (Sum.elim u v) =
      Matrix.fromRows (embeddingsMatrix A C u) (embeddingsMatrix A C v) := by
  ext (i | i) σ <;> simp

/-- The embeddings matrix of a reindexed family is the reindexed embeddings matrix. -/
@[simp]
theorem embeddingsMatrix_comp (u : κ → B) (e : ι → κ) :
    embeddingsMatrix A C (u ∘ e) = (embeddingsMatrix A C u).submatrix e _root_.id :=
  rfl

open Matrix in
/-- Reindexing a family along an equivalence does not change the Gram matrix $`A^{\mathsf{H}} A` of
its embeddings matrix {lean}`A`. -/
theorem conjTranspose_mul_self_embeddingsMatrix_comp_equiv [StarRing C] [Fintype ι] [Fintype κ]
    (u : κ → B) (e : ι ≃ κ) :
    (embeddingsMatrix A C (u ∘ e))ᴴ * embeddingsMatrix A C (u ∘ e) =
      (embeddingsMatrix A C u)ᴴ * embeddingsMatrix A C u := by
  rw [embeddingsMatrix_comp, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

end Families

end Algebra

namespace Module.Basis

open Matrix

variable {ι κ : Type*}

/-- The matrix of the values $`\sigma(y(a))` of a family {lean}`y` under the {lean}`A`-algebra maps
$`\sigma` from $`B` to $`C` is the transpose of its coordinate matrix in a basis {lean}`b`, mapped
to {lean}`C`, times the matrix of the values $`\sigma(b(i))`. -/
theorem embeddingsMatrix_eq_transpose_mul [Fintype ι] {A B : Type*} (C : Type*) [CommRing A]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (b : Basis ι A B) (y : κ → B) :
    Algebra.embeddingsMatrix A C y =
      ((b.toMatrix y).map (algebraMap A C))ᵀ * Algebra.embeddingsMatrix A C b := by
  ext a σ
  conv_lhs => rw [Algebra.embeddingsMatrix_apply, ← b.sum_repr (y a)]
  simp [Matrix.mul_apply, toMatrix_apply, Algebra.smul_def]

section TraceDual

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [Fintype ι] [DecidableEq ι]

/-- The duality of embeddings {forward}`sum_apply_mul_apply_traceDual` into an algebraically closed
field, where the embeddings are as many as the basis vectors. -/
private theorem sum_apply_mul_apply_traceDual_of_isAlgClosed {C : Type*} [Field C]
    [IsAlgClosed C] [Algebra K C] [DecidableEq (E →ₐ[K] C)] (b : Basis ι K E) (σ τ : E →ₐ[K] C) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  have hcard : Fintype.card ι = Fintype.card (E →ₐ[K] C) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  -- `M Nᵀ` is the trace matrix of `b` against its dual, which is the identity.
  have hMN : Algebra.embeddingsMatrix K C b * (Algebra.embeddingsMatrix K C b.traceDual)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Algebra.embeddingsMatrix_apply, ← map_mul,
      ← trace_eq_sum_embeddings, Basis.trace_mul_traceDual]
    split_ifs <;> simp
  have h := congrFun (congrFun
    ((Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hMN) τ) σ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply, Algebra.embeddingsMatrix_apply] at h
  simp_rw [mul_comm (τ _)] at h
  simpa only [eq_comm (a := τ)] using h

/-- *Duality of embeddings* for a basis {lean}`b` of a finite separable extension and its trace
dual: for embeddings {lean}`σ`, {lean}`τ` into a field, {lean}`∑ i, σ (b i) * τ (b.traceDual i)` is
$`1` when $`\sigma = \tau` and $`0` otherwise. -/
theorem sum_apply_mul_apply_traceDual {C : Type*} [Field C] [Algebra K C]
    [DecidableEq (E →ₐ[K] C)] (b : Basis ι K E) (σ τ : E →ₐ[K] C) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  -- Compose with the embedding of `C` into its algebraic closure, which is injective.
  let ι' := IsScalarTower.toAlgHom K C (AlgebraicClosure C)
  have hinj : Function.Injective ι' := (algebraMap C (AlgebraicClosure C)).injective
  have hcomp : ι'.comp σ = ι'.comp τ ↔ σ = τ :=
    ⟨fun h ↦ AlgHom.ext fun x ↦ hinj (DFunLike.congr_fun h x), fun h ↦ h ▸ rfl⟩
  apply hinj
  have h := sum_apply_mul_apply_traceDual_of_isAlgClosed b (ι'.comp σ) (ι'.comp τ)
  simp only [AlgHom.comp_apply, ← map_mul, ← map_sum, hcomp] at h
  rw [h]
  split_ifs <;> simp

end TraceDual

end Module.Basis
