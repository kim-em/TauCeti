/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Northcott
public import TauCeti.LinearAlgebra.QuadraticForm.LiftBaseChange
public import TauCeti.Order.Northcott.Subgroup
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euclidean space of a quadratic map with Northcott sublevel sets

Let $`Q` be a real-valued quadratic map on an abelian group $`\Gamma` that is *Northcott on finitely
generated subgroups*: on every finitely generated subgroup, $`Q` has only finitely many values below
any bound. This is the case for the Néron–Tate height of a symmetric ample line bundle on the points
of an abelian variety over an algebraic closure of $`\mathbb{Q}`: a finitely generated group of
algebraic points is defined over a number field, where Northcott's theorem applies.

Such a $`Q` extends to a positive definite quadratic form on the real vector space
$`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`
({forward}`QuadraticMap.posDef_liftBaseChange_of_northcott`). On a finitely generated subgroup this
is the classical argument that a quadratic form with finite sublevel sets on a lattice has no real
null direction ({name}`Matrix.IsSymm.posDef_of_northcott`); every vector of
$`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` already lies in the span of finitely many independent
elements of $`\Gamma`. In particular no finiteness of the rank of $`\Gamma` is required, and
$`\Gamma` need not be finitely generated: a division hull of a finitely generated group has the same
real span.

The inner product attached to this positive definite form makes
$`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` a real inner product space, the _Euclidean model_
{forward}`QuadraticMap.EuclideanModel` of $`Q`. Writing $`\iota` for the homomorphism
{forward}`QuadraticMap.euclideanModelMap` from $`\Gamma` to it,

* $`\|\iota P\|^2 = Q P` and $`\langle \iota P, \iota R \rangle = (Q(P + R) - Q(P) - Q(R)) / 2`;
* $`\iota P = 0` exactly when $`P` is torsion, so points with the same image differ by torsion;
* the image of $`\Gamma` spans, and $`\iota` sends $`\mathbb{Z}`-linearly independent families to
  $`\mathbb{R}`-linearly independent ones and back, so the rational span of the image has dimension
  the rank of $`\Gamma`;
* the dimension of the Euclidean model is the rank of $`\Gamma`;
* an injective homomorphism $`\Gamma' \to \Gamma`, such as the inclusion of a subgroup, induces a
  linear isometry of the Euclidean model of $`Q` restricted to $`\Gamma'` into that of $`Q`.

For $`Q` the Néron–Tate height and $`\Gamma` a subgroup of finite rank $`\rho` of the algebraic
points of an abelian variety, this is the $`\rho`-dimensional Euclidean space in which the counting
arguments of Vojta's method, as quantified by Rémond, take place: points of $`\Gamma` become vectors
whose norm is the square root of their height, whose angles and norms are compared, and balls of
this space are covered by few smaller balls.

## Main definitions

* {forward}`QuadraticMap.EuclideanModel`, applied to $`Q` and its Northcott hypothesis: the real
  inner product space $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` with the inner product of the
  extension of $`Q`.
* {forward}`QuadraticMap.euclideanModelMap`, likewise applied: the homomorphism
  $`P \mapsto 1 \otimes P` from $`\Gamma` to it.
* {forward}`QuadraticMap.EuclideanModel.map`: the linear isometry induced by an injective
  homomorphism.

## Main results

* {forward}`QuadraticMap.posDef_polar_matrix_of_northcott`: the matrix of polar values of $`Q` at a
  finite $`\mathbb{Z}`-linearly independent family is positive definite.
* {forward}`QuadraticMap.posDef_liftBaseChange_of_northcott`: the extension of $`Q` to
  $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` is positive definite.
* {forward}`QuadraticMap.norm_sq_euclideanModelMap`,
  {forward}`QuadraticMap.inner_euclideanModelMap`: the norm and inner product on the image of
  $`\Gamma`.
* {forward}`QuadraticMap.euclideanModelMap_eq_zero_iff`: the kernel of $`\iota` is the torsion of
  $`\Gamma`.
* {forward}`QuadraticMap.linearIndependent_euclideanModelMap_iff`: $`\iota` preserves and reflects
  linear independence.
* {forward}`QuadraticMap.rank_euclideanModel`, {forward}`QuadraticMap.finrank_euclideanModel`: the
  dimension of the Euclidean model is the rank of $`\Gamma`.

## References

* Z. Gao, T. Ge, L. Kühne, _The uniform Mordell–Lang conjecture_, Publ. Math. IHÉS 143 (2026),
  Appendix A.5, Step 1.
* V. Dimitrov, Z. Gao, P. Habegger, _Uniformity in Mordell–Lang for curves_, Ann. of Math. 194
  (2021), proof of Proposition 8.1.
* M. Hindry, J. H. Silverman, _Diophantine Geometry: An Introduction_, Graduate Texts in
  Mathematics 201, Springer, 2000, Part B.5 (the Néron–Tate pairing on $`A(K) \otimes \mathbb{R}`).
-/

public section

open scoped TensorProduct Matrix RealInnerProductSpace
open TensorProduct Module

namespace QuadraticMap

variable {Γ : Type*} [AddCommGroup Γ]

/-! ### Positive definiteness of the real extension -/

/-- *The Gram matrix of a Northcott quadratic map is positive definite.* The matrix of polar values
$`\operatorname{polar}(Q, \gamma(k), \gamma(l))` of a quadratic map {lean}`Q` that is Northcott on
finitely generated subgroups, at a finite $`\mathbb{Z}`-linearly independent family {lean}`γ`, is
positive definite. For the Néron–Tate height this is the positivity of the Gram determinant of
independent points. -/
theorem posDef_polar_matrix_of_northcott {κ : Type*} [Finite κ] {Q : QuadraticMap ℤ Γ ℝ}
    (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) {γ : κ → Γ}
    (hγ : LinearIndependent ℤ γ) :
    (Matrix.of fun k l ↦ polar Q (γ k) (γ l)).PosDef := by
  let := Fintype.ofFinite κ
  refine Matrix.IsSymm.posDef_of_northcott (Matrix.IsSymm.ext fun k l ↦ polar_comm _ _ _)
    ⟨fun c ↦ ?_⟩
  -- The integer points of the matrix's sublevel set are the coefficient vectors of the points
  -- of the subgroup generated by `γ` at which `Q` is at most `c / 2`; these are finitely many.
  set H := AddSubgroup.closure (Set.range γ)
  have := hQ H ((AddSubgroup.fg_iff _).mpr ⟨Set.range γ, rfl, Set.finite_range γ⟩)
  let f : (κ → ℤ) → H := fun z ↦ ⟨∑ k, z k • γ k, H.sum_mem fun k _ ↦
    H.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self k)) _⟩
  have hf : Function.Injective f := fun z w h ↦
    linearIndependent_iff_injective_fintypeLinearCombination.mp hγ (by
      simpa [f, Fintype.linearCombination_apply] using congrArg Subtype.val h)
  refine ((Northcott.finite_le (h := fun x : H ↦ Q x) (c / 2)).preimage hf.injOn).subset
    fun z hz ↦ ?_
  have hsum : ∑ k, ((z k : ℤ) : ℝ) ⊗ₜ[ℤ] γ k = (1 : ℝ) ⊗ₜ (∑ k, z k • γ k) := by
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zsmul_one, smul_tmul]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, f] at hz ⊢
  rw [← two_mul_liftBaseChange_sum_tmul, hsum, liftBaseChange_one_tmul] at hz
  linarith

/-- The extension of {lean}`Q` is positive at a nonzero real combination of the vectors
$`1 \otimes \gamma k`, for a finite $`\mathbb{Z}`-linearly independent family {lean}`γ`: if it is
not, all coefficients vanish. -/
private theorem eq_zero_of_liftBaseChange_sum_le_zero {κ : Type*} [Fintype κ]
    {Q : QuadraticMap ℤ Γ ℝ} (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x)
    {γ : κ → Γ} (hγ : LinearIndependent ℤ γ) {d : κ → ℝ}
    (hd : Q.liftBaseChange ℝ (∑ k, d k ⊗ₜ γ k) ≤ 0) : d = 0 := by
  by_contra hd0
  have h := (posDef_polar_matrix_of_northcott hQ hγ).dotProduct_mulVec_pos hd0
  rw [star_trivial, ← two_mul_liftBaseChange_sum_tmul] at h
  linarith

/-- *A quadratic map that is Northcott on finitely generated subgroups extends to a positive
definite real form.* Let {lean}`Q` be a real-valued quadratic map on an abelian group {lean}`Γ` with
only finitely many values below any bound on each finitely generated subgroup. Then its extension to
the real vector space $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` is positive definite. The rank of
{lean}`Γ` need not be finite. -/
theorem posDef_liftBaseChange_of_northcott {Q : QuadraticMap ℤ Γ ℝ}
    (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) :
    (Q.liftBaseChange ℝ).PosDef := by
  intro x hx
  obtain ⟨n, e, d, he, rfl⟩ := TauCeti.exists_linearIndependent_eq_sum_tmul x
  by_contra! h
  obtain rfl := eq_zero_of_liftBaseChange_sum_le_zero hQ he h
  simp at hx

/-! ### The Euclidean model -/

variable (Q : QuadraticMap ℤ Γ ℝ) (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x)

/-- The *Euclidean model* of a real-valued quadratic map {lean}`Q` on an abelian group {lean}`Γ`
that is Northcott on finitely generated subgroups: the real vector space
$`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`, with the inner product given by the extension of
{lean}`Q`, which is positive definite ({name}`QuadraticMap.posDef_liftBaseChange_of_northcott`). For
the Néron–Tate height on a subgroup of finite rank of the algebraic points of an abelian variety, it
is the Euclidean space of that subgroup in Vojta's method. -/
def EuclideanModel (_hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) : Type _ :=
  ℝ ⊗[ℤ] Γ

namespace EuclideanModel

noncomputable instance : AddCommGroup (Q.EuclideanModel hQ) :=
  inferInstanceAs (AddCommGroup (ℝ ⊗[ℤ] Γ))

noncomputable instance : Module ℝ (Q.EuclideanModel hQ) :=
  inferInstanceAs (Module ℝ (ℝ ⊗[ℤ] Γ))

/-- The Euclidean model of {lean}`Q` is, as a real vector space, the scalar extension
$`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`. -/
noncomputable def equivTensorProduct : Q.EuclideanModel hQ ≃ₗ[ℝ] ℝ ⊗[ℤ] Γ :=
  LinearEquiv.refl ℝ (ℝ ⊗[ℤ] Γ)

/-- The inner product structure on $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma` given by the bilinear
form associated with the extension of {lean}`Q`. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℝ (Q.EuclideanModel hQ) where
  inner x y := associated (Q.liftBaseChange ℝ) (equivTensorProduct Q hQ x)
    (equivTensorProduct Q hQ y)
  conj_inner_symm x y := by
    rw [conj_trivial]
    exact associated_isSymm ℝ _ _ _
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, associated_eq_self_apply]
    exact (posDef_liftBaseChange_of_northcott hQ).nonneg _
  add_left x y z := by simp only [map_add, LinearMap.add_apply]
  smul_left x y r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]
  definite x hx := by
    rw [associated_eq_self_apply] at hx
    by_contra hne
    exact (posDef_liftBaseChange_of_northcott hQ _
      ((equivTensorProduct Q hQ).map_ne_zero_iff.mpr hne)).ne' hx

noncomputable instance : NormedAddCommGroup (Q.EuclideanModel hQ) :=
  (core Q hQ).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (Q.EuclideanModel hQ) :=
  InnerProductSpace.ofCore (core Q hQ).toCore

variable {Q hQ}

/-- The inner product of the Euclidean model is the bilinear form associated with the extension
of {lean}`Q` to $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`. -/
theorem inner_def (x y : Q.EuclideanModel hQ) :
    ⟪x, y⟫ = associated (Q.liftBaseChange ℝ) (equivTensorProduct Q hQ x)
      (equivTensorProduct Q hQ y) := by
  rfl

/-- The squared norm of a vector of the Euclidean model is the value at it of the extension of
{lean}`Q` to $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`. -/
theorem norm_sq_eq (x : Q.EuclideanModel hQ) :
    ‖x‖ ^ 2 = Q.liftBaseChange ℝ (equivTensorProduct Q hQ x) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, associated_eq_self_apply]

end EuclideanModel

/-- The homomorphism $`P \mapsto 1 \otimes P` from {lean}`Γ` to the Euclidean model of {lean}`Q`. -/
noncomputable def euclideanModelMap : Γ →+ Q.EuclideanModel hQ :=
  ((EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap.restrictScalars ℤ ∘ₗ
    TensorProduct.mk ℤ ℝ Γ 1).toAddMonoidHom

variable {Q hQ}

/-- Under the identification of the Euclidean model with $`\mathbb{R} \otimes_{\mathbb{Z}} \Gamma`,
the image of {lean}`P` is the pure tensor $`1 \otimes P`. -/
@[simp]
theorem EuclideanModel.equivTensorProduct_euclideanModelMap (P : Γ) :
    equivTensorProduct Q hQ (euclideanModelMap Q hQ P) = (1 : ℝ) ⊗ₜ P :=
  (rfl)

/-- The inner product of the images of two elements of {lean}`Γ` is half the polar value
{lean}`Q (P + R) - Q P - Q R`. -/
@[simp]
theorem inner_euclideanModelMap (P R : Γ) :
    ⟪euclideanModelMap Q hQ P, euclideanModelMap Q hQ R⟫ = polar Q P R / 2 := by
  rw [EuclideanModel.inner_def, EuclideanModel.equivTensorProduct_euclideanModelMap,
    EuclideanModel.equivTensorProduct_euclideanModelMap]
  have h := LinearMap.congr_fun₂ (two_nsmul_associated ℝ (Q.liftBaseChange ℝ))
    ((1 : ℝ) ⊗ₜ P) ((1 : ℝ) ⊗ₜ R)
  simp [polarBilin_liftBaseChange, two_nsmul] at h
  linarith

/-- The squared norm of the image of $`P \in \Gamma` is {lean}`Q P`. -/
@[simp]
theorem norm_sq_euclideanModelMap (P : Γ) : ‖euclideanModelMap Q hQ P‖ ^ 2 = Q P := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanModelMap, polar_self, two_nsmul]
  ring

/-- The norm of the image of $`P \in \Gamma` is {lean}`√(Q P)`. -/
theorem norm_euclideanModelMap (P : Γ) : ‖euclideanModelMap Q hQ P‖ = √(Q P) := by
  rw [← norm_sq_euclideanModelMap, Real.sqrt_sq (norm_nonneg _)]

/-- *The kernel of $`\Gamma \to \mathbb{R} \otimes_{\mathbb{Z}} \Gamma` is the torsion of
{lean}`Γ`*: an element of {lean}`Γ` maps to $`0` in the Euclidean model exactly when it has finite
order. -/
@[simp]
theorem euclideanModelMap_eq_zero_iff {P : Γ} :
    euclideanModelMap Q hQ P = 0 ↔ IsOfFinAddOrder P := by
  rw [← (EuclideanModel.equivTensorProduct Q hQ).map_eq_zero_iff,
    EuclideanModel.equivTensorProduct_euclideanModelMap,
    TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder]

/-- Two elements of {lean}`Γ` have the same image in the Euclidean model exactly when they differ by
torsion. -/
theorem euclideanModelMap_eq_iff {P R : Γ} :
    euclideanModelMap Q hQ P = euclideanModelMap Q hQ R ↔ IsOfFinAddOrder (P - R) := by
  rw [← sub_eq_zero, ← map_sub, euclideanModelMap_eq_zero_iff]

/-- The image of {lean}`Γ` spans its Euclidean model. -/
theorem span_range_euclideanModelMap :
    Submodule.span ℝ (Set.range (euclideanModelMap Q hQ)) = ⊤ := by
  have h := TauCeti.span_one_tmul_eq_top_of_isOfFinAddOrder (A := ℝ) (s := (Set.univ : Set Γ))
    fun x ↦ ⟨x, AddSubgroup.subset_closure (Set.mem_univ x), by simp⟩
  rw [Set.image_univ] at h
  have hrange : Set.range (euclideanModelMap Q hQ) =
      (EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap ''
        Set.range fun x : Γ ↦ (1 : ℝ) ⊗ₜ[ℤ] x := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun P ↦ ?_)
    simp [LinearEquiv.eq_symm_apply]
  rw [hrange, Submodule.span_image, h, Submodule.map_top,
    LinearMap.range_eq_top.mpr (EuclideanModel.equivTensorProduct Q hQ).symm.surjective]

/-- *The images of a family of elements of {lean}`Γ` are linearly independent over $`\mathbb{R}`
exactly when the family is linearly independent over $`\mathbb{Z}`.* -/
theorem linearIndependent_euclideanModelMap_iff {ι : Type*} {v : ι → Γ} :
    LinearIndependent ℝ (euclideanModelMap Q hQ ∘ v) ↔ LinearIndependent ℤ v := by
  refine ⟨fun h ↦ LinearIndependent.of_comp (euclideanModelMap Q hQ).toIntLinearMap
    (h.restrict_scalars' ℤ), fun hv ↦ ?_⟩
  -- `ℝ` is flat over `ℤ`, so `1 ⊗ v` is linearly independent in `ℝ ⊗[ℤ] Γ`.
  refine LinearIndependent.of_comp (EuclideanModel.equivTensorProduct Q hQ).toLinearMap ?_
  simpa [Function.comp_def] using Module.Flat.linearIndependent_one_tmul (S := ℝ) hv

/-- *The dimension of the Euclidean model is the rank of {lean}`Γ`.* -/
@[simp]
theorem rank_euclideanModel : Module.rank ℝ (Q.EuclideanModel hQ) = Module.rank ℤ Γ :=
  (EuclideanModel.equivTensorProduct Q hQ).rank_eq.trans (TensorProduct.isBaseChange ℤ Γ ℝ).rank_eq

/-- *The dimension of the Euclidean model is the rank of {lean}`Γ`*, {name}`finrank` version. -/
@[simp]
theorem finrank_euclideanModel : finrank ℝ (Q.EuclideanModel hQ) = finrank ℤ Γ :=
  (EuclideanModel.equivTensorProduct Q hQ).finrank_eq.trans
    (TensorProduct.isBaseChange ℤ Γ ℝ).finrank_eq

/-- The Euclidean model of {lean}`Q` is finite-dimensional when {lean}`Γ` has finite rank. -/
theorem EuclideanModel.finiteDimensional (h : Module.rank ℤ Γ < Cardinal.aleph0) :
    FiniteDimensional ℝ (Q.EuclideanModel hQ) :=
  Module.rank_lt_aleph0_iff.mp ((rank_euclideanModel (Q := Q) (hQ := hQ)).symm ▸ h)

/-! ### Functoriality -/

variable {Γ' : Type*} [AddCommGroup Γ']

/-- *An injective homomorphism $`f : \Gamma' \to \Gamma` induces a linear isometry of Euclidean
models*, from that of the restriction $`Q \circ f` into that of {lean}`Q`. For the inclusion of a
subgroup, the Euclidean model of the subgroup is a subspace of that of {lean}`Γ`. -/
noncomputable def EuclideanModel.map (f : Γ' →+ Γ) (hf : Function.Injective f) :
    -- The hypothesis is restated for `Q.comp f.toIntLinearMap`, which is `Q ∘ f` by definition,
    -- so that the instances of the Euclidean model of `Q.comp f.toIntLinearMap` apply.
    (Q.comp f.toIntLinearMap).EuclideanModel
        (show ∀ H : AddSubgroup Γ', H.FG → Northcott fun x : H ↦ Q.comp f.toIntLinearMap x from
          TauCeti.northcott_comp_of_injective hQ hf) →ₗᵢ[ℝ]
      Q.EuclideanModel hQ where
  toLinearMap := (EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap ∘ₗ
    f.toIntLinearMap.baseChange ℝ ∘ₗ (EuclideanModel.equivTensorProduct _ _).toLinearMap
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanModel.norm_sq_eq, ← liftBaseChange_comp_baseChange]

/-- The isometry induced by {lean}`f` sends the image of {lean}`P` to the image of {lean}`f P`. -/
@[simp]
theorem EuclideanModel.map_euclideanModelMap (f : Γ' →+ Γ) (hf : Function.Injective f) (P : Γ') :
    EuclideanModel.map (hQ := hQ) f hf (euclideanModelMap (Q.comp f.toIntLinearMap) _ P) =
      euclideanModelMap Q hQ (f P) :=
  (EuclideanModel.equivTensorProduct Q hQ).injective (by simp [EuclideanModel.map])

end QuadraticMap
