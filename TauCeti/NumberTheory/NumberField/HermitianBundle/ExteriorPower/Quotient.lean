/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Split
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Section
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Prod
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Submodule

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a hermitian vector bundle along a saturated sub-bundle

Let {forward_lean}`Ē` be a hermitian vector bundle over $`\operatorname{Spec} \mathcal{O} K` and
$`F \subset E` a saturated submodule ($`E / F` torsion-free), with the restricted metric on $`F` and
the quotient metric on $`E / F`. For the short exact sequence
$`0 \to F \to \bar{E} \to \bar{E} / F \to 0` the determinants satisfy

$`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}`

isometrically. The map sends $`(x_1 \land \cdots \land x_p) \otimes (y_1 \land \cdots \land y_q)` to
$`x_1 \land \cdots \land x_p \land s y_1 \land \cdots \land s y_q` for a section $`s` of
$`E \to E / F`, which exists because $`E / F` is projective
({name}`TauCeti.HermitianBundle.quotientSection`). Through the splitting $`F \times E / F \simeq E`,
$`(x, y) \mapsto x + s y` ({name}`Submodule.prodEquivOfSection`), it is the wedge product
{name}`TauCeti.exteriorPower.wedgeTensorEquivOfFinrank` (the map of
{name}`TauCeti.HermitianBundle.isometryEquivDetProd`) followed by the induced map of top exterior
powers. The isometry does not depend on the choice of section, so
{forward}`TauCeti.HermitianBundle.isometryEquivDetQuotient` is canonical.

It is an isometry by a Gram determinant computation at each embedding $`\sigma`. Write
$`s y_j = L_j + w_j` in $`E_{\sigma}` with $`L_j` orthogonal to $`F_{\sigma}` (the lift defining the
quotient metric) and $`w_j \in F_{\sigma}`. If $`x_1, \ldots, x_p` are linearly dependent, both
sides vanish. Otherwise they span $`F_{\sigma}`, which has dimension $`p`, so each $`w_j` is a
combination of the $`x_i`, and the Gram matrix of $`x_1, \ldots, x_p, s y_1, \ldots, s y_q` factors
as a block unitriangular matrix times the block triangular matrix with diagonal blocks the Gram
matrices of the $`x_i` and of the $`L_j`.

## Main definitions

* {forward}`TauCeti.HermitianMetric.isometryEquivWedgeQuotient`: for $`F` and $`E / F` finitely
  generated projective of ranks $`p` and $`q`, the isometry
  $`{\textstyle\bigwedge}^p h|_F \otimes {\textstyle\bigwedge}^q (h \text{ on } E / F) \cong {\textstyle\bigwedge}^n h`,
  $`n = p + q`.
* {forward}`TauCeti.HermitianBundle.isometryEquivDetQuotient`: the isometry
  $`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}`.

## Main results

* {forward}`TauCeti.HermitianMetric.exteriorPower_form_wedgeQuotient`: the map multiplies the
  exterior power forms.
* {forward}`TauCeti.HermitianMetric.isometryEquivWedgeQuotient_eq`: the isometries built from any
  two sections are equal.
* {forward}`TauCeti.HermitianBundle.isometryEquivDetQuotient_eq`:
  $`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}` is the isometry
  $`x \otimes y \mapsto x \land s y` for every section $`s`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
* [Deligne](https://www.numdam.org/item/SB_1983-1984__26__25_0/), §2.1, p. 36
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]
variable (h : HermitianMetric K E) (F : Submodule (𝓞 K) E)

/-- A Gram matrix whose rows are indexed by linearly dependent vectors has determinant zero. -/
private theorem det_form_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : K →+* ℂ)
    {v : ι → Codomain σ ⊗[𝓞 K] E} (hv : ¬ LinearIndependent ℂ v)
    (b : ι → Codomain σ ⊗[𝓞 K] E) :
    (Matrix.of fun i j ↦ h.form σ (v i) (b j)).det = 0 := by
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hv
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨star c, fun h0 ↦ hi₀ ?_, ?_⟩
  · simpa using congrFun h0 i₀
  · ext j
    simpa [Matrix.vecMul, dotProduct, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ₂] using
      congrArg (fun w ↦ h.form σ w (b j)) hc

/-- Expanding a vector $`L + \sum_k c_k x_k` in the first argument of the form, with $`L` orthogonal
to $`F_{\sigma}` and the $`x_k` in $`F_{\sigma}`. -/
private theorem form_quotientLift_add_sum [Module.Finite (𝓞 K) E] (σ : K →+* ℂ) {p : ℕ}
    (u : Fin p → Codomain σ ⊗[𝓞 K] F) (c : Fin p → ℂ) (y : Codomain σ ⊗[𝓞 K] (E ⧸ F))
    (b : Codomain σ ⊗[𝓞 K] E) :
    h.form σ (h.quotientLift F σ y + ∑ k, c k • F.subtype.baseChange (Codomain σ) (u k)) b =
      h.form σ (h.quotientLift F σ y) b +
        ∑ k, star (c k) * h.form σ (F.subtype.baseChange (Codomain σ) (u k)) b := by
  simp [map_sum, LinearMap.sum_apply]

/-- If {lean}`u` is a basis of $`F_{\sigma}`, every vector of $`E_{\sigma}` is the orthogonal lift
of its class plus a combination of the $`u_k`. -/
private theorem exists_eq_quotientLift_add_sum [NumberField K] [Module.Finite (𝓞 K) E]
    (σ : K →+* ℂ) {p : ℕ} (hp : Module.finrank ℂ (Codomain σ ⊗[𝓞 K] F) = p)
    {u : Fin p → Codomain σ ⊗[𝓞 K] F} (hu : LinearIndependent ℂ u) (v : Codomain σ ⊗[𝓞 K] E) :
    ∃ c : Fin p → ℂ, v = h.quotientLift F σ (F.mkQ.baseChange (Codomain σ) v) +
      ∑ k, c k • F.subtype.baseChange (Codomain σ) (u k) := by
  have : Module.Finite (𝓞 K) F := Module.Finite.of_injective F.subtype F.injective_subtype
  have : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] F) := Module.Finite.trans (Codomain σ) _
  obtain ⟨z, hz⟩ := h.exists_eq_quotientLift_add F σ v
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hu.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hp])) ▸ Submodule.mem_top :
      z ∈ Submodule.span ℂ (Set.range u))
  refine ⟨c, hz.trans ?_⟩
  rw [← hc, map_sum]
  simp [LinearMap.map_smul_of_tower]

/-- The Gram determinant along a saturated submodule, when the vectors {lean}`u` of $`F_{\sigma}`
form a basis: the Gram matrix factors as a block unitriangular matrix times a block triangular one.
-/
private theorem det_form_append_of_linearIndependent [NumberField K] [Module.Finite (𝓞 K) E]
    (σ : K →+* ℂ) {p q : ℕ} (hp : Module.finrank ℂ (Codomain σ ⊗[𝓞 K] F) = p)
    {u : Fin p → Codomain σ ⊗[𝓞 K] F} (hu : LinearIndependent ℂ u)
    (u' : Fin p → Codomain σ ⊗[𝓞 K] F) (a a' : Fin q → Codomain σ ⊗[𝓞 K] E) :
    (Matrix.of fun i j ↦ h.form σ (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u) a i)
        (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u') a' j)).det =
      (Matrix.of fun i j ↦ h.form σ (F.subtype.baseChange (Codomain σ) (u i))
          (F.subtype.baseChange (Codomain σ) (u' j))).det *
        (Matrix.of fun i j ↦ (h.quotient F).form σ (F.mkQ.baseChange (Codomain σ) (a i))
          (F.mkQ.baseChange (Codomain σ) (a' j))).det := by
  set g := F.subtype.baseChange (Codomain σ)
  set π := F.mkQ.baseChange (Codomain σ)
  set L := h.quotientLift F σ
  set A := Matrix.of fun i j ↦ h.form σ (g (u i)) (g (u' j))
  set B := Matrix.of fun i j ↦ h.form σ (g (u i)) (a' j)
  set C := Matrix.of fun i j ↦ h.form σ (a i) (g (u' j))
  set D := Matrix.of fun i j ↦ h.form σ (a i) (a' j)
  set G := Matrix.of fun i j ↦ (h.quotient F).form σ (π (a i)) (π (a' j))
  have hmat : (Matrix.of fun i j ↦ h.form σ (Fin.append (g ∘ u) a i) (Fin.append (g ∘ u') a' j)) =
      (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;>
      simp [A, B, C, D]
  rw [hmat, Matrix.det_submatrix_equiv_self]
  -- Write the `F_σ`-component of each `a i` in terms of the basis `u`.
  choose c hc using fun i ↦ h.exists_eq_quotientLift_add_sum F σ hp hu (a i)
  have horth : ∀ i (w : Codomain σ ⊗[𝓞 K] F), h.form σ (L (π (a i))) (g w) = 0 := fun i w ↦
    h.form_eq_zero_symm.mp
      ((h.isOrthogonalFiber_iff F).1 (h.isOrthogonalFiber_quotientLift F σ _) w)
  set Γ : Matrix (Fin q) (Fin p) ℂ := Matrix.of fun i k ↦ star (c i k)
  have hblocks : Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 0 Γ 1 * Matrix.fromBlocks A B 0 G := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero]
    congr 1
    · ext i j
      simp only [C, Γ, A, Matrix.of_apply, Matrix.mul_apply]
      rw [hc i, form_quotientLift_add_sum, horth, zero_add]
    · ext i j
      obtain ⟨z', hz'⟩ := h.exists_eq_quotientLift_add F σ (a' j)
      simp only [D, Γ, B, G, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
        quotient_form_apply]
      conv_lhs => rw [hc i]
      rw [form_quotientLift_add_sum, add_comm]
      congr 1
      conv_lhs => rw [hz']
      rw [map_add, horth, add_zero]
  rw [hblocks, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul]

/-- *The Gram determinant along a saturated submodule.* For $`p = \dim F_{\sigma}`, vectors $`u, u'`
of $`F_{\sigma}` and $`a, a'` of $`E_{\sigma}`, the Gram determinant of the concatenated families is
the Gram determinant of $`u, u'` times that of the classes of $`a, a'` for the quotient metric. -/
private theorem det_form_append [NumberField K] [Module.Finite (𝓞 K) E] (σ : K →+* ℂ) {p q : ℕ}
    (hp : Module.finrank ℂ (Codomain σ ⊗[𝓞 K] F) = p)
    (u u' : Fin p → Codomain σ ⊗[𝓞 K] F) (a a' : Fin q → Codomain σ ⊗[𝓞 K] E) :
    (Matrix.of fun i j ↦ h.form σ (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u) a i)
        (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u') a' j)).det =
      (Matrix.of fun i j ↦ h.form σ (F.subtype.baseChange (Codomain σ) (u i))
          (F.subtype.baseChange (Codomain σ) (u' j))).det *
        (Matrix.of fun i j ↦ (h.quotient F).form σ (F.mkQ.baseChange (Codomain σ) (a i))
          (F.mkQ.baseChange (Codomain σ) (a' j))).det := by
  by_cases hu : LinearIndependent ℂ u
  · exact h.det_form_append_of_linearIndependent F σ hp hu u' a a'
  -- `u` is dependent, hence so are its image in `E_σ` and the concatenated family.
  have hgu : ¬ LinearIndependent ℂ (F.subtype.baseChange (Codomain σ) ∘ u) := fun hgu ↦
    hu (hgu.of_comp ((F.subtype.baseChange (Codomain σ)).restrictScalars ℂ))
  have hA := h.det_form_eq_zero σ hgu (F.subtype.baseChange (Codomain σ) ∘ u')
  simp only [Function.comp_apply] at hA
  rw [hA, zero_mul]
  refine h.det_form_eq_zero σ (fun hv ↦ hgu ?_) _
  simpa only [Function.comp_def, Fin.append_left] using hv.comp _ (Fin.castAdd_injective p q)

variable [NumberField K] [Module.Finite (𝓞 K) E] [Module.Projective (𝓞 K) F]
  [Module.Projective (𝓞 K) (E ⧸ F)]
variable (s : E ⧸ F →ₗ[𝓞 K] E) (hs : F.mkQ ∘ₗ s = LinearMap.id)

omit [Module.Projective (𝓞 K) F] [Module.Projective (𝓞 K) (E ⧸ F)] in
/-- *The wedge product along a saturated submodule multiplies the exterior power forms*: for a
section {lean}`s` of $`E \to E / F` and {lean}`p` the rank of {lean}`F`, the map
$`x \otimes y \mapsto x \land s y`,
$`{\textstyle\bigwedge}^p F \otimes {\textstyle\bigwedge}^q (E / F) \to {\textstyle\bigwedge}^n E`,
$`p + q = n`, satisfies
$`({\textstyle\bigwedge}^n h)_\sigma(x \land s y, x' \land s y') = ({\textstyle\bigwedge}^p h|_F)_\sigma(x, x') \, ({\textstyle\bigwedge}^q (h \text{ on } E / F))_\sigma(y, y')`.
-/
theorem exteriorPower_form_wedgeQuotient (σ : K →+* ℂ) {p q n : ℕ}
    (hp : Module.finrank (𝓞 K) F = p) (hpq : p + q = n) (x x' : ⋀[𝓞 K]^p F)
    (y y' : ⋀[𝓞 K]^q (E ⧸ F)) :
    (h.exteriorPower n).form σ
        (1 ⊗ₜ (F.prodEquivOfSection s hs).exteriorPower n
          (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq (x ⊗ₜ y)))
        (1 ⊗ₜ (F.prodEquivOfSection s hs).exteriorPower n
          (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq (x' ⊗ₜ y'))) =
      ((h.comap F.subtype F.injective_subtype).exteriorPower p).form σ (1 ⊗ₜ x) (1 ⊗ₜ x') *
        ((h.quotient F).exteriorPower q).form σ (1 ⊗ₜ y) (1 ⊗ₜ y') := by
  subst hpq
  let w := ((F.prodEquivOfSection s hs).exteriorPower (p + q)).toLinearMap ∘ₗ
    exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q (p + q) rfl
  have hw : ∀ t, (F.prodEquivOfSection s hs).exteriorPower (p + q)
      (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q (p + q) rfl t) = w t := fun _ ↦ rfl
  rw [hw, hw, mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti (w ∘ₗ (TensorProduct.mk _ _ _).flip y)
    (w ∘ₗ (TensorProduct.mk _ _ _).flip y') σ _ (fun u u' ↦ ?_) x x'
  rw [mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u))
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u')) σ _
    (fun v v' ↦ ?_) y y'
  have happ : ∀ (u : Fin p → F) (v : Fin q → E ⧸ F) (i : Fin (p + q)),
      (1 : Codomain σ) ⊗ₜ[𝓞 K] F.prodEquivOfSection s hs
        (Fin.append (LinearMap.inl (𝓞 K) F (E ⧸ F) ∘ u) (LinearMap.inr (𝓞 K) F (E ⧸ F) ∘ v) i) =
        Fin.append (F.subtype.baseChange (Codomain σ) ∘ fun i ↦ 1 ⊗ₜ u i)
          (fun i ↦ 1 ⊗ₜ s (v i)) i := fun u v i ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
  have hπ : ∀ v : Fin q → E ⧸ F, ∀ i,
      F.mkQ.baseChange (Codomain σ) (1 ⊗ₜ s (v i)) = 1 ⊗ₜ v i := fun v i ↦ by
    rw [LinearMap.baseChange_tmul, ← LinearMap.comp_apply, hs, LinearMap.id_apply]
  simp only [w, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id,
    LinearEquiv.exteriorPower_apply_ιMulti, exteriorPower_form_tmul_ιMulti, comap_form_tmul]
  simp only [Function.comp_apply, happ]
  rw [h.det_form_append F σ ((Codomain.finrank_baseChange σ F).trans hp)]
  simp only [hπ, LinearMap.baseChange_tmul, Submodule.subtype_apply]

/-- For a submodule {lean}`F` with {lean}`F` and $`E / F` finitely generated projective of ranks
{lean}`p` and {lean}`q`, and a section {lean}`s` of $`E \to E / F`, the map
$`x \otimes y \mapsto x \land s y` is an isometry
$`{\textstyle\bigwedge}^p h|_F \otimes {\textstyle\bigwedge}^q (h \text{ on } E / F) \cong {\textstyle\bigwedge}^n h`,
$`n = p + q`, for the restricted and quotient metrics. -/
def isometryEquivWedgeQuotient {p q n : ℕ} (hp : Module.finrank (𝓞 K) F = p)
    (hq : Module.finrank (𝓞 K) (E ⧸ F) = q) (hpq : p + q = n) :
    IsometryEquiv (((h.comap F.subtype F.injective_subtype).exteriorPower p).tmul
      ((h.quotient F).exteriorPower q)) (h.exteriorPower n) where
  toLinearEquiv := (exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) F (E ⧸ F) hp hq hpq).trans
    ((F.prodEquivOfSection s hs).exteriorPower n)
  form_tmul σ := form_tmul_map_eq_of_tmul_tmul _ σ fun x x' y y' ↦ by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      exteriorPower.wedgeTensorEquivOfFinrank_apply, tmul_form_tmul_tmul]
    exact h.exteriorPower_form_wedgeQuotient F s hs σ hp hpq x x' y y'

@[simp]
theorem isometryEquivWedgeQuotient_apply {p q n : ℕ} (hp : Module.finrank (𝓞 K) F = p)
    (hq : Module.finrank (𝓞 K) (E ⧸ F) = q) (hpq : p + q = n)
    (t : ⋀[𝓞 K]^p F ⊗[𝓞 K] ⋀[𝓞 K]^q (E ⧸ F)) :
    h.isometryEquivWedgeQuotient F s hs hp hq hpq t =
      (F.prodEquivOfSection s hs).exteriorPower n
        (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq t) :=
  congrArg ((F.prodEquivOfSection s hs).exteriorPower n)
    (exteriorPower.wedgeTensorEquivOfFinrank_apply hp hq hpq t)

/-- *The isometry does not depend on the section*: for two sections $`s, s'` of $`E \to E / F`, the
isometries $`x \otimes y \mapsto x \land s y` and $`x \otimes y \mapsto x \land s' y` are equal. The
underlying algebraic statement is {name}`TauCeti.exteriorPower.prodEquivOfSection_wedgeTensor_eq`.
-/
theorem isometryEquivWedgeQuotient_eq (s' : E ⧸ F →ₗ[𝓞 K] E) (hs' : F.mkQ ∘ₗ s' = LinearMap.id)
    {p q n : ℕ} (hp : Module.finrank (𝓞 K) F = p) (hq : Module.finrank (𝓞 K) (E ⧸ F) = q)
    (hpq : p + q = n) :
    h.isometryEquivWedgeQuotient F s hs hp hq hpq =
      h.isometryEquivWedgeQuotient F s' hs' hp hq hpq := by
  have : Module.Finite (𝓞 K) F := Module.Finite.of_injective F.subtype F.injective_subtype
  have : Module.Projective (𝓞 K) E := .of_equiv (F.prodEquivOfSection s hs)
  refine IsometryEquiv.ext fun t ↦ ?_
  rw [isometryEquivWedgeQuotient_apply, isometryEquivWedgeQuotient_apply]
  exact exteriorPower.prodEquivOfSection_wedgeTensor_eq F hs hs' hp.le hpq t

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)
  (F : Submodule (𝓞 K) Ē) [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- *The determinant along a saturated sub-bundle*: for $`F \subset E` saturated, with the
restricted metric on {lean}`F` and the quotient metric on $`E / F`, the map
$`(x_1 \land \cdots \land x_p) \otimes (y_1 \land \cdots \land y_q) \mapsto x_1 \land \cdots \land x_p \land s y_1 \land \cdots \land s y_q`,
for the section $`s` = {lean}`quotientSection Ē F`, is an isometry
$`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}`. -/
def isometryEquivDetQuotient :
    HermitianMetric.IsometryEquiv ((Ē.ofSubmodule F).det.tmul (Ē.quotient F).det).metric
      Ē.det.metric :=
  Ē.metric.isometryEquivWedgeQuotient F (Ē.quotientSection F) (Ē.mkQ_comp_quotientSection F)
    (rank_def (Ē.ofSubmodule F)).symm (rank_def (Ē.quotient F)).symm
    (Ē.rank_ofSubmodule_add_rank_quotient F)

/-- The isometry $`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}` sends $`a \otimes b` to
$`a \land s b`, for the section $`s` = {lean}`quotientSection Ē F`. -/
@[simp]
theorem isometryEquivDetQuotient_apply
    (t : ⋀[𝓞 K]^(Ē.ofSubmodule F).rank F ⊗[𝓞 K] ⋀[𝓞 K]^(Ē.quotient F).rank (Ē ⧸ F)) :
    Ē.isometryEquivDetQuotient F t =
      (F.prodEquivOfSection (Ē.quotientSection F) (Ē.mkQ_comp_quotientSection F)).exteriorPower
        Ē.rank (exteriorPower.wedgeTensor (𝓞 K) F (Ē ⧸ F) _ _ Ē.rank
          (Ē.rank_ofSubmodule_add_rank_quotient F) t) :=
  HermitianMetric.isometryEquivWedgeQuotient_apply _ _ _ _ _ _ _ t

@[simp]
theorem toLinearEquiv_isometryEquivDetQuotient :
    (Ē.isometryEquivDetQuotient F).toLinearEquiv =
      (exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) (Ē.ofSubmodule F) (Ē.quotient F)
        (rank_def _).symm (rank_def _).symm (Ē.rank_ofSubmodule_add_rank_quotient F)).trans
        ((F.prodEquivOfSection (Ē.quotientSection F)
          (Ē.mkQ_comp_quotientSection F)).exteriorPower Ē.rank) :=
  (rfl)

/-- *$`\det F \otimes \det(\bar{E} / F) \cong \det \bar{E}` does not depend on the section*: it is
the isometry $`x \otimes y \mapsto x \land s y` for every section {lean}`s` of $`E \to E / F`, not
only for {lean}`quotientSection Ē F`. -/
theorem isometryEquivDetQuotient_eq (s : Ē ⧸ F →ₗ[𝓞 K] Ē) (hs : F.mkQ ∘ₗ s = LinearMap.id) :
    Ē.isometryEquivDetQuotient F =
      Ē.metric.isometryEquivWedgeQuotient F s hs (rank_def (Ē.ofSubmodule F)).symm
        (rank_def (Ē.quotient F)).symm (Ē.rank_ofSubmodule_add_rank_quotient F) :=
  HermitianMetric.isometryEquivWedgeQuotient_eq _ _ _ _ _ _ _ _ _

end HermitianBundle

end TauCeti
