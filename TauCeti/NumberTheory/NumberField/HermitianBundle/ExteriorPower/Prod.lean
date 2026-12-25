/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Top
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Prod
public import TauCeti.NumberTheory.NumberField.HermitianBundle.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of an orthogonal sum of hermitian vector bundles

For hermitian vector bundles $`E` and $`F` over $`\operatorname{Spec} \mathcal{O} K`, of ranks $`p`
and $`q`, the wedge product $`a \otimes b \mapsto a \land b` is an isometry

$`\det E \otimes \det F \cong \det (E \oplus F)`.

The underlying $`\mathcal{O} K`-linear isomorphism
$`\bigwedge^p E \otimes \bigwedge^q F \simeq \bigwedge^{p + q} (E \times F)` is
{name}`TauCeti.exteriorPower.wedgeTensorEquivOfFinrank`. It is an isometry because the Gram matrix
of the concatenated family $`(x_1, 0), \ldots, (x_p, 0), (0, y_1), \ldots, (0, y_q)` for the
orthogonal sum metric is block diagonal, with blocks the Gram matrices of the $`x_i` and of the
$`y_j`, so its determinant is the product of theirs:

$`\left(\bigwedge^n (h \oplus h')\right)_\sigma(x \wedge y, x' \wedge y') = \left(\bigwedge^p h\right)_\sigma(x, x') \left(\bigwedge^q h'\right)_\sigma(y, y')`.

The identity of forms holds for all degrees $`p + q = n` and arbitrary modules
({forward}`TauCeti.HermitianMetric.exteriorPower_prod_form_wedgeTensor`); only bijectivity of the
wedge product uses that $`p` and $`q` are the ranks.

## Main definitions

* {forward}`TauCeti.HermitianMetric.isometryEquivWedgeTensor`: for finitely generated projective
  $`E` and $`F` of ranks $`p` and $`q`, the isometry
  $`\bigwedge^p h \otimes \bigwedge^q h' \cong \bigwedge^{p + q} (h \oplus h')`.
* {forward}`TauCeti.HermitianBundle.isometryEquivDetProd`: the isometry
  $`\det E \otimes \det F \cong \det (E \oplus F)`.

## Main results

* {forward}`TauCeti.HermitianMetric.exteriorPower_prod_form_wedgeTensor`: the wedge product
  multiplies the exterior power forms.

## References

* J.-B. Bost, _Périodes et isogénies des variétés abéliennes sur les corps de nombres_,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616,
  §2.1.
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K : Type*} [Field K]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- The Gram matrix of a concatenated family
$`(x_1, 0), \ldots, (x_p, 0), (0, y_1), \ldots, (0, y_q)` for the orthogonal sum metric is block
diagonal, so its determinant is the product of the Gram determinants of the two families. -/
private theorem det_prod_form_append (σ : K →+* ℂ) {p q : ℕ} (u u' : Fin p → E)
    (v v' : Fin q → F) :
    (Matrix.of fun i j ↦ (h.prod h').form σ
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u) (LinearMap.inr (𝓞 K) E F ∘ v) i)
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u') (LinearMap.inr (𝓞 K) E F ∘ v') j)).det =
      (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ u i) (1 ⊗ₜ u' j)).det *
        (Matrix.of fun i j ↦ h'.form σ (1 ⊗ₜ v i) (1 ⊗ₜ v' j)).det := by
  have hmat : (Matrix.of fun i j ↦ (h.prod h').form σ
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u) (LinearMap.inr (𝓞 K) E F ∘ v) i)
        (1 ⊗ₜ Fin.append (LinearMap.inl (𝓞 K) E F ∘ u') (LinearMap.inr (𝓞 K) E F ∘ v') j)) =
      (Matrix.fromBlocks (Matrix.of fun i j ↦ h.form σ (1 ⊗ₜ u i) (1 ⊗ₜ u' j)) 0 0
        (Matrix.of fun i j ↦ h'.form σ (1 ⊗ₜ v i) (1 ⊗ₜ v' j))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;>
      simp
  rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- *The wedge product multiplies the exterior power forms*: for the orthogonal sum metric,
$`\left(\bigwedge^n (h \oplus h')\right)_\sigma(x \wedge y, x' \wedge y') = \left(\bigwedge^p h\right)_\sigma(x, x') \left(\bigwedge^q h'\right)_\sigma(y, y')`
for $`x, x' \in \bigwedge^p E` and $`y, y' \in \bigwedge^q F`, $`p + q = n`. -/
theorem exteriorPower_prod_form_wedgeTensor (σ : K →+* ℂ) {p q n : ℕ} (hpq : p + q = n)
    (x x' : ⋀[𝓞 K]^p E) (y y' : ⋀[𝓞 K]^q F) :
    ((h.prod h').exteriorPower n).form σ
        (1 ⊗ₜ exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq (x ⊗ₜ y))
        (1 ⊗ₜ exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq (x' ⊗ₜ y')) =
      (h.exteriorPower p).form σ (1 ⊗ₜ x) (1 ⊗ₜ x') *
        (h'.exteriorPower q).form σ (1 ⊗ₜ y) (1 ⊗ₜ y') := by
  subst hpq
  -- Reduce `x, x'` and then `y, y'` to decomposable vectors, where the identity is the Gram
  -- determinant of a block diagonal matrix.
  let w := exteriorPower.wedgeTensor (𝓞 K) E F p q (p + q) rfl
  rw [mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti (w ∘ₗ (TensorProduct.mk _ _ _).flip y)
    (w ∘ₗ (TensorProduct.mk _ _ _).flip y') σ _ (fun u u' ↦ ?_) x x'
  rw [mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u))
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u')) σ _
    (fun v v' ↦ ?_) y y'
  simp only [w, LinearMap.comp_apply, TensorProduct.mk_apply,
    exteriorPower.wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id,
    exteriorPower_form_tmul_ιMulti]
  exact h.det_prod_form_append h' σ u u' v v'

variable [Module.Finite (𝓞 K) E] [Module.Projective (𝓞 K) E] [Module.Finite (𝓞 K) F]
  [Module.Projective (𝓞 K) F]

/-- For finitely generated projective {lean}`E` and {lean}`F` of ranks {lean}`p` and {lean}`q`, the
wedge product $`a \otimes b \mapsto a \land b` is an isometry
$`\bigwedge^p h \otimes \bigwedge^q h' \cong \bigwedge^n (h \oplus h')`, $`n = p + q`: the
determinant of an orthogonal sum is the tensor product of the determinants. -/
def isometryEquivWedgeTensor {p q n : ℕ} (hp : Module.finrank (𝓞 K) E = p)
    (hq : Module.finrank (𝓞 K) F = q) (hpq : p + q = n) :
    IsometryEquiv ((h.exteriorPower p).tmul (h'.exteriorPower q))
      ((h.prod h').exteriorPower n) where
  toLinearEquiv := exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) E F hp hq hpq
  form_tmul σ := form_tmul_map_eq_of_tmul_tmul _ σ fun x x' y y' ↦ by
    simp only [LinearEquiv.coe_toLinearMap, exteriorPower.wedgeTensorEquivOfFinrank_apply,
      exteriorPower_prod_form_wedgeTensor, tmul_form_tmul_tmul]

@[simp]
theorem isometryEquivWedgeTensor_apply {p q n : ℕ} (hp : Module.finrank (𝓞 K) E = p)
    (hq : Module.finrank (𝓞 K) F = q) (hpq : p + q = n) (t : ⋀[𝓞 K]^p E ⊗[𝓞 K] ⋀[𝓞 K]^q F) :
    h.isometryEquivWedgeTensor h' hp hq hpq t = exteriorPower.wedgeTensor (𝓞 K) E F p q n hpq t :=
  exteriorPower.wedgeTensorEquivOfFinrank_apply hp hq hpq t

@[simp]
theorem toLinearEquiv_isometryEquivWedgeTensor {p q n : ℕ} (hp : Module.finrank (𝓞 K) E = p)
    (hq : Module.finrank (𝓞 K) F = q) (hpq : p + q = n) :
    (h.isometryEquivWedgeTensor h' hp hq hpq).toLinearEquiv =
      exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) E F hp hq hpq :=
  (rfl)

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- *The determinant of an orthogonal sum*: the wedge product is an isometry
$`\det E \otimes \det F \cong \det (E \oplus F)`. -/
def isometryEquivDetProd (E F : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv (E.det.tmul F.det).metric (E.prod F).det.metric :=
  E.metric.isometryEquivWedgeTensor F.metric (rank_def E).symm (rank_def F).symm
    (rank_prod E F).symm

/-- The isometry $`\det E \otimes \det F \cong \det (E \oplus F)` sends $`a \otimes b` to
$`a \land b`. -/
@[simp]
theorem isometryEquivDetProd_apply (E F : HermitianBundle.{u, v} K)
    (t : ⋀[𝓞 K]^E.rank E ⊗[𝓞 K] ⋀[𝓞 K]^F.rank F) :
    E.isometryEquivDetProd F t =
      exteriorPower.wedgeTensor (𝓞 K) E F E.rank F.rank (E.prod F).rank
        (rank_prod E F).symm t :=
  HermitianMetric.isometryEquivWedgeTensor_apply _ _ _ _ _ t

@[simp]
theorem toLinearEquiv_isometryEquivDetProd (E F : HermitianBundle.{u, v} K) :
    (E.isometryEquivDetProd F).toLinearEquiv =
      exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) E F (rank_def E).symm (rank_def F).symm
        (rank_prod E F).symm :=
  (rfl)

end HermitianBundle

end TauCeti
