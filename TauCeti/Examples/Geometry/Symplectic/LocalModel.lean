/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the Marle–Guillemin–Sternberg model with trivial and with full stabilizer

Near the orbit of a point $`p` with stabilizer $`H` and momentum value $`\nu`, a proper Hamiltonian
action of a Lie group $`G` is modelled on $`Y = G \times_H (\mathfrak{m}^* \times V)`, with the
two-form $`\Omega` descended from $`-d\langle f, \theta\rangle + \operatorname{pr}^* \omega_V` on
$`G \times (\mathfrak{m}^* \times V)`, where $`\theta` is the left Maurer–Cartan form and
$`f(a, v) = \nu + a + \mu_V(v)` ({name}`TauCeti.CotangentBundle.balancedProductInducedForm`). This
file checks the two extreme cases of the model.

*Trivial stabilizer, the cotangent bundle.* For $`H` trivial and $`\nu = 0`, the coadjoint
stabilizer is $`K = G`, so $`\mathfrak{m} = \mathfrak{g}`, $`\mathfrak{q} = 0` and $`V = 0`: the
model is $`Y = G \times \mathfrak{g}^*`, with fibre map $`f = \operatorname{id}`, the primitive
$`\lambda = \langle\eta, \theta\rangle` ({name}`TauCeti.CotangentBundle.inducedLiouvilleForm`) and
$`\Omega = -d\lambda`, the canonical form of $`T\cdot G` in the left trivialization
({name}`TauCeti.CotangentBundle.inducedForm_id_zero`). At $`(1, \eta)` the Maurer–Cartan form is the
identity, and on tangent vectors $`(\xi, a)` and $`(\zeta, b)`

$`d\lambda((\xi, a), (\zeta, b)) = a(\zeta) - b(\xi) - \eta([\xi, \zeta])`

({forward}`TauCeti.Examples.LocalModel.eval₂_mextDerivₗ_inducedLiouvilleForm_id_one`), so at
$`(1, 0)` the form $`\Omega = -d\lambda` is $`b(\xi) - a(\zeta)`
({forward}`TauCeti.Examples.LocalModel.eval₂_inducedForm_id_one_zero`), the pairing of
$`\mathfrak{m} = \mathfrak{g}` with $`\mathfrak{m}^*`. Translating the fibre of $`T\cdot G` by a
covector $`\nu`, that is taking the fibre map $`\eta \mapsto \nu + \eta`, adds through the term
$`\langle\nu, \theta\rangle` of the primitive the Kirillov–Kostant–Souriau term
$`\nu([\xi, \zeta])`:

$`\Omega((\xi, a), (\zeta, b)) = b(\xi) - a(\zeta) + \nu([\xi, \zeta])` at $`(1, 0)`

({forward}`TauCeti.Examples.LocalModel.eval₂_inducedForm_const_add_one_zero`, the case $`\eta = 0`
of {forward}`TauCeti.Examples.LocalModel.eval₂_inducedForm_const_add_one`). For $`\nu \ne 0` this
translated cotangent bundle is not the model at the momentum value $`\nu`: there the coadjoint
stabilizer of $`\nu` is $`G_{\nu}`, and the model is $`G \times (\mathfrak{g}_{\nu}^* \times V)`.

*Full stabilizer, the quadratic model.* At a fixed point $`p`, $`H = K = G` and
$`\mathfrak{m} = \mathfrak{q} = 0`. Let $`G` act linearly on a symplectic vector space
$`(V, \omega_V)` by linear symplectomorphisms, with quadratic momentum map
$`\mu_V(v)(\xi) = \frac{1}{2} \omega_V(\xi_V v, v)`
({name}`TauCeti.SymplecticForm.linearActionMomentMap`), and let $`\nu \in \mathfrak{g}^*` be fixed
by the coadjoint action. The model is the balanced product $`Y = G \times_G V` with fibre map
$`v \mapsto \nu + \mu_V(v)` ({name}`TauCeti.CotangentBundle.fixedPointModelMap`), for the subgroup
$`K` of $`G` that is all of $`G`, with any Lie group structure making it act smoothly on $`G`. Then
$`Y = V`: the inclusion $`v \mapsto [1, v]` of the fibre is a diffeomorphism $`V \simeq Y`, with
inverse $`[g, v] \mapsto g \cdot v`
({forward}`TauCeti.Examples.LocalModel.fixedPointModelDiffeomorph`). It carries $`\Omega` to
$`\omega_V`
({forward}`TauCeti.Examples.LocalModel.mpullback_fixedPointModelDiffeomorph_balancedProductInducedForm`)
and the momentum map $`[g, v] \mapsto \operatorname{Ad}^*_g (\nu + \mu_V(v))` of $`Y` to
$`\nu + \mu_V`
({forward}`TauCeti.Examples.LocalModel.balancedProductInducedMomentMap_fixedPointModelDiffeomorph`).
No compactness of $`G` is used; at a fixed point of a proper action the stabilizer $`G` is compact.

For the circle acting on $`V = \mathbb{C}` by $`e^{it}`, with
$`\omega(v, w) = \operatorname{Im}(\operatorname{conj}(v, w))`, the quadratic momentum map on the
generator of $`t \mapsto e^{it}` is $`\mu_V(z) = \frac{1}{2} \omega(i z, z) = -\frac{1}{2} |z|^2`
({forward}`TauCeti.Examples.LocalModel.linearActionMomentMap_circle_complex`), the momentum map of
the circle acting on $`\mathbb{C}`
({name}`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`).

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math. 181
  (1997), 201–229, §2 (the local model $`G \times_H (\mathfrak{m}^* \times V)`, its form and its
  momentum map).
* V. Guillemin, S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

noncomputable section

open Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Examples.LocalModel

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open CotangentBundle

/-! ### Trivial stabilizer: the cotangent bundle $`G \times \mathfrak{g}^*` -/

section Cotangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The fibre map $`\eta \mapsto \nu + \eta`, which translates the fibre of
$`G \times \mathfrak{g}^*` by {lean}`ν`, is smooth. -/
theorem contMDiff_const_add (ν : E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ fun η : E →L[ℝ] ℝ ↦ ν + η :=
  (contDiff_const.add contDiff_id).contMDiff

variable [CompleteSpace E]

/-- The induced form of $`G \times \mathfrak{g}^*` at $`(1, \eta)`, for a fibre map whose derivative
at {lean}`η` is the identity and $`\sigma = 0`. -/
private theorem eval₂_inducedForm_one_of_mvfderiv {f : (E →L[ℝ] ℝ) → E →L[ℝ] ℝ}
    (hf : ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) (η : E →L[ℝ] ℝ)
    (hd : ∀ u : TangentSpace 𝓘(ℝ, E →L[ℝ] ℝ) η, mvfderiv 𝓘(ℝ, E →L[ℝ] ℝ) f η u = u)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ((1 : G), η)) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) hf).eval₂ (1, η) v w =
      (w.2 : E →L[ℝ] ℝ) v.1 - (v.2 : E →L[ℝ] ℝ) w.1 +
        f η (⁅show GroupLieAlgebra I G from v.1, show GroupLieAlgebra I G from w.1⁆ :
          GroupLieAlgebra I G) := by
  -- The tangent space at `(1, η)` is a product only up to unfolding, so we avoid rewriting. For
  -- the same reason the components `v.1` and `w.1` are tangent vectors of `G` at `1`, which are
  -- the elements of `𝔤 = T_1 G` by definition; the statement reads them in `𝔤` by `show`, to take
  -- their bracket.
  refine (eval₂_inducedForm_one hf η v w).trans ?_
  refine (congrArg₂ (· + ·) rfl (SmoothBundleForm.eval₂_zero η v.2 w.2)).trans
    ((add_zero _).trans ?_)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg (· v.1) (hd w.2)) (congrArg (· w.1) (hd v.2)))
    (Module.Dual.kirillovForm_apply _ _ _)

/-- *The translated cotangent bundle.* The induced form on $`G \times \mathfrak{g}^*` for the fibre
map $`\eta \mapsto \nu + \eta` pairs $`(\xi, a)` and $`(\zeta, b)` at $`(1, \eta)` to
$`b(\xi) - a(\zeta) + (\nu + \eta)([\xi, \zeta])`. -/
theorem eval₂_inducedForm_const_add_one (ν η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
        (contMDiff_const_add ν)).eval₂ ((1 : G), η) (ξ, a) (ζ, b) =
      b ξ - a ζ + (ν + η) (⁅ξ, ζ⁆ : GroupLieAlgebra I G) :=
  eval₂_inducedForm_one_of_mvfderiv _ η (fun u ↦ by
    rw [mvfderiv_const_add, mvfderiv_eq_fderiv_apply, fderiv_fun_id]
    exact ContinuousLinearMap.id_apply _) (ξ, a) (ζ, b)

/-- *The KKS term of a translation.* At $`(1, 0)`, the induced form on $`G \times \mathfrak{g}^*`
for the fibre map $`\eta \mapsto \nu + \eta` is $`b(\xi) - a(\zeta) + \nu([\xi, \zeta])`: the term
$`\langle\nu, \theta\rangle` of the primitive contributes $`\nu([\xi, \zeta])`. -/
theorem eval₂_inducedForm_const_add_one_zero (ν : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
        (contMDiff_const_add ν)).eval₂ ((1 : G), (0 : E →L[ℝ] ℝ)) (ξ, a) (ζ, b) =
      b ξ - a ζ + ν (⁅ξ, ζ⁆ : GroupLieAlgebra I G) := by
  rw [eval₂_inducedForm_const_add_one, add_zero]

/-- *The cotangent bundle at the identity.* For the fibre map {name}`id`, the induced form at
$`(1, \eta)` pairs $`(\xi, a)` and $`(\zeta, b)` to $`b(\xi) - a(\zeta) + \eta([\xi, \zeta])`. -/
theorem eval₂_inducedForm_id_one (η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G) (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) contMDiff_id).eval₂
        ((1 : G), η) (ξ, a) (ζ, b) =
      b ξ - a ζ + η (⁅ξ, ζ⁆ : GroupLieAlgebra I G) :=
  eval₂_inducedForm_one_of_mvfderiv _ η (fun u ↦ by
    rw [mvfderiv_eq_fderiv_apply, fderiv_id]
    exact ContinuousLinearMap.id_apply _) (ξ, a) (ζ, b)

/-- *The differential of the primitive $`\lambda = \langle\eta, \theta\rangle`.* At $`(1, \eta)` it
pairs $`(\xi, a)` and $`(\zeta, b)` to $`a(\zeta) - b(\xi) - \eta([\xi, \zeta])`: with $`\sigma = 0`
the induced form is $`-d\lambda`. -/
theorem eval₂_mextDerivₗ_inducedLiouvilleForm_id_one (η : E →L[ℝ] ℝ) (ξ ζ : GroupLieAlgebra I G)
    (a b : E →L[ℝ] ℝ) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (inducedLiouvilleForm I G contMDiff_id)).eval₂
        ((1 : G), η) (ξ, a) (ζ, b) =
      a ζ - b ξ - η (⁅ξ, ζ⁆ : GroupLieAlgebra I G) := by
  have h := eval₂_inducedForm_id_one (I := I) (G := G) η ξ ζ a b
  rw [inducedForm_def, map_zero, add_zero] at h
  have hneg := SmoothBundleForm.eval₂_neg
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (inducedLiouvilleForm I G contMDiff_id))
    ((1 : G), η) (ξ, a) (ζ, b)
  linear_combination hneg - h

/-- *The cotangent bundle at the base point.* At $`(1, 0)`, the form $`\Omega = -d\lambda` of the
model $`G \times \mathfrak{g}^*` with trivial stabilizer and $`\nu = 0` is $`b(\xi) - a(\zeta)`, the
pairing of $`\mathfrak{g}` with $`\mathfrak{g}^*`. -/
theorem eval₂_inducedForm_id_one_zero (ξ ζ : GroupLieAlgebra I G) (a b : E →L[ℝ] ℝ) :
    (inducedForm I G (0 : SmoothTwoForm 𝓘(ℝ, E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) contMDiff_id).eval₂
        ((1 : G), (0 : E →L[ℝ] ℝ)) (ξ, a) (ζ, b) =
      b ξ - a ζ := by
  rw [eval₂_inducedForm_id_one]
  exact add_zero _

end Cotangent

/-! ### Full stabilizer: the quadratic model $`G \times_G V` -/

section FixedPoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ}
  {hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fixedPointModelMap I G ωV ν)}
  {hfK : ∀ (k : K) (v : V), fixedPointModelMap I G ωV ν (k • v) =
    fixedPointModelMap I G ωV ν v ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun v : V ↦ k • v)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) ωV.constSmooth = ωV.constSmooth}
  {hμ : ωV.constSmooth.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, V) V)
    fun v ↦ (fixedPointModelMap I G ωV ν v : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

variable (K F) in
/-- *The quadratic model is the slice.* When {lean}`K` is all of {lean}`G`, the inclusion
$`v \mapsto [1, v]` of the fibre is a diffeomorphism $`V \simeq G \times_K V`, with inverse
$`[g, v] \mapsto g \cdot v`. -/
def fixedPointModelDiffeomorph (hK : ∀ g : G, g ∈ K) :
    letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))⟯
      BalancedProduct K K.RightTranslation V :=
  letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  (BalancedProduct.liftDiffeomorphRightTranslationOfForallMem K V I 𝓘(ℝ, V) F hK
    (Diffeomorph.refl 𝓘(ℝ, V) V ∞) fun _ _ ↦ rfl).symm

omit [SMulCommClass G ℝ V] in
/-- The diffeomorphism {name}`TauCeti.Examples.LocalModel.fixedPointModelDiffeomorph` is the
inclusion $`v \mapsto [1, v]` of the fibre. -/
@[simp]
theorem fixedPointModelDiffeomorph_apply (hK : ∀ g : G, g ∈ K) (v : V) :
    fixedPointModelDiffeomorph (I := I) K F hK v =
      BalancedProduct.mk K (K.toRightTranslation 1) v :=
  BalancedProduct.liftDiffeomorphRightTranslationOfForallMem_symm_apply (I := I) (F := F) hK _ _ v

/-- *The quadratic model carries the slice form.* The diffeomorphism $`V \simeq G \times_G V`,
$`v \mapsto [1, v]`, pulls the form $`\Omega` of the model back to $`\omega_V`. -/
theorem mpullback_fixedPointModelDiffeomorph_balancedProductInducedForm (hK : ∀ g : G, g ∈ K) :
    letI := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := V) (I := I)
      (IZ := 𝓘(ℝ, V)) (F := F)
    SmoothForm.mpullback (fixedPointModelDiffeomorph (I := I) K F hK)
        (fixedPointModelDiffeomorph (I := I) K F hK).contMDiff
        (balancedProductInducedForm I G ωV.constSmooth hf hfK hσK hμ) =
      ωV.constSmooth := by
  let _ := BalancedProduct.rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  convert mpullback_mk_one_balancedProductInducedForm (hf := hf) (hfK := hfK) (hσK := hσK)
    (hμ := hμ) using 3
  exact funext (fixedPointModelDiffeomorph_apply (I := I) (F := F) (V := V) hK)

/-- *The quadratic model has the momentum map $`\nu + \mu_V`.* Along the diffeomorphism
$`V \simeq G \times_G V`, the momentum map $`[g, v] \mapsto \operatorname{Ad}^*_g (\nu + \mu_V(v))`
of the model is $`\nu + \mu_V`. -/
theorem balancedProductInducedMomentMap_fixedPointModelDiffeomorph (hK : ∀ g : G, g ∈ K)
    (v : V) (ξ : E) :
    balancedProductInducedMomentMap G hfK (fixedPointModelDiffeomorph (I := I) K F hK v) ξ =
      ν ξ + SymplecticForm.linearActionMomentMap I G ωV v ξ := by
  rw [fixedPointModelDiffeomorph_apply, balancedProductInducedMomentMap_mk_one]
  exact fixedPointModelMap_apply ωV ν v ξ

end FixedPoint

/-! ### The circle acting on $`\mathbb{C}` -/

open Complex in
/-- *The quadratic model of the circle acting on $`\mathbb{C}`.* On the generator {lean}`ξ` of
$`t \mapsto e^{it}`, the quadratic momentum map of the circle acting on
$`(\mathbb{C}, \operatorname{Im}(\operatorname{conj}(v, w)))` is
$`\mu_V(z)(\xi) = \frac{1}{2} \omega(i z, z) = -\frac{1}{2} |z|^2`. -/
theorem linearActionMomentMap_circle_complex (z : ℂ) {ξ : GroupLieAlgebra (𝓡 1) Circle}
    (hξ : mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) 1 ξ = I) :
    (imInnerSymplecticForm ℂ).linearActionMomentMap (𝓡 1) Circle z ξ =
        imInnerSymplecticForm ℂ (I * z) z / 2 ∧
      (imInnerSymplecticForm ℂ).linearActionMomentMap (𝓡 1) Circle z ξ = -(‖z‖ ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_circle_apply, hξ,
      smul_eq_mul]
  · simp [imInnerSymplecticForm_linearActionMomentMap_circle, imCircleLieAlgebra_apply, hξ]

end TauCeti.Examples.LocalModel
