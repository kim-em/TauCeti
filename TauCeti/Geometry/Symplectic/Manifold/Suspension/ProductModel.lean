/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass
import TauCeti.Geometry.Manifold.Degree.Homological
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical class of a symplectic suspension on its topological product model

Let $`\varphi` be an orientation-preserving diffeomorphism of a closed connected oriented surface
$`M` of genus $`g`, with $`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})`, so that its mapping
torus $`Y_{\varphi}` has $`b_1(Y_{\varphi}) = 1`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` carry a block almost complex structure
$`J`. Its canonical class $`\kappa = -c_1(T X_{\varphi}, J)`
({name}`TauCeti.SmoothMappingTorus.suspensionCanonicalClass`) lives on the smooth mapping torus
$`\operatorname{SmoothMappingTorus}(\varphi)`, while the intersection form of $`X_{\varphi}`, its
hyperbolic pair, its basis $`([ds], [dt])` of $`H^1` and its Seiberg–Witten wall class are computed
on the topological product $`(\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}` of the circle with
the topological mapping torus of $`\varphi^{-1}`
({module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass`,
{module}`TauCeti.AlgebraicTopology.Singular.MappingTorus.CircleProduct`). There the canonical class
only enters through the hypothesis $`\kappa = (2g - 2) v` modulo torsion. This file transports
$`\kappa` to the topological model and discharges that hypothesis.

The two models are homeomorphic through $`id \times h^{-1}`, where the homeomorphism
$`h : Y_{\varphi} \simeq_{t} T_{\varphi^{-1}}` is
{name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`
({forward}`TauCeti.SmoothMappingTorus.addCircleProdIso`). Under $`h` the fibre inclusion of
$`Y_{\varphi}` is the fibre inclusion of $`T_{\varphi^{-1}}`
({name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus_comp_fiberInclusion`), so a class
$`v \in H^2(T_{\varphi^{-1}}; \mathbb{Z})` pairing to one with the fibre class pulls back along $`h`
to a class of $`H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre class. For that class
the canonical class is $`(2g - 2) \operatorname{pr}_2^* (h^* v)` modulo torsion
({name}`TauCeti.SmoothMappingTorus.isOfFinAddOrder_suspensionCanonicalClass_sub_smul`), and pulling
back along $`id \times h^{-1}` turns $`\operatorname{pr}_2^* (h^* v)` into
$`\operatorname{pr}_2^* v`. So, on the topological model,

$`\kappa = (2g - 2) \operatorname{pr}_2^* v` modulo torsion

({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul)}`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`).

Take the cup pairing against a fundamental class $`[\mathbb{R} / \mathbb{Z}] \times y` for which
$`\langle v \smile [dt], y \rangle = 1`, and put $`t = [ds] \smile [dt]`. Then
$`\operatorname{pr}_2^* v` and $`t` form a hyperbolic pair spanning
$`H^2((\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}; \mathbb{Z})` modulo torsion. For
$`y = \pm[T_{\varphi^{-1}}]`, with the sign of
{name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.FundamentalClass")}`TauCeti.MappingTorus.exists_singularCupPairing_map_intFundamentalClass_baseClass_eq`,
the condition on $`y` follows from the pairing of $`v` with the fibre. The label arithmetic of
{module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber` then holds for the actual
canonical class of the suspension:

* every label $`e` is $`a \operatorname{pr}_2^* v + c t` modulo torsion for some integers $`a` and
  $`c`
  ({forward}`TauCeti.SmoothMappingTorus.exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`),
  and its dimension is $`d(e) = e \cdot e - \kappa \cdot e = 2c(a + 1 - g)`
  ({forward}`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`);
* the determinant class $`l = 2e - \kappa` is characteristic
  ({forward}`TauCeti.SmoothMappingTorus.isCharacteristic_two_smul_sub_suspensionCanonicalClass`),
  and the wall class of $`e` is $`q \nu_s \nu_t` with $`q = a + 1 - g`
  ({name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det)}`halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det`);
* if $`c \ne 0` and $`d(e) \ge 0`, then $`l \cdot z` has the sign of $`c` for every real class $`z`
  with $`z \cdot z > 0` and $`z \cdot t > 0` ({name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos)}`sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos`):
  the unperturbed equations of a nonpullback label of nonnegative dimension lie in one chamber, the
  same for every metric whose self-dual class lies on the side of $`t`.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.addCircleProdIso`: the homeomorphism
  $`(\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}} \cong (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`
  of the topological product model with the suspension.

## Main results

* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul)}`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`:
  on the topological model, $`\kappa = (2g - 2) \operatorname{pr}_2^* v` modulo torsion.
* {forward}`TauCeti.SmoothMappingTorus.exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`:
  every label has coordinates $`(a, c)` in the hyperbolic pair, and $`d(e) = 2c(a + 1 - g)`.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det)}`halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det`:
  the wall class of the label $`e = a v + c t` is $`(a + 1 - g) \nu_s \nu_t`.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos)}`sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos`:
  for $`c \ne 0` and $`d(e) \ge 0`, the sign of $`l \cdot z` is the sign of $`c` on the half of the
  positive cone where $`z \cdot t > 0`.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
-/

public noncomputable section

open Bundle CategoryTheory MonoidalCategory HomologicalComplex Module
open scoped TensorProduct Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Manifold.Orientation

section Homeomorph

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)

/-- The homeomorphism
$`id \times h^{-1} : (\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}} \cong (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`
from the product of the circle with the topological mapping torus of $`\varphi^{-1}` to the
symplectic suspension of {lean}`φ`, where the homeomorphism
$`h : Y_{\varphi} \simeq_{t} T_{\varphi^{-1}}` is
{name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. -/
def addCircleProdIso :
    TopCat.of (AddCircle (1 : ℝ)) ⊗ TopCat.of (MappingTorus φ.toHomeomorph.symm) ≅
      TopCat.of (UnitAddCircle × SmoothMappingTorus φ) :=
  TopCat.isoOfHomeo ((Homeomorph.refl _).prodCongr (homeomorphMappingTorus φ).symm)

@[simp]
theorem addCircleProdIso_hom_apply (x : AddCircle (1 : ℝ) × MappingTorus φ.toHomeomorph.symm) :
    (addCircleProdIso φ).hom x = (x.1, (homeomorphMappingTorus φ).symm x.2) :=
  (rfl)

@[simp]
theorem addCircleProdIso_inv_apply (x : UnitAddCircle × SmoothMappingTorus φ) :
    (addCircleProdIso φ).inv x = (x.1, homeomorphMappingTorus φ x.2) :=
  (rfl)

/-- Followed by the projection to $`Y_{\varphi}` and the homeomorphism
$`h \colon Y_{\varphi} \to T_{\varphi^{-1}}` ({name}`homeomorphMappingTorus`), the map
$`id \times h^{-1}` is the projection to $`T_{\varphi^{-1}}`. -/
theorem addCircleProdIso_hom_comp_snd :
    (addCircleProdIso φ).hom ≫ TopCat.ofHom (ContinuousMap.snd :
        C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) ≫
      TopCat.ofHom (homeomorphMappingTorus φ).toContinuousMap =
      CartesianMonoidalCategory.snd _ _ := by
  ext x
  exact (homeomorphMappingTorus φ).apply_symm_apply x.2

end Homeomorph

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) p.2)}
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace 𝓘(ℝ, E) p.2),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 (K p v) =
      K (p.1 + (0, 1), φ.symm p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 v))
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)]
  [CompactSpace M]
  [Module.Free ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  [Module.Finite ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
  (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
  (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
    (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
  {v : (TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2}
  (hv : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
    (MappingTorus.incl φ.toHomeomorph.symm) v = 1)
  {g : ℤ} (hg : (haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M) = 2 - 2 * g)

include hφ hKo hdet hv hg in
/-- *The canonical class of a symplectic suspension on its topological product model.* Let {lean}`φ`
be an orientation-preserving diffeomorphism of a closed connected oriented surface {lean}`M` of
genus {lean}`g`, with $`\det(1 - \varphi_*) \ne 0` on $`H_1(M; \mathbb{Z})`, and let every $`K_p`
induce the orientation of {lean}`M`. Pulled back along
$`id \times h^{-1} : (\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}} \cong (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`,
the canonical class of the suspension is $`\kappa = (2g - 2) \operatorname{pr}_2^* v` modulo
torsion, for every $`v \in H^2(T_{\varphi^{-1}}; \mathbb{Z})` pairing to one with the fibre class.
-/
theorem isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul
    [ConnectedSpace M] :
    IsOfFinAddOrder (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G) - (2 * g - 2) •
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
        (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v) := by
  -- Pulled back along `h`, the class `v` pairs to one with the fibre class of `Y_φ`.
  set w := TopCat.singularCohomologyMap (TopCat.ofHom (homeomorphMappingTorus φ).toContinuousMap)
    2 v
  have hw : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
      (fiberInclusion φ) w = 1 := by
    rw [← HomologicalOrientation.evalFundamentalClass_comp]
    exact (congrArg (fun f ↦ (o.toHomologicalOrientation hE).evalFundamentalClass hE
      (ModuleCat.of ℤ ℤ) f v) (homeomorphMappingTorus_comp_fiberInclusion (φ := φ))).trans hv
  -- On `X_φ`, `κ - (2g - 2) pr₂^* w` has finite order; pull it back along `id × h⁻¹`.
  have h := (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2).hom.toAddMonoidHom
    |>.isOfFinAddOrder (isOfFinAddOrder_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hw hg)
  rwa [LinearMap.toAddMonoidHom_coe, map_sub, map_zsmul, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, Category.assoc, addCircleProdIso_hom_comp_snd] at h

section Labels

/- Pullbacks of integral classes are taken in integral cohomology, which carries the `ℤ`-linear
structure `CategoryTheory.Linear.preadditiveIntLinear`. -/
attribute [local instance 1200] Linear.preadditiveIntLinear

variable [PathConnectedSpace M]
  {N E₄ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] [ChartedSpace E₄ N]
  (o₄ : HomologicalOrientation N E₄ 4) (hn : Module.finrank ℝ E₄ = 4)
  (f : C(N, ((TopCat.of (AddCircle (1 : ℝ)) ⊗ TopCat.of (MappingTorus φ.toHomeomorph.symm) :
    TopCat.{0}) : Type)))
  {y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
    (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of (MappingTorus φ.toHomeomorph.symm))}
  (hf : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj
      (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom f)).hom (o₄.intFundamentalClass hn) =
    TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle (1 : ℝ)))
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) 1 3 4 rfl (AddCircle.fundamentalClass 1) y)
  (hY : (TopCat.of (MappingTorus φ.toHomeomorph.symm)).singularCupPairing ℤ (p := 2) (q := 1)
    (n := 3) rfl y ((TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomologyEquiv 2 v)
    (MappingTorus.baseClass φ.toHomeomorph.symm) = 1)

include hφ hKo hdet hv hg hf hY in
/-- *The dimension of a label of a symplectic suspension.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus`.
{name}`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`, let the cup pairing
of $`(\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}` be taken against
$`[\mathbb{R} / \mathbb{Z}] \times y` with $`\langle v \smile [dt], y \rangle = 1`, and let
$`t = [ds] \smile [dt]`. If the label {lean}`e` is $`a \operatorname{pr}_2^* v + c t` modulo
torsion, its dimension $`d(e) = e \cdot e - \kappa \cdot e`, for the canonical class $`\kappa` of
the suspension, is $`2c(a + 1 - g)`. -/
theorem cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1)))) :
    o₄.cupPairing hn f 2 rfl e e -
        o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
          (suspensionCanonicalClass hK hs ht G)) e =
      2 * c * (a + 1 - g) := by
  have hdet' := MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet
  have hvt := (cupPairing_snd_integralCup_integralBasisAddCircleProd _ 1 y o₄ hn f hf hdet' v).trans
    hY
  exact apply_self_sub_apply_canonical_eq (cupPairing_snd_snd_addCircleProd _ 1 y o₄ hn f hf v v)
    (cupPairing_integralCup_integralBasisAddCircleProd_self _ 1 y o₄ hn f hf hdet') hvt
    (((o₄.isSymm_cupPairing hn f even_two rfl).eq _ _).trans hvt) he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf in
/-- *The determinant class of a label of a symplectic suspension is characteristic.* Under the
hypotheses of {name}`TauCeti.SmoothMappingTorus`.
{name}`isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul`, for the cup pairing
of $`(\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}` against
$`[\mathbb{R} / \mathbb{Z}] \times y` and every label {lean}`e`, the class $`l = 2e - \kappa` is
characteristic, for the canonical class $`\kappa` of the suspension. -/
theorem isCharacteristic_two_smul_sub_suspensionCanonicalClass
    (e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2) :
    (o₄.cupPairing hn f 2 rfl).IsCharacteristic ((2 : ℤ) • e -
      TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G)) :=
  isCharacteristic_two_smul_sub (o₄.even_cupPairing_self_addCircleProd hn f y hf)
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf hY in
/-- *The wall class of a label of a symplectic suspension is $`q \nu_s \nu_t`.* Under the hypotheses
of {name}`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`, if
the label {lean}`e` is $`a \operatorname{pr}_2^* v + c t` modulo torsion, the half insertion form of
$`l = 2e - \kappa`, for the canonical class $`\kappa` of the suspension, is $`q = a + 1 - g` times
the determinant form of the basis $`([ds], [dt])` of
$`H^1((\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}; \mathbb{Z})`. -/
theorem halfCupInsertionForm_two_smul_sub_suspensionCanonicalClass_eq_smul_det
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1)))) :
    o₄.halfCupInsertionForm hn f rfl _
        (isCharacteristic_two_smul_sub_suspensionCanonicalClass hK hs ht G hφ hE hKo hdet hv hg o₄
          hn f hf e) =
      (a + 1 - g) • (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
        (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet)).det :=
  halfCupInsertionForm_two_smul_sub_addCircleProd_eq_smul_det _ 1 y o₄ hn f hf _ hY he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg)

include hφ hKo hdet hv hg hf hY in
/-- *Every label of a symplectic suspension has coordinates, and its dimension.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`, every
class $`e \in H^2((\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}; \mathbb{Z})` is
$`a \operatorname{pr}_2^* v + c t` modulo torsion for some integers $`a` and $`c`, and then
$`d(e) = e \cdot e - \kappa \cdot e = 2c(a + 1 - g)` for the canonical class $`\kappa` of the
suspension. -/
theorem exists_cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq
    (e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2) :
    ∃ a c : ℤ, IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))) ∧
      o₄.cupPairing hn f 2 rfl e e -
          o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
            (suspensionCanonicalClass hK hs ht G)) e =
        2 * c * (a + 1 - g) := by
  -- The monodromy `φ⁻¹` of `T_(φ⁻¹)` preserves the fundamental class of `M`.
  have hψ := φ.mapFundamentalClass_symm_toHomologicalOrientation hE hE o o (by simp) hφ
  obtain ⟨a, c, he⟩ :=
    MappingTorus.exists_isOfFinAddOrder_sub_smul_add_smul_integralCup_integralBasisAddCircleProd
      φ.toHomeomorph.symm (o.toHomologicalOrientation hE) hE hψ
      (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) hv e
  exact ⟨a, c, he, cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq hK hs ht G hφ hE hKo
    hdet hv hg o₄ hn f hf hY he⟩

include hφ hKo hdet hv hg hf hY in
/-- *The chamber of a nonpullback label of a symplectic suspension.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.cupPairing_self_sub_cupPairing_suspensionCanonicalClass_eq`, let
the label {lean}`e` be $`a \operatorname{pr}_2^* v + c t` modulo torsion with $`c \ne 0` and
$`d(e) = e \cdot e - \kappa \cdot e \ge 0`, for the canonical class $`\kappa` of the suspension.
Then $`l = 2e - \kappa` pairs with the sign of {lean}`c` with every class {lean}`z` of
$`\Bbbk \otimes_{\mathbb{Z}} H^2((\mathbb{R} / \mathbb{Z}) \times T_{\varphi^{-1}}; \mathbb{Z})`
with $`z \cdot z > 0` and $`z \cdot t > 0`.

For $`\mathbb{k} = \mathbb{R}` and {lean}`z` the class of a self-dual harmonic form of a metric,
normalized so that $`z \cdot t > 0`, this says that the unperturbed equations of {lean}`e` lie in
the chamber where the wall coordinate has the sign of $`-c`. -/
theorem sign_baseChange_tmul_two_smul_sub_suspensionCanonicalClass_apply_of_pos
    {e : (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2} {a c : ℤ}
    (he : IsOfFinAddOrder (e - (a • TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle (1 : ℝ)))
          (TopCat.of (MappingTorus φ.toHomeomorph.symm))) 2 v +
      c • (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))))
    (hc : c ≠ 0)
    (hd : 0 ≤ o₄.cupPairing hn f 2 rfl e e -
      o₄.cupPairing hn f 2 rfl (TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G)) e)
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {z : 𝕜 ⊗[ℤ] (TopCat.of (AddCircle (1 : ℝ)) ⊗
      TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCohomology 2}
    (hz : 0 < (o₄.cupPairing hn f 2 rfl).baseChange 𝕜 z z)
    (hzt : 0 < (o₄.cupPairing hn f 2 rfl).baseChange 𝕜 z ((1 : 𝕜) ⊗ₜ
      (TopCat.of (AddCircle (1 : ℝ)) ⊗
          TopCat.of (MappingTorus φ.toHomeomorph.symm)).integralCup 1 1 2 rfl
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 0)
        (MappingTorus.integralBasisAddCircleProd φ.toHomeomorph.symm 1
          (MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero hdet) 1))) :
    SignType.sign ((o₄.cupPairing hn f 2 rfl).baseChange 𝕜 ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e -
      TopCat.singularCohomologyMap (addCircleProdIso φ).hom 2
        (suspensionCanonicalClass hK hs ht G))) z) = SignType.sign c := by
  -- The monodromy `φ⁻¹` of `T_(φ⁻¹)` preserves the fundamental class of `M`.
  have hψ := φ.mapFundamentalClass_symm_toHomologicalOrientation hE hE o o (by simp) hφ
  exact sign_baseChange_tmul_two_smul_sub_addCircleProd_apply_of_pos _ 1 y o₄ hn f hf _
    (o.toHomologicalOrientation hE) hE hψ hv hY he
    (isOfFinAddOrder_singularCohomologyMap_suspensionCanonicalClass_sub_smul hK hs ht G hφ hE hKo
      hdet hv hg) hc hd hz hzt

end Labels

end TauCeti.SmoothMappingTorus
