/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Dual
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers and determinants of duals of hermitian vector bundles

For a hermitian vector bundle {forward_lean}`Ē` over $`\operatorname{Spec} O_K`, the $`n`-th
exterior power of the dual is the dual of the $`n`-th exterior power, isometrically:
$`\Lambda^n(\bar{E}^\vee) \cong (\Lambda^n \bar{E})^\vee`. In top degree this is
$`\det(\bar{E}^\vee) \cong (\det \bar{E})^\vee`.

The underlying linear equivalence is {name}`exteriorPower.pairingDualEquiv`,
$`\varphi_1 \land \cdots \land \varphi_n \mapsto (x_1 \land \cdots \land x_n \mapsto \det(\varphi_j(x_i)))`.
The metric statement reduces to the Riesz vectors: the Riesz vector, for $`\bigwedge^n h`, of
$`1 \otimes (\varphi_1 \land \cdots \land \varphi_n)` is the wedge $`u_1 \land \cdots \land u_n` of
the Riesz vectors $`u_i` of the $`1 \otimes \varphi_i`
({forward}`TauCeti.HermitianMetric.exteriorPower_dualVector_one_tmul`), because both pair with
$`1 \otimes (x_1 \land \cdots \land x_n)` to $`\det(\sigma(\varphi_i(x_j)))`. Both dual forms are
then Gram determinants of the same Riesz vectors.

## Main definitions

* {forward}`TauCeti.HermitianMetric.isometryEquivExteriorPowerDual`: the isometry
  $`\bigwedge^n(E^\vee) \cong (\bigwedge^n E)^\vee`.
* {forward}`TauCeti.HermitianBundle.isometryEquivDetDual`: the isometry
  $`\det(\bar{E}^\vee) \cong (\det \bar{E})^\vee`.

## Main results

* {forward}`TauCeti.HermitianMetric.exteriorPower_dualVector_one_tmul`: the Riesz vector of a
  decomposable element of $`\bigwedge^n(E^\vee)` is the wedge of the Riesz vectors of its factors.

## References

* J.-B. Bost, _Périodes et isogénies des variétés abéliennes sur les corps de nombres_,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
-/

public noncomputable section

open scoped TensorProduct

open NumberField NumberField.ComplexEmbedding

namespace TauCeti

namespace HermitianMetric

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  [Module.Finite (𝓞 K) E] [Module.Projective (𝓞 K) E] (h : HermitianMetric K E)

/-- The Riesz vector, for the exterior power metric $`\bigwedge^n h`, of
$`1 \otimes (\varphi_1 \land \cdots \land \varphi_n)` (viewed in $`(\bigwedge^n E)^\vee` through
{name}`exteriorPower.pairingDualEquiv`) is the wedge of the Riesz vectors of the
$`1 \otimes \varphi_i`, transported to the complex fibre of $`\bigwedge^n E` by
{name}`Codomain.exteriorPowerEquiv`. -/
theorem exteriorPower_dualVector_one_tmul (σ : K →+* ℂ) {n : ℕ}
    (φ : Fin n → Module.Dual (𝓞 K) E) :
    (h.exteriorPower n).dualVector σ
        (1 ⊗ₜ exteriorPower.pairingDualEquiv (𝓞 K) E n (exteriorPower.ιMulti (𝓞 K) n φ)) =
      (Codomain.exteriorPowerEquiv σ E n).symm
        (exteriorPower.ιMulti ℂ n fun i ↦ h.dualVector σ (1 ⊗ₜ φ i)) := by
  rw [dualVector_eq_iff]
  have hspan : Submodule.span ℂ (Set.range fun x : Fin n → E ↦
      (1 : Codomain σ) ⊗ₜ[𝓞 K] exteriorPower.ιMulti (𝓞 K) n x) = ⊤ :=
    -- `Codomain σ` and `ℂ` act on the fibre by the same scalar action.
    span_one_tmul_eq_top (A := Codomain σ) (exteriorPower.ιMulti_span (𝓞 K) n E)
  refine LinearMap.ext_on_range hspan fun x ↦ ?_
  have hx : (1 : Codomain σ) ⊗ₜ[𝓞 K] exteriorPower.ιMulti (𝓞 K) n x =
      (Codomain.exteriorPowerEquiv σ E n).symm
        (exteriorPower.ιMulti ℂ n fun j ↦ (1 : Codomain σ) ⊗ₜ[𝓞 K] x j) := by
    rw [LinearEquiv.eq_symm_apply, Codomain.exteriorPowerEquiv_tmul_ιMulti, map_one, one_smul]
  have hdet := RingHom.map_det (σ.comp (algebraMap (𝓞 K) K)) (Matrix.of fun i j ↦ φ j (x i))
  rw [hx, exteriorPower_form_exteriorPowerEquiv_symm_ιMulti, ← hx, dualPairing_tmul_tmul,
    exteriorPower.pairingDualEquiv_ιMulti_ιMulti, ← Matrix.det_transpose]
  simp only [form_dualVector, dualPairing_tmul_tmul, map_one, one_mul, RingHom.comp_apply] at hdet ⊢
  rw [hdet]
  -- The remaining goal equates the determinants of `(of fun i j ↦ σ (φ i (x j)))ᵀ` and of
  -- `(σ.comp (algebraMap (𝓞 K) K)).mapMatrix (of fun i j ↦ φ j (x i))`; both matrices have
  -- `(i, j)` entry `σ (φ j (x i))` by definition, so `congr 1` closes it by `rfl`.
  congr 1

/-- *$`\bigwedge^n(E^\vee) \cong (\bigwedge^n E)^\vee` isometrically*: the pairing
{name}`exteriorPower.pairingDualEquiv`,
$`\varphi_1 \land \cdots \land \varphi_n \mapsto (x_1 \land \cdots \land x_n \mapsto \det(\varphi_j(x_i)))`,
is an isometry from the exterior power of the dual metric to the dual of the exterior power metric.
-/
def isometryEquivExteriorPowerDual (n : ℕ) :
    IsometryEquiv (h.dual.exteriorPower n) (h.exteriorPower n).dual where
  toLinearEquiv := exteriorPower.pairingDualEquiv (𝓞 K) E n
  form_tmul σ := form_tmul_map_eq_of_ιMulti _ σ fun φ ψ ↦ by
    rw [LinearEquiv.coe_toLinearMap, dual_form_apply, exteriorPower_dualVector_one_tmul,
      exteriorPower_dualVector_one_tmul, exteriorPower_form_exteriorPowerEquiv_symm_ιMulti,
      exteriorPower_form_tmul_ιMulti, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, dual_form_apply]

/-- The underlying linear equivalence of $`\bigwedge^n(E^\vee) \cong (\bigwedge^n E)^\vee` is
{name}`exteriorPower.pairingDualEquiv`. -/
@[simp]
theorem toLinearEquiv_isometryEquivExteriorPowerDual (n : ℕ) :
    (h.isometryEquivExteriorPowerDual n).toLinearEquiv =
      exteriorPower.pairingDualEquiv (𝓞 K) E n :=
  (rfl)

/-- The isometry $`\bigwedge^n(E^\vee) \cong (\bigwedge^n E)^\vee` is
{name}`exteriorPower.pairingDualEquiv`. -/
@[simp]
theorem isometryEquivExteriorPowerDual_apply (n : ℕ)
    (t : ⋀[𝓞 K]^n (Module.Dual (𝓞 K) E)) :
    h.isometryEquivExteriorPowerDual n t = exteriorPower.pairingDualEquiv (𝓞 K) E n t :=
  (rfl)

/-- The isometry $`\bigwedge^n(E^\vee) \cong (\bigwedge^n E)^\vee` sends
$`\varphi_1 \land \cdots \land \varphi_n` to
$`x_1 \land \cdots \land x_n \mapsto \det(\varphi_j(x_i))`. -/
theorem isometryEquivExteriorPowerDual_ιMulti_ιMulti {n : ℕ} (φ : Fin n → Module.Dual (𝓞 K) E)
    (x : Fin n → E) :
    h.isometryEquivExteriorPowerDual n (exteriorPower.ιMulti (𝓞 K) n φ)
        (exteriorPower.ιMulti (𝓞 K) n x) =
      (Matrix.of fun i j ↦ φ j (x i)).det :=
  exteriorPower.pairingDualEquiv_ιMulti_ιMulti φ x

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- *$`\Lambda^n(\bar{E}^\vee) \cong (\Lambda^n \bar{E})^\vee` isometrically*, by
{name}`exteriorPower.pairingDualEquiv`. -/
def isometryEquivExteriorPowerDual (Ē : HermitianBundle.{u, v} K) (n : ℕ) :
    HermitianMetric.IsometryEquiv (Ē.dual.exteriorPower n).metric
      (Ē.exteriorPower n).dual.metric :=
  Ē.metric.isometryEquivExteriorPowerDual n

/-- The underlying linear equivalence of $`\Lambda^n(\bar{E}^\vee) \cong (\Lambda^n \bar{E})^\vee`
is {name}`exteriorPower.pairingDualEquiv`. -/
@[simp]
theorem toLinearEquiv_isometryEquivExteriorPowerDual (Ē : HermitianBundle.{u, v} K) (n : ℕ) :
    (Ē.isometryEquivExteriorPowerDual n).toLinearEquiv =
      exteriorPower.pairingDualEquiv (𝓞 K) Ē n :=
  (rfl)

/-- The isometry $`\Lambda^n(\bar{E}^\vee) \cong (\Lambda^n \bar{E})^\vee` is
{name}`exteriorPower.pairingDualEquiv`. -/
@[simp]
theorem isometryEquivExteriorPowerDual_apply (Ē : HermitianBundle.{u, v} K) (n : ℕ)
    (t : ⋀[𝓞 K]^n (Module.Dual (𝓞 K) Ē)) :
    Ē.isometryEquivExteriorPowerDual n t = exteriorPower.pairingDualEquiv (𝓞 K) Ē n t :=
  (rfl)

/-- *$`\det(\bar{E}^\vee) \cong (\det \bar{E})^\vee` isometrically*: the identification of
$`\bigwedge^{\operatorname{rank} \bar{E}^\vee}` with $`\bigwedge^{\operatorname{rank} \bar{E}}`
({name}`rank_dual`) followed by {name}`exteriorPower.pairingDualEquiv` in top degree. -/
def isometryEquivDetDual (Ē : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv Ē.dual.det.metric Ē.det.dual.metric :=
  (Ē.metric.dual.isometryEquivExteriorPowerOfEq Ē.rank_dual).trans
    (Ē.metric.isometryEquivExteriorPowerDual Ē.rank)

/-- The underlying linear equivalence of $`\det(\bar{E}^\vee) \cong (\det \bar{E})^\vee` renumbers
the factors by {lean}`Ē.dual.rank = Ē.rank` and then applies {name}`exteriorPower.pairingDualEquiv`,
which sends $`\varphi_1 \land \cdots \land \varphi_r` to
$`x_1 \land \cdots \land x_r \mapsto \det(\varphi_j(x_i))`. -/
@[simp]
theorem toLinearEquiv_isometryEquivDetDual (Ē : HermitianBundle.{u, v} K) :
    Ē.isometryEquivDetDual.toLinearEquiv =
      (LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 K]^· (Module.Dual (𝓞 K) Ē)) Ē.rank_dual)).trans
        (exteriorPower.pairingDualEquiv (𝓞 K) Ē Ē.rank) := by
  refine (HermitianMetric.IsometryEquiv.toLinearEquiv_trans
    (h'' := (Ē.metric.exteriorPower Ē.rank).dual) _ _).trans ?_
  rw [HermitianMetric.toLinearEquiv_isometryEquivExteriorPowerOfEq,
    HermitianMetric.toLinearEquiv_isometryEquivExteriorPowerDual]
  -- The two sides differ only in their `AddCommGroup`/`Module` instance arguments: the left
  -- uses the instances stored in the bundles `Ē.dual.det` and `Ē.det.dual`, the right the
  -- exterior-power and `Module.Dual` instances these bundle fields are defined to be.
  rfl

/-- The isometry $`\det(\bar{E}^\vee) \cong (\det \bar{E})^\vee` renumbers the factors by
{lean}`Ē.dual.rank = Ē.rank` and then applies {name}`exteriorPower.pairingDualEquiv`. -/
@[simp]
theorem isometryEquivDetDual_apply (Ē : HermitianBundle.{u, v} K)
    (t : ⋀[𝓞 K]^Ē.dual.rank (Module.Dual (𝓞 K) Ē)) :
    Ē.isometryEquivDetDual t =
      exteriorPower.pairingDualEquiv (𝓞 K) Ē Ē.rank
        (LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 K]^· (Module.Dual (𝓞 K) Ē)) Ē.rank_dual) t) := by
  rw [← HermitianMetric.IsometryEquiv.coe_toLinearEquiv, toLinearEquiv_isometryEquivDetDual]
  exact LinearEquiv.trans_apply ..

end HermitianBundle

end TauCeti
