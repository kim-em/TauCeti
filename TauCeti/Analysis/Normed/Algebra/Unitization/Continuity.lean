/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Unitization
public import TauCeti.Algebra.Algebra.Unitization
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds and continuity of the canonical maps of the normed unitization

For a normed algebra $`A` over a nontrivially normed field $`\mathbb{k}`, the scalar part (a ring
homomorphism from $`\operatorname{Unitization}(\mathbb{k}, A)` to $`\mathbb{k}`) is continuous
({forward}`Unitization.continuous_fstHom`). When $`A` is unital, the splitting (a
$`\mathbb{k}`-algebra isomorphism from $`\operatorname{Unitization}(\mathbb{k}, A)` to
$`A \times \mathbb{k}`), $`(r, a) \mapsto (r \cdot 1 + a, r)` ({name}`Unitization.prodAlgEquiv`), is
a homeomorphism ({forward}`Unitization.continuous_prodAlgEquiv`,
{forward}`Unitization.continuous_prodAlgEquiv_symm`), and so the lift
$`(r, a) \mapsto r \cdot 1 + a` of the identity of $`A` is continuous
({forward}`Unitization.continuous_lift_id`).

For the minimal unitization norm, the nonunital coordinate has norm at most twice the unitization
norm ({forward}`Unitization.norm_snd_le_two_mul_norm`), the scalar coordinate has norm at most the
unitization norm ({forward}`Unitization.norm_fst_le`), the scalars embed isometrically
({forward}`Unitization.norm_inl`), and the unitization norm is at most the sum of the norms of the
two coordinates ({forward}`Unitization.norm_le_norm_fst_add_norm_snd`).

The continuity results are stated for the bundled ring homomorphisms, so that they can be supplied
where continuity of a bundled ring homomorphism is an argument, such as that of
{name (scope := "TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic")}`TauCeti.StableComponentGroup.map`.
-/

public section

noncomputable section

namespace Unitization

/-- The algebra coordinate of a unitization element has norm at most twice the unitization
norm. -/
theorem norm_snd_le_two_mul_norm {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [RegularNormedAlgebra 𝕜 A] (x : Unitization 𝕜 A) : ‖x.snd‖ ≤ 2 * ‖x‖ := by
  -- The canonical metric inherits the extended distance from the auxiliary metric.
  have h : LipschitzWith 2 (addEquiv 𝕜 A) := fun a b => lipschitzWith_addEquiv a b
  have hbound := (norm_snd_le (addEquiv 𝕜 A x)).trans (h.norm_le_mul (map_zero _) x)
  rw [NNReal.coe_ofNat] at hbound
  exact hbound

section RegularNormedAlgebra

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [RegularNormedAlgebra 𝕜 A]

/-- The scalars embed isometrically in the minimal unitization. -/
@[simp]
theorem norm_inl (c : 𝕜) : ‖(inl c : Unitization 𝕜 A)‖ = ‖c‖ := by
  rw [← algebraMap_eq_inl, norm_algebraMap']

/-- The scalar coordinate of a unitization element has norm at most the unitization norm. -/
theorem norm_fst_le (x : Unitization 𝕜 A) : ‖x.fst‖ ≤ ‖x‖ := by
  rw [norm_eq_sup]
  exact le_sup_left

/-- The unitization norm is at most the sum of the norms of the two coordinates. -/
theorem norm_le_norm_fst_add_norm_snd (x : Unitization 𝕜 A) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  exact (norm_add_le _ _).trans_eq (by rw [norm_inl, norm_inr])

end RegularNormedAlgebra

section General

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- The scalar part $`A^+ \to \mathbb{k}` of the unitization is continuous, stated for the bundled
ring homomorphism so that it matches the continuity argument of
{name (scope := "TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic")}`TauCeti.StableComponentGroup.map`.
-/
theorem continuous_fstHom :
    Continuous (Unitization.fstHom 𝕜 A : Unitization 𝕜 A →+* 𝕜) :=
  Unitization.continuous_fst

end General

section Unital

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The splitting $`A^+ \simeq_{+*} A \times \mathbb{k}`, $`(r, a) \mapsto (r \cdot 1 + a, r)`, of
the unitization of a unital normed algebra is continuous. -/
theorem continuous_prodAlgEquiv :
    Continuous ((Unitization.prodAlgEquiv 𝕜 A).toRingEquiv : Unitization 𝕜 A →+* A × 𝕜) := by
  have h : ⇑((Unitization.prodAlgEquiv 𝕜 A).toRingEquiv : Unitization 𝕜 A →+* A × 𝕜) =
      fun x ↦ (algebraMap 𝕜 A x.fst + x.snd, x.fst) :=
    funext fun x ↦ Unitization.prodAlgEquiv_apply x
  rw [h]
  exact (((continuous_algebraMap 𝕜 A).comp Unitization.continuous_fst).add
    Unitization.continuous_snd).prodMk Unitization.continuous_fst

/-- The inverse $`A \times \mathbb{k} \simeq_{+*} A^+`, $`(b, r) \mapsto (r, b - r \cdot 1)`, of the
splitting of the unitization of a unital normed algebra is continuous. -/
theorem continuous_prodAlgEquiv_symm :
    Continuous ((Unitization.prodAlgEquiv 𝕜 A).toRingEquiv.symm : A × 𝕜 →+* Unitization 𝕜 A) := by
  rw [Unitization.isUniformEmbedding_addEquiv.isUniformInducing.isInducing.continuous_iff]
  have h : ⇑(Unitization.addEquiv 𝕜 A) ∘
      ⇑((Unitization.prodAlgEquiv 𝕜 A).toRingEquiv.symm : A × 𝕜 →+* Unitization 𝕜 A) =
      fun y ↦ (y.2, y.1 - algebraMap 𝕜 A y.2) :=
    funext fun y ↦ Prod.ext (by simp) (by simp)
  rw [h]
  exact _root_.continuous_snd.prodMk
    (_root_.continuous_fst.sub ((continuous_algebraMap 𝕜 A).comp _root_.continuous_snd))

/-- The map {lean}`Unitization 𝕜 A →+* A`, $`(r, a) \mapsto r \cdot 1 + a`, the lift of the identity
of a unital normed algebra {lean}`A` to its unitization, is continuous. -/
theorem continuous_lift_id :
    Continuous (Unitization.lift (NonUnitalAlgHom.id 𝕜 A) : Unitization 𝕜 A →+* A) := by
  rw [← Unitization.fst_comp_prodAlgEquiv, ← AlgEquiv.toRingEquiv_toRingHom]
  exact _root_.continuous_fst.comp (Unitization.continuous_prodAlgEquiv 𝕜 A)

end Unital

end Unitization
