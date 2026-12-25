/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the Clifford and general spin groups along isometries

A quadratic isometry equivalence $`e : Q_1 \simeq Q_2` over a commutative ring induces an algebra
isomorphism $`C(Q_1) \simeq C(Q_2)`, {name}`CliffordAlgebra.equivOfIsometry` applied to $`e`, that
commutes with the grade involution and with reversal and preserves the $`\mathbb{Z}/2`-grading.
This file shows, in every characteristic, that it carries the Clifford group
$`\operatorname{GPin}(Q_1)`, the general spin group $`\operatorname{GSpin}(Q_1)`, and the
norm-one groups $`\operatorname{Pin}(Q_1)`,
$`\operatorname{Spin}(Q_1)` onto those of $`Q_2`, compatibly with the Clifford norm
$`N(g) = \operatorname{star}(g)\, g`, the general spin norm
$`\nu(g) = \operatorname{reverse}(g)\, g`, and the vector action
$`\rho : \operatorname{GPin}(Q) \to O(Q)`, which is transported by conjugation by $`e`.

Local homogeneity and evenness are preserved by the map of any isometry; the condition that
twisted conjugation preserves the vectors needs the isometry to be onto.

## Main declarations

* {forward}`QuadraticMap.IsometryEquiv.units_map_mem_vectorNormalizer`,
  {forward}`QuadraticMap.IsometryEquiv.units_map_mem_vectorNormalizer_iff`: the induced map on
  Clifford units preserves and reflects the vector normalizer.
* {forward}`QuadraticMap.IsometryEquiv.cliffordGroupEquiv`,
  {forward}`QuadraticMap.IsometryEquiv.specialCliffordGroupEquiv`:
  $`\operatorname{GPin}(Q_1) \simeq_{*} \operatorname{GPin}(Q_2)` and
  $`\operatorname{GSpin}(Q_1) \simeq_{*} \operatorname{GSpin}(Q_2)`, with the functor laws
  {forward}`QuadraticMap.IsometryEquiv.cliffordGroupEquiv_refl`,
  {forward}`QuadraticMap.IsometryEquiv.cliffordGroupEquiv_trans`,
  {forward}`QuadraticMap.IsometryEquiv.cliffordGroupEquiv_symm`,
  {forward}`QuadraticMap.IsometryEquiv.specialCliffordGroupEquiv_refl`,
  {forward}`QuadraticMap.IsometryEquiv.specialCliffordGroupEquiv_trans` and
  {forward}`QuadraticMap.IsometryEquiv.specialCliffordGroupEquiv_symm`.
* {forward}`QuadraticMap.IsometryEquiv.coe_cliffordGroupNorm_cliffordGroupEquiv`,
  {forward}`QuadraticMap.IsometryEquiv.coe_specialCliffordGroupNorm_specialCliffordGroupEquiv`: the
  norms are natural.
* {forward}`QuadraticMap.IsometryEquiv.units_map_mem_cliffordGroup_iff`,
  {forward}`QuadraticMap.IsometryEquiv.units_map_mem_specialCliffordGroup_iff`,
  {forward}`QuadraticMap.IsometryEquiv.units_map_mem_normOnePinGroup_iff`,
  {forward}`QuadraticMap.IsometryEquiv.units_map_mem_normOneSpinGroup_iff`: the groups correspond.
* {forward}`QuadraticMap.IsometryEquiv.normOnePinGroupEquiv`,
  {forward}`QuadraticMap.IsometryEquiv.normOneSpinGroupEquiv`:
  $`\operatorname{Pin}(Q_1) \simeq_{*} \operatorname{Pin}(Q_2)` and
  $`\operatorname{Spin}(Q_1) \simeq_{*} \operatorname{Spin}(Q_2)`, with the functor laws
  {forward}`QuadraticMap.IsometryEquiv.normOnePinGroupEquiv_refl`,
  {forward}`QuadraticMap.IsometryEquiv.normOnePinGroupEquiv_trans`,
  {forward}`QuadraticMap.IsometryEquiv.normOnePinGroupEquiv_symm`,
  {forward}`QuadraticMap.IsometryEquiv.normOneSpinGroupEquiv_refl`,
  {forward}`QuadraticMap.IsometryEquiv.normOneSpinGroupEquiv_trans` and
  {forward}`QuadraticMap.IsometryEquiv.normOneSpinGroupEquiv_symm`.
* {forward}`QuadraticMap.IsometryEquiv.cliffordGroupToOrthogonal_cliffordGroupEquiv_apply`: the
  vector action is transported by conjugation by $`e`.
-/

public section

open CliffordAlgebra

namespace CliffordAlgebra

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- The map induced by a quadratic isometry preserves local homogeneity. -/
theorem IsLocallyHomogeneous.map (f : Q₁ →qᵢ Q₂) {x : CliffordAlgebra Q₁}
    (hx : IsLocallyHomogeneous x) : IsLocallyHomogeneous (map f x) := by
  obtain ⟨r, hr, h0, h1⟩ := isLocallyHomogeneous_iff.mp hx
  exact isLocallyHomogeneous_iff.mpr ⟨r, hr, by rw [← map_smul]; exact map_mem_evenOdd f h0,
    by rw [← map_smul]; exact map_mem_evenOdd f h1⟩

end CliffordAlgebra

namespace QuadraticMap.IsometryEquiv

variable {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- Twisted conjugation conditions transport along the Clifford algebra isomorphism of an
isometry equivalence. -/
private theorem involute_mul_ι_mul_mem_range (e : Q₁.IsometryEquiv Q₂) {a b : CliffordAlgebra Q₁}
    (h : ∀ m, involute a * ι Q₁ m * b ∈ LinearMap.range (ι Q₁)) (m : M₂) :
    involute (equivOfIsometry e a) * ι Q₂ m * equivOfIsometry e b ∈ LinearMap.range (ι Q₂) := by
  obtain ⟨w, hw⟩ := h (e.symm m)
  refine ⟨e w, ?_⟩
  rw [← equivOfIsometry_ι, hw, map_mul, map_mul, equivOfIsometry_ι, e.apply_symm_apply,
    equivOfIsometry_apply e (involute a), map_involute, ← equivOfIsometry_apply]

/-- *An isometry equivalence preserves the vector normalizer*: the induced map on Clifford
units sends {lean}`vectorNormalizer Q₁` into {lean}`vectorNormalizer Q₂`. -/
theorem units_map_mem_vectorNormalizer (e : Q₁.IsometryEquiv Q₂) {x : (CliffordAlgebra Q₁)ˣ}
    (hx : x ∈ vectorNormalizer Q₁) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      vectorNormalizer Q₂ := by
  rw [mem_vectorNormalizer_iff] at hx ⊢
  rw [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass]
  exact ⟨involute_mul_ι_mul_mem_range e hx.1, involute_mul_ι_mul_mem_range e hx.2⟩

/-- An isometry equivalence maps exactly the vector normalizer into the vector normalizer. -/
theorem units_map_mem_vectorNormalizer_iff (e : Q₁.IsometryEquiv Q₂)
    {x : (CliffordAlgebra Q₁)ˣ} :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      vectorNormalizer Q₂ ↔ x ∈ vectorNormalizer Q₁ := by
  refine ⟨fun h => ?_, units_map_mem_vectorNormalizer e⟩
  have := units_map_mem_vectorNormalizer e.symm h
  rwa [units_map_equivOfIsometry_symm_units_map] at this

/-- An isometry equivalence maps the Clifford group into the Clifford group. -/
theorem units_map_mem_cliffordGroup (e : Q₁.IsometryEquiv Q₂) {x : (CliffordAlgebra Q₁)ˣ}
    (hx : x ∈ cliffordGroup Q₁) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      cliffordGroup Q₂ := by
  rw [mem_cliffordGroup_iff] at hx ⊢
  refine ⟨units_map_mem_vectorNormalizer e hx.1, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, equivOfIsometry_apply]
  exact hx.2.map e.toIsometry

/-- *The Clifford group corresponds under an isometry equivalence.* -/
theorem units_map_mem_cliffordGroup_iff (e : Q₁.IsometryEquiv Q₂)
    {x : (CliffordAlgebra Q₁)ˣ} :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      cliffordGroup Q₂ ↔ x ∈ cliffordGroup Q₁ := by
  refine ⟨fun h => ?_, units_map_mem_cliffordGroup e⟩
  have := units_map_mem_cliffordGroup e.symm h
  rwa [units_map_equivOfIsometry_symm_units_map] at this

/-- An isometry equivalence maps the general spin group into the general spin group. -/
theorem units_map_mem_specialCliffordGroup (e : Q₁.IsometryEquiv Q₂) {x : (CliffordAlgebra Q₁)ˣ}
    (hx : x ∈ specialCliffordGroup Q₁) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      specialCliffordGroup Q₂ := by
  rw [mem_specialCliffordGroup_iff] at hx ⊢
  refine ⟨units_map_mem_vectorNormalizer e hx.1, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, equivOfIsometry_apply]
  exact map_mem_even e.toIsometry hx.2

/-- *The general spin group corresponds under an isometry equivalence.* -/
theorem units_map_mem_specialCliffordGroup_iff (e : Q₁.IsometryEquiv Q₂)
    {x : (CliffordAlgebra Q₁)ˣ} :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      specialCliffordGroup Q₂ ↔ x ∈ specialCliffordGroup Q₁ := by
  refine ⟨fun h => ?_, units_map_mem_specialCliffordGroup e⟩
  have := units_map_mem_specialCliffordGroup e.symm h
  rwa [units_map_equivOfIsometry_symm_units_map] at this

/-- *The Clifford group is functorial along isometry equivalences*:
$`\operatorname{GPin}(Q_1) \simeq_{*} \operatorname{GPin}(Q_2)`, the restriction of
{name}`CliffordAlgebra.equivOfIsometry`. -/
noncomputable def cliffordGroupEquiv (e : Q₁.IsometryEquiv Q₂) :
    cliffordGroup Q₁ ≃* cliffordGroup Q₂ where
  toFun x := ⟨_, units_map_mem_cliffordGroup e x.property⟩
  invFun x := ⟨_, units_map_mem_cliffordGroup e.symm x.property⟩
  left_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e x)
  right_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e.symm x)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The equivalence of Clifford groups is the Clifford algebra isomorphism. -/
@[simp]
theorem coe_cliffordGroupEquiv_apply (e : Q₁.IsometryEquiv Q₂) (x : cliffordGroup Q₁) :
    (((e.cliffordGroupEquiv x : (CliffordAlgebra Q₂)ˣ)) : CliffordAlgebra Q₂) =
      equivOfIsometry e ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) :=
  (rfl)

/-- The inverse of the equivalence of Clifford groups is the equivalence of {lean}`e.symm`. -/
@[simp]
theorem cliffordGroupEquiv_symm (e : Q₁.IsometryEquiv Q₂) :
    e.cliffordGroupEquiv.symm = e.symm.cliffordGroupEquiv :=
  (rfl)

/-- The identity isometry induces the identity equivalence of Clifford groups. -/
@[simp]
theorem cliffordGroupEquiv_refl (Q₁ : QuadraticForm R M₁) :
    (IsometryEquiv.refl Q₁).cliffordGroupEquiv = MulEquiv.refl (cliffordGroup Q₁) :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_cliffordGroupEquiv_apply, equivOfIsometry_refl, AlgEquiv.coe_refl, id_eq,
      MulEquiv.refl_apply]

/-- The equivalences of Clifford groups respect composition of isometry equivalences. -/
@[simp]
theorem cliffordGroupEquiv_trans {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {Q₃ : QuadraticForm R M₃} (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).cliffordGroupEquiv = e₁₂.cliffordGroupEquiv.trans e₂₃.cliffordGroupEquiv :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_cliffordGroupEquiv_apply, MulEquiv.trans_apply, coe_cliffordGroupEquiv_apply,
      coe_cliffordGroupEquiv_apply, ← equivOfIsometry_trans, AlgEquiv.trans_apply]

/-- *The general spin group is functorial along isometry equivalences*:
$`\operatorname{GSpin}(Q_1) \simeq_{*} \operatorname{GSpin}(Q_2)`, the restriction of
{name}`CliffordAlgebra.equivOfIsometry`. -/
noncomputable def specialCliffordGroupEquiv (e : Q₁.IsometryEquiv Q₂) :
    specialCliffordGroup Q₁ ≃* specialCliffordGroup Q₂ where
  toFun x := ⟨_, units_map_mem_specialCliffordGroup e x.property⟩
  invFun x := ⟨_, units_map_mem_specialCliffordGroup e.symm x.property⟩
  left_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e x)
  right_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e.symm x)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The equivalence of general spin groups is the Clifford algebra isomorphism. -/
@[simp]
theorem coe_specialCliffordGroupEquiv_apply (e : Q₁.IsometryEquiv Q₂)
    (x : specialCliffordGroup Q₁) :
    (((e.specialCliffordGroupEquiv x : (CliffordAlgebra Q₂)ˣ)) : CliffordAlgebra Q₂) =
      equivOfIsometry e ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) :=
  (rfl)

/-- The inverse of the equivalence of general spin groups is the equivalence of {lean}`e.symm`. -/
@[simp]
theorem specialCliffordGroupEquiv_symm (e : Q₁.IsometryEquiv Q₂) :
    e.specialCliffordGroupEquiv.symm = e.symm.specialCliffordGroupEquiv :=
  (rfl)

/-- The identity isometry induces the identity equivalence of general spin groups. -/
@[simp]
theorem specialCliffordGroupEquiv_refl (Q₁ : QuadraticForm R M₁) :
    (IsometryEquiv.refl Q₁).specialCliffordGroupEquiv =
      MulEquiv.refl (specialCliffordGroup Q₁) :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_specialCliffordGroupEquiv_apply, equivOfIsometry_refl, AlgEquiv.coe_refl, id_eq,
      MulEquiv.refl_apply]

/-- The equivalences of general spin groups respect composition of isometry equivalences. -/
@[simp]
theorem specialCliffordGroupEquiv_trans {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {Q₃ : QuadraticForm R M₃} (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).specialCliffordGroupEquiv =
      e₁₂.specialCliffordGroupEquiv.trans e₂₃.specialCliffordGroupEquiv :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_specialCliffordGroupEquiv_apply, MulEquiv.trans_apply,
      coe_specialCliffordGroupEquiv_apply, coe_specialCliffordGroupEquiv_apply,
      ← equivOfIsometry_trans, AlgEquiv.trans_apply]

/-- *The Clifford norm is natural*: $`N(e(g)) = e(N(g))`. -/
theorem coe_cliffordGroupNorm_cliffordGroupEquiv (e : Q₁.IsometryEquiv Q₂)
    (x : cliffordGroup Q₁) :
    (((cliffordGroupNorm Q₂ (e.cliffordGroupEquiv x) : (CliffordAlgebra Q₂)ˣ)) :
        CliffordAlgebra Q₂) =
      equivOfIsometry e (((cliffordGroupNorm Q₁ x : (CliffordAlgebra Q₁)ˣ)) :
        CliffordAlgebra Q₁) := by
  rw [coe_cliffordGroupNorm, coe_cliffordGroupNorm, coe_cliffordGroupEquiv_apply, map_mul,
    equivOfIsometry_apply, equivOfIsometry_apply, CliffordAlgebra.map_star]

/-- *The general spin norm is natural*: $`\nu(e g) = e(\nu(g))`. -/
theorem coe_specialCliffordGroupNorm_specialCliffordGroupEquiv (e : Q₁.IsometryEquiv Q₂)
    (x : specialCliffordGroup Q₁) :
    (((specialCliffordGroupNorm Q₂ (e.specialCliffordGroupEquiv x) : (CliffordAlgebra Q₂)ˣ)) :
        CliffordAlgebra Q₂) =
      equivOfIsometry e (((specialCliffordGroupNorm Q₁ x : (CliffordAlgebra Q₁)ˣ)) :
        CliffordAlgebra Q₁) := by
  rw [coe_specialCliffordGroupNorm, coe_specialCliffordGroupNorm,
    coe_specialCliffordGroupEquiv_apply, map_mul, equivOfIsometry_apply, equivOfIsometry_apply,
    CliffordAlgebra.map_reverse]

/-- An isometry equivalence maps $`\operatorname{Pin}` into $`\operatorname{Pin}`. -/
theorem units_map_mem_normOnePinGroup (e : Q₁.IsometryEquiv Q₂) {x : (CliffordAlgebra Q₁)ˣ}
    (hx : x ∈ normOnePinGroup Q₁) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      normOnePinGroup Q₂ := by
  rw [mem_normOnePinGroup_iff] at hx ⊢
  refine ⟨units_map_mem_cliffordGroup e hx.1, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, equivOfIsometry_apply, ← CliffordAlgebra.map_star,
    ← map_mul, hx.2, map_one]

/-- An isometry equivalence maps $`\operatorname{Spin}` into $`\operatorname{Spin}`. -/
theorem units_map_mem_normOneSpinGroup (e : Q₁.IsometryEquiv Q₂) {x : (CliffordAlgebra Q₁)ˣ}
    (hx : x ∈ normOneSpinGroup Q₁) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      normOneSpinGroup Q₂ := by
  rw [mem_normOneSpinGroup_iff] at hx ⊢
  refine ⟨units_map_mem_specialCliffordGroup e hx.1, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, equivOfIsometry_apply, ← CliffordAlgebra.map_reverse,
    ← map_mul, hx.2, map_one]

/-- *$`\operatorname{Pin}` corresponds under an isometry equivalence.* -/
theorem units_map_mem_normOnePinGroup_iff (e : Q₁.IsometryEquiv Q₂)
    {x : (CliffordAlgebra Q₁)ˣ} :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      normOnePinGroup Q₂ ↔ x ∈ normOnePinGroup Q₁ := by
  refine ⟨fun h => ?_, units_map_mem_normOnePinGroup e⟩
  have := units_map_mem_normOnePinGroup e.symm h
  rwa [units_map_equivOfIsometry_symm_units_map] at this

/-- *$`\operatorname{Spin}` corresponds under an isometry equivalence.* -/
theorem units_map_mem_normOneSpinGroup_iff (e : Q₁.IsometryEquiv Q₂)
    {x : (CliffordAlgebra Q₁)ˣ} :
    Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x ∈
      normOneSpinGroup Q₂ ↔ x ∈ normOneSpinGroup Q₁ := by
  refine ⟨fun h => ?_, units_map_mem_normOneSpinGroup e⟩
  have := units_map_mem_normOneSpinGroup e.symm h
  rwa [units_map_equivOfIsometry_symm_units_map] at this

/-- *$`\operatorname{Pin}` is functorial along isometry equivalences*:
$`\operatorname{Pin}(Q_1) \simeq_{*} \operatorname{Pin}(Q_2)`, the restriction of
{name}`CliffordAlgebra.equivOfIsometry`. -/
noncomputable def normOnePinGroupEquiv (e : Q₁.IsometryEquiv Q₂) :
    normOnePinGroup Q₁ ≃* normOnePinGroup Q₂ where
  toFun x := ⟨_, units_map_mem_normOnePinGroup e x.property⟩
  invFun x := ⟨_, units_map_mem_normOnePinGroup e.symm x.property⟩
  left_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e x)
  right_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e.symm x)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The equivalence of $`\operatorname{Pin}` groups is the Clifford algebra isomorphism. -/
@[simp]
theorem coe_normOnePinGroupEquiv_apply (e : Q₁.IsometryEquiv Q₂) (x : normOnePinGroup Q₁) :
    (((e.normOnePinGroupEquiv x : (CliffordAlgebra Q₂)ˣ)) : CliffordAlgebra Q₂) =
      equivOfIsometry e ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) :=
  (rfl)

/-- The inverse of the equivalence of $`\operatorname{Pin}` groups is the equivalence of
{lean}`e.symm`. -/
@[simp]
theorem normOnePinGroupEquiv_symm (e : Q₁.IsometryEquiv Q₂) :
    e.normOnePinGroupEquiv.symm = e.symm.normOnePinGroupEquiv :=
  (rfl)

/-- The identity isometry induces the identity equivalence of $`\operatorname{Pin}` groups. -/
@[simp]
theorem normOnePinGroupEquiv_refl (Q₁ : QuadraticForm R M₁) :
    (IsometryEquiv.refl Q₁).normOnePinGroupEquiv = MulEquiv.refl (normOnePinGroup Q₁) :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_normOnePinGroupEquiv_apply, equivOfIsometry_refl, AlgEquiv.coe_refl, id_eq,
      MulEquiv.refl_apply]

/-- The equivalences of $`\operatorname{Pin}` groups respect composition of isometry equivalences.
-/
@[simp]
theorem normOnePinGroupEquiv_trans {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {Q₃ : QuadraticForm R M₃} (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).normOnePinGroupEquiv =
      e₁₂.normOnePinGroupEquiv.trans e₂₃.normOnePinGroupEquiv :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_normOnePinGroupEquiv_apply, MulEquiv.trans_apply, coe_normOnePinGroupEquiv_apply,
      coe_normOnePinGroupEquiv_apply, ← equivOfIsometry_trans, AlgEquiv.trans_apply]

/-- *$`\operatorname{Spin}` is functorial along isometry equivalences*:
$`\operatorname{Spin}(Q_1) \simeq_{*} \operatorname{Spin}(Q_2)`, the restriction of
{name}`CliffordAlgebra.equivOfIsometry`. -/
noncomputable def normOneSpinGroupEquiv (e : Q₁.IsometryEquiv Q₂) :
    normOneSpinGroup Q₁ ≃* normOneSpinGroup Q₂ where
  toFun x := ⟨_, units_map_mem_normOneSpinGroup e x.property⟩
  invFun x := ⟨_, units_map_mem_normOneSpinGroup e.symm x.property⟩
  left_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e x)
  right_inv x := Subtype.ext (units_map_equivOfIsometry_symm_units_map e.symm x)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The equivalence of $`\operatorname{Spin}` groups is the Clifford algebra isomorphism. -/
@[simp]
theorem coe_normOneSpinGroupEquiv_apply (e : Q₁.IsometryEquiv Q₂) (x : normOneSpinGroup Q₁) :
    (((e.normOneSpinGroupEquiv x : (CliffordAlgebra Q₂)ˣ)) : CliffordAlgebra Q₂) =
      equivOfIsometry e ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) :=
  (rfl)

/-- The inverse of the equivalence of $`\operatorname{Spin}` groups is the equivalence of
{lean}`e.symm`. -/
@[simp]
theorem normOneSpinGroupEquiv_symm (e : Q₁.IsometryEquiv Q₂) :
    e.normOneSpinGroupEquiv.symm = e.symm.normOneSpinGroupEquiv :=
  (rfl)

/-- The identity isometry induces the identity equivalence of $`\operatorname{Spin}` groups. -/
@[simp]
theorem normOneSpinGroupEquiv_refl (Q₁ : QuadraticForm R M₁) :
    (IsometryEquiv.refl Q₁).normOneSpinGroupEquiv = MulEquiv.refl (normOneSpinGroup Q₁) :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_normOneSpinGroupEquiv_apply, equivOfIsometry_refl, AlgEquiv.coe_refl, id_eq,
      MulEquiv.refl_apply]

/-- The equivalences of $`\operatorname{Spin}` groups respect composition of isometry equivalences.
-/
@[simp]
theorem normOneSpinGroupEquiv_trans {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {Q₃ : QuadraticForm R M₃} (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).normOneSpinGroupEquiv =
      e₁₂.normOneSpinGroupEquiv.trans e₂₃.normOneSpinGroupEquiv :=
  MulEquiv.ext fun x ↦ Subtype.ext <| Units.ext <| by
    rw [coe_normOneSpinGroupEquiv_apply, MulEquiv.trans_apply, coe_normOneSpinGroupEquiv_apply,
      coe_normOneSpinGroupEquiv_apply, ← equivOfIsometry_trans, AlgEquiv.trans_apply]

/-- *The vector action is transported by conjugation*: $`\rho(e g) = e \circ \rho(g) \circ e^{-1}`,
whenever {name}`ι` and the scalars embed in both Clifford algebras. -/
theorem cliffordGroupToOrthogonal_cliffordGroupEquiv_apply (e : Q₁.IsometryEquiv Q₂)
    (hι₁ : Function.Injective (ι Q₁))
    (hinj₁ : Function.Injective (algebraMap R (CliffordAlgebra Q₁)))
    (hι₂ : Function.Injective (ι Q₂))
    (hinj₂ : Function.Injective (algebraMap R (CliffordAlgebra Q₂))) (x : cliffordGroup Q₁)
    (m : M₂) :
    (cliffordGroupToOrthogonal Q₂ hι₂ hinj₂ (e.cliffordGroupEquiv x) : M₂ ≃ₗ[R] M₂) m =
      e ((cliffordGroupToOrthogonal Q₁ hι₁ hinj₁ x : M₁ ≃ₗ[R] M₁) (e.symm m)) := by
  apply hι₂
  have hm : ι Q₂ m = equivOfIsometry e (ι Q₁ (e.symm m)) := by
    rw [equivOfIsometry_ι, e.apply_symm_apply]
  rw [ι_cliffordGroupToOrthogonal_apply, ← equivOfIsometry_ι, ι_cliffordGroupToOrthogonal_apply,
    hm, ← Subgroup.coe_inv, ← map_inv, coe_cliffordGroupEquiv_apply,
    coe_cliffordGroupEquiv_apply, Subgroup.coe_inv, map_mul, map_mul,
    equivOfIsometry_apply e (involute _), CliffordAlgebra.map_involute, ← equivOfIsometry_apply]

end QuadraticMap.IsometryEquiv
