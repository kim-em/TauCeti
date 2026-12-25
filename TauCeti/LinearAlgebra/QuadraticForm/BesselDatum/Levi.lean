/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag stabilizer and Levi subgroup of an orthogonal Bessel datum

Let $`D` be an orthogonal Bessel datum of index $`\mathcal{l}` for a quadratic form $`Q` on $`V`,
with isotropic vectors $`e_1, \ldots, e_{\mathcal{l}}`, dual vectors
$`e_{-1}, \ldots, e_-\mathcal{l}` and middle space
$`V_\ell = \langle e_{-\ell}, \ldots, e_{-1}, e_1, \ldots, e_\ell\rangle^\perp`. Forgetting the
anisotropic vector $`w`, the datum still determines

* the stabilizer in $`\operatorname{SO}(V)` of the isotropic flag
  $`\langle e_1\rangle \subset \langle e_1, e_2\rangle \subset \cdots \subset \langle e_1, \ldots, e_{\mathcal{l}}\rangle`,
  the complete-flag parabolic subgroup, whose unipotent radical carries the Bessel character;
* inside it, the Levi subgroup
  $`\operatorname{GL}_1^{\mathcal{l}} \times \operatorname{SO}(V_{\mathcal{l}})` of the
  transformations mapping every line $`\langle e_i\rangle` and every line $`\langle e_{-i}\rangle`
  into itself.

The factor $`\operatorname{GL}_1^{\mathcal{l}}` is the split torus
$`t \mapsto \operatorname{diag}(t_1, \ldots, t_\ell, t_\ell^{-1}, \ldots, t_1^{-1})`, acting on
$`e_i` by $`t_i`, on $`e_{-i}` by $`t_i^{-1}` and trivially on $`V_{\mathcal{l}}`; it is the torus
of the hyperbolic family $`(e_i, 2^{-1} \cdot e_{-i})`. The factor
$`\operatorname{SO}(V_{\mathcal{l}})` acts by extension by the identity of the span of the
$`e_{\pm i}`. Over a field, in finite dimension, the two factors commute and together make up the
Levi subgroup.

## Main definitions

* {forward}`TauCeti.OrthogonalBesselDatum.flagStabilizer`: the stabilizer in $`\operatorname{SO}(V)`
  of the isotropic flag.
* {forward}`TauCeti.OrthogonalBesselDatum.leviSubgroup`: the special orthogonal transformations
  mapping every line $`\langle e_i\rangle` and every line $`\langle e_{-i}\rangle` into itself.
* {forward}`TauCeti.OrthogonalBesselDatum.leviUnits`: the homomorphism from $`L` to
  $`\operatorname{Fin}(\ell) \to R^\times` reading off the scalars by which an element of the Levi
  subgroup acts on the $`e_i`.
* {forward}`TauCeti.OrthogonalBesselDatum.leviTorus`: the split torus (a monoid homomorphism from
  $`\operatorname{Fin}(\ell) \to R^\times` to $`L`).
* {forward}`TauCeti.OrthogonalBesselDatum.leviMiddle`: over a field, in finite dimension, the factor
  (a monoid homomorphism from $`\operatorname{SO}(V_\ell)` to $`L`), extending by the identity of
  the span of the $`e_{\pm i}`.
* {forward}`TauCeti.OrthogonalBesselDatum.leviSubgroupEquiv`: over a field, in finite dimension, the
  isomorphism
  $`(\operatorname{Fin}(\ell) \to K^\times) \times \operatorname{SO}(V_\ell) \simeq_{*} L` of
  groups.

## Main results

* {forward}`TauCeti.OrthogonalBesselDatum.leviSubgroup_le_flagStabilizer`: the Levi subgroup
  stabilizes the flag.
* {forward}`TauCeti.OrthogonalBesselDatum.besselSubgroup_le_leviSubgroup`: the Bessel subgroup lies
  in the Levi subgroup.
* {forward}`TauCeti.OrthogonalBesselDatum.apply_e_eq_leviUnits_smul`,
  {forward}`TauCeti.OrthogonalBesselDatum.apply_f_eq_leviUnits_inv_smul`: an element of the Levi
  subgroup scales $`e_i` by a unit $`t_i` and $`e_{-i}` by $`t_i^{-1}`.
* {forward}`TauCeti.OrthogonalBesselDatum.leviUnits_leviTorus`: the torus is a section of
  {forward (full := TauCeti.OrthogonalBesselDatum.leviUnits)}`leviUnits`.
* {forward}`TauCeti.OrthogonalBesselDatum.leviSubgroupEquiv_apply`: the Levi decomposition sends
  $`(t, h)` to {forward (full := TauCeti.OrthogonalBesselDatum.leviTorus)}`leviTorus` $`t` times
  {forward (full := TauCeti.OrthogonalBesselDatum.leviMiddle)}`leviMiddle` $`h`.
* {forward}`TauCeti.OrthogonalBesselDatum.leviUnits_leviSubgroupEquiv`,
  {forward}`TauCeti.OrthogonalBesselDatum.leviSubgroupEquiv_apply_coe`: the element of the Levi
  subgroup attached to $`(t, h)` scales $`e_i` by $`t_i` and acts as $`h` on the middle space.

## References

* D. Jiang, L. Zhang, _Arthur parameters and cuspidal automorphic modules of classical groups_,
  Ann. of Math. 191 (2020), §2.1 (the basis (2.1), the Gram matrix (2.2) and the parabolic
  subgroups of isotropic flags) and §2.4 (the unipotent group of the Bessel coefficient and its
  normalizer).
-/

public section

open Module QuadraticMap TauCeti.QuadraticMap

open scoped Pointwise

namespace TauCeti

namespace OrthogonalBesselDatum

section CommRing

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-! ### The flag stabilizer -/

/-- The stabilizer in $`\operatorname{SO}(Q)` of the isotropic flag
$`\langle e_1\rangle \subset \langle e_1, e_2\rangle \subset \cdots \subset \langle e_1, \ldots, e_{\mathcal{l}}\rangle`
of a Bessel datum: the complete-flag parabolic subgroup. -/
noncomputable def flagStabilizer : Subgroup (specialOrthogonalGroup Q) :=
  ⨅ j, MulAction.stabilizer (specialOrthogonalGroup Q) (spanFlag R D.e j)

@[simp]
theorem mem_flagStabilizer_iff {g : specialOrthogonalGroup Q} :
    g ∈ D.flagStabilizer ↔
      ∀ j, (spanFlag R D.e j).map (g : M ≃ₗ[R] M).toLinearMap = spanFlag R D.e j := by
  -- The pointwise action of `g` on submodules is `Submodule.map` along `g`.
  have hg : DistribSMul.toLinearMap R M (g : M ≃ₗ[R] M) = (g : M ≃ₗ[R] M).toLinearMap :=
    LinearMap.ext fun x ↦ by
      rw [DistribSMul.toLinearMap_apply, LinearEquiv.smul_def, LinearEquiv.coe_toLinearMap]
  simp only [flagStabilizer, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Subgroup.smul_def, Submodule.pointwise_smul_def, hg]

/-! ### The Levi subgroup -/

section Lines

variable {D} {g : M ≃ₗ[R] M} {i : Fin ℓ}

/-- A map sending $`e_i` into the line $`\langle e_i\rangle` scales it by $`B(e_{-i}, g e_i)`. -/
private theorem apply_e_eq_smul (he : g (D.e i) ∈ R ∙ D.e i) :
    g (D.e i) = associated Q (D.f i) (g (D.e i)) • D.e i := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  simp [← ha]

/-- A map sending $`e_{-i}` into the line $`\langle e_{-i}\rangle` scales it by $`B(e_i, g e_{-i})`.
-/
private theorem apply_f_eq_smul (hf : g (D.f i) ∈ R ∙ D.f i) :
    g (D.f i) = associated Q (D.e i) (g (D.f i)) • D.f i := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
  simp [← ha]

/-- An orthogonal map scaling $`e_i` and $`e_{-i}` scales them by mutually inverse scalars, since it
preserves $`B(e_i, e_{-i}) = 1`. -/
private theorem associated_apply_e_mul_associated_apply_f (hg : g ∈ orthogonalGroup Q)
    (he : g (D.e i) ∈ R ∙ D.e i) (hf : g (D.f i) ∈ R ∙ D.f i) :
    associated Q (D.f i) (g (D.e i)) * associated Q (D.e i) (g (D.f i)) = 1 := by
  have h := BilinForm.isIsometry_iff.mp (isIsometry_associated_of_mem_orthogonalGroup hg)
    (D.e i) (D.f i)
  simp only [LinearEquiv.coe_toLinearMap] at h
  rw [apply_e_eq_smul he, apply_f_eq_smul hf] at h
  simpa [mul_comm] using h

/-- If an orthogonal map scales $`e_i` and $`e_{-i}`, its inverse scales $`e_i`. -/
private theorem symm_apply_e_mem (hg : g ∈ orthogonalGroup Q) (he : g (D.e i) ∈ R ∙ D.e i)
    (hf : g (D.f i) ∈ R ∙ D.f i) : g.symm (D.e i) ∈ R ∙ D.e i := by
  refine Submodule.mem_span_singleton.mpr ⟨associated Q (D.e i) (g (D.f i)), ?_⟩
  rw [eq_comm, LinearEquiv.symm_apply_eq, map_smul, apply_e_eq_smul he, smul_smul, mul_comm,
    associated_apply_e_mul_associated_apply_f hg he hf, one_smul]

/-- If an orthogonal map scales $`e_i` and $`e_{-i}`, its inverse scales $`e_{-i}`. -/
private theorem symm_apply_f_mem (hg : g ∈ orthogonalGroup Q) (he : g (D.e i) ∈ R ∙ D.e i)
    (hf : g (D.f i) ∈ R ∙ D.f i) : g.symm (D.f i) ∈ R ∙ D.f i := by
  refine Submodule.mem_span_singleton.mpr ⟨associated Q (D.f i) (g (D.e i)), ?_⟩
  rw [eq_comm, LinearEquiv.symm_apply_eq, map_smul, apply_f_eq_smul hf, smul_smul,
    associated_apply_e_mul_associated_apply_f hg he hf, one_smul]

end Lines

/-- The _Levi subgroup_
$`\operatorname{GL}_1^{\mathcal{l}} \times \operatorname{SO}(V_{\mathcal{l}})` of the flag
stabilizer of a Bessel datum: the special orthogonal transformations mapping every line
$`\langle e_i\rangle` and every line $`\langle e_{-i}\rangle` into itself. Such a transformation
scales $`e_i` by a unit $`t_i` and $`e_{-i}` by $`t_i^{-1}` ({forward}`apply_e_eq_leviUnits_smul`,
{forward}`apply_f_eq_leviUnits_inv_smul`), and over a field, in finite dimension, it is the product
of a torus element and an element of $`\operatorname{SO}(V_{\mathcal{l}})`
({forward}`leviSubgroupEquiv`). -/
noncomputable def leviSubgroup : Subgroup (specialOrthogonalGroup Q) where
  carrier := {g | ∀ i, (g : M ≃ₗ[R] M) (D.e i) ∈ R ∙ D.e i ∧ (g : M ≃ₗ[R] M) (D.f i) ∈ R ∙ D.f i}
  mul_mem' {g h} hg hh i := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hh i).1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hh i).2
    rw [Subgroup.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← ha, ← hb,
      map_smul, map_smul]
    exact ⟨Submodule.smul_mem _ _ (hg i).1, Submodule.smul_mem _ _ (hg i).2⟩
  one_mem' i := by simp [Submodule.mem_span_singleton_self]
  inv_mem' {g} hg i := by
    have hO := specialOrthogonalGroup_le_orthogonalGroup Q g.property
    rw [Subgroup.coe_inv, LinearEquiv.coe_inv]
    exact ⟨symm_apply_e_mem hO (hg i).1 (hg i).2, symm_apply_f_mem hO (hg i).1 (hg i).2⟩

@[simp]
theorem mem_leviSubgroup_iff {g : specialOrthogonalGroup Q} :
    g ∈ D.leviSubgroup ↔
      ∀ i, (g : M ≃ₗ[R] M) (D.e i) ∈ R ∙ D.e i ∧ (g : M ≃ₗ[R] M) (D.f i) ∈ R ∙ D.f i :=
  Iff.rfl

/-- The Bessel subgroup, which fixes every $`e_i` and every $`e_{-i}`, lies in the Levi subgroup. -/
theorem besselSubgroup_le_leviSubgroup : D.besselSubgroup ≤ D.leviSubgroup := fun g hg i ↦ by
  obtain ⟨he, hf, -⟩ := D.mem_besselSubgroup_iff.mp hg
  rw [he, hf]
  exact ⟨Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton_self _⟩

/-- The scalars by which an element of the Levi subgroup acts on the vectors $`e_i`, as a
homomorphism to $`\operatorname{GL}_1^{\mathcal{l}}`: $`g e_i = t_i \cdot e_i`
({forward}`apply_e_eq_leviUnits_smul`) and $`g e_{-i} = t_i^{-1} \cdot e_{-i}`
({forward}`apply_f_eq_leviUnits_inv_smul`). -/
noncomputable def leviUnits : D.leviSubgroup →* (Fin ℓ → Rˣ) where
  toFun g i :=
    { val := associated Q (D.f i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i))
      inv := associated Q (D.e i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f i))
      val_inv := associated_apply_e_mul_associated_apply_f
        (specialOrthogonalGroup_le_orthogonalGroup Q (g : specialOrthogonalGroup Q).property)
        (g.property i).1 (g.property i).2
      inv_val := by
        rw [mul_comm]
        exact associated_apply_e_mul_associated_apply_f
          (specialOrthogonalGroup_le_orthogonalGroup Q (g : specialOrthogonalGroup Q).property)
          (g.property i).1 (g.property i).2 }
  map_one' := by
    funext i
    ext
    simp
  map_mul' g h := by
    funext i
    ext
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, Pi.mul_apply, Units.val_mul]
    rw [apply_e_eq_smul (h.property i).1]
    simp [mul_comm]

theorem coe_leviUnits_apply (g : D.leviSubgroup) (i : Fin ℓ) :
    (D.leviUnits g i : R) =
      associated Q (D.f i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i)) :=
  (rfl)

theorem coe_inv_leviUnits_apply (g : D.leviSubgroup) (i : Fin ℓ) :
    (((D.leviUnits g i)⁻¹ : Rˣ) : R) =
      associated Q (D.e i) (((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f i)) :=
  (rfl)

/-- An element of the Levi subgroup scales $`e_i` by the unit $`t_i`. -/
@[simp]
theorem apply_e_eq_leviUnits_smul (g : D.leviSubgroup) (i : Fin ℓ) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i) = (D.leviUnits g i : R) • D.e i :=
  apply_e_eq_smul (g.property i).1

/-- An element of the Levi subgroup scales $`e_{-i}` by the unit $`t_i^{-1}`. -/
@[simp]
theorem apply_f_eq_leviUnits_inv_smul (g : D.leviSubgroup) (i : Fin ℓ) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f i) =
      (((D.leviUnits g i)⁻¹ : Rˣ) : R) • D.f i :=
  apply_f_eq_smul (g.property i).2

/-- An element of the Levi subgroup maps the span of the $`e_i` and $`e_{-i}` into itself. -/
private theorem apply_mem_span_of_mem_leviSubgroup (g : D.leviSubgroup) {x : M}
    (hx : x ∈ Submodule.span R (Set.range D.e ∪ Set.range D.f)) :
    ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x ∈
      Submodule.span R (Set.range D.e ∪ Set.range D.f) := by
  refine (Submodule.map_span_le ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap _ _).mpr
    ?_ (Submodule.mem_map_of_mem hx)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [LinearEquiv.coe_toLinearMap, apply_e_eq_leviUnits_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  · rw [LinearEquiv.coe_toLinearMap, apply_f_eq_leviUnits_inv_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- The Levi subgroup stabilizes the isotropic flag. -/
theorem leviSubgroup_le_flagStabilizer : D.leviSubgroup ≤ D.flagStabilizer := by
  refine fun g hg ↦ D.mem_flagStabilizer_iff.mpr fun j ↦ ?_
  -- Each step of the flag adjoins a line `⟨eᵢ⟩`, which `g` maps to `⟨tᵢ • eᵢ⟩ = ⟨eᵢ⟩`.
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < ℓ
    · have hsucc := spanFlag_succ (R := R) (x := D.e) ⟨j, hj⟩
      rw [Fin.val_mk] at hsucc
      rw [hsucc]
      simp [Submodule.map_sup, ih, Submodule.map_span, D.apply_e_eq_leviUnits_smul ⟨g, hg⟩,
        Submodule.span_singleton_smul_eq (Units.isUnit _)]
    · rwa [spanFlag_of_le (Nat.le_succ_of_le (not_lt.mp hj)), ← spanFlag_of_le (not_lt.mp hj)]

/-! ### The split torus of the Levi subgroup -/

/-- The pairs $`(e_i, 2^{-1} \cdot e_{-i})` of a Bessel datum form a hyperbolic family: the polar
form $`\operatorname{polar}(Q) = 2 \cdot B` pairs them to $`\delta_{ik}`. -/
theorem isHyperbolicFamily : IsHyperbolicFamily Q D.e fun i ↦ (⅟2 : R) • D.f i where
  left_isotropic := D.apply_e
  right_isotropic i := by simp [QuadraticMap.map_smul]
  polar_left_right i := by simp [polar_eq_two_nsmul_associated]
  polar_left_left _ _ _ := by simp [polar_eq_two_nsmul_associated]
  polar_left_right_of_ne i k hik := by
    simp [polar_eq_two_nsmul_associated, hik]
  polar_right_right _ _ _ := by
    simp [polar_eq_two_nsmul_associated]

/-- The torus of the hyperbolic family $`(e_i, 2^{-1} \cdot e_{-i})` scales $`e_{-i}` by
$`t_i^{-1}`. -/
private theorem specialTorus_apply_f (t : Fin ℓ → Rˣ) (i : Fin ℓ) :
    (D.isHyperbolicFamily.specialTorus t : M ≃ₗ[R] M) (D.f i) =
      (((t i)⁻¹ : Rˣ) : R) • D.f i := by
  have h := congrArg ((2 : R) • ·) (D.isHyperbolicFamily.specialTorus_apply_right t i)
  simp only [map_smul, smul_invOf_smul] at h
  rwa [smul_comm (2 : R) (((t i)⁻¹ : Rˣ) : R), smul_invOf_smul] at h

/-- The split torus $`\operatorname{GL}_1^{\mathcal{l}}` of the Levi subgroup: $`t` acts on $`e_i`
by $`t_i`, on $`e_{-i}` by $`t_i^{-1}`, and trivially on the middle space. -/
noncomputable def leviTorus : (Fin ℓ → Rˣ) →* D.leviSubgroup :=
  D.isHyperbolicFamily.specialTorus.codRestrict D.leviSubgroup fun t ↦
    D.mem_leviSubgroup_iff.mpr fun i ↦ by
    rw [IsHyperbolicFamily.specialTorus_apply_left, specialTorus_apply_f]
    exact ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- The torus of the Levi subgroup is the torus of the hyperbolic family
$`(e_i, 2^{-1} \cdot e_{-i})`. -/
private theorem coe_leviTorus (t : Fin ℓ → Rˣ) :
    (D.leviTorus t : specialOrthogonalGroup Q) = D.isHyperbolicFamily.specialTorus t := by
  rw [leviTorus, MonoidHom.codRestrict_apply]

/-- The torus element {lean}`t` scales $`e_i` by $`t_i`. -/
theorem leviTorus_apply_e (t : Fin ℓ → Rˣ) (i : Fin ℓ) :
    ((D.leviTorus t : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.e i) = (t i : R) • D.e i := by
  rw [coe_leviTorus]
  exact D.isHyperbolicFamily.specialTorus_apply_left t i

/-- The torus element {lean}`t` scales $`e_{-i}` by $`t_i^{-1}`. -/
theorem leviTorus_apply_f (t : Fin ℓ → Rˣ) (i : Fin ℓ) :
    ((D.leviTorus t : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.f i) =
      (((t i)⁻¹ : Rˣ) : R) • D.f i := by
  rw [coe_leviTorus]
  exact D.specialTorus_apply_f t i

/-- The torus of the Levi subgroup fixes the middle space pointwise. -/
theorem leviTorus_apply_of_mem_middleSpace (t : Fin ℓ → Rˣ) {x : M} (hx : x ∈ D.middleSpace) :
    ((D.leviTorus t : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x = x := by
  obtain ⟨he, hf⟩ := D.mem_middleSpace_iff.mp hx
  rw [coe_leviTorus]
  refine D.isHyperbolicFamily.specialTorus_apply_of_polar_eq_zero t (fun i ↦ ?_) fun i ↦ ?_
  · rw [polar_comm, polar_eq_two_nsmul_associated, he i, smul_zero]
  · rw [polar_comm, polar_smul_left, polar_eq_two_nsmul_associated, hf i, smul_zero, smul_zero]

/-- The torus is a section of {name}`leviUnits`: the torus element {lean}`t` scales $`e_i` by
$`t_i`. -/
@[simp]
theorem leviUnits_leviTorus (t : Fin ℓ → Rˣ) : D.leviUnits (D.leviTorus t) = t := by
  funext i
  ext
  rw [coe_leviUnits_apply, leviTorus_apply_e]
  simp

end CommRing

/-! ### The Levi decomposition over a field -/

section Field

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

omit [FiniteDimensional K V] in
/-- The middle space is polar-orthogonal to the span of the $`e_{\pm i}`. -/
private theorem polar_eq_zero_of_mem_middleSpace :
    ∀ u ∈ D.middleSpace, ∀ c ∈ Submodule.span K (Set.range D.e ∪ Set.range D.f),
      polar Q u c = 0 := fun u hu c hc ↦ by
  rw [D.middleSpace_eq_orthogonal_polarBilin, LinearMap.BilinForm.mem_orthogonal_iff] at hu
  rw [polar_comm, ← polarBilin_apply_apply]
  exact hu c hc

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` of the Levi subgroup: extension by the identity
of the span of the $`e_{\pm i}`. The element {forward}`leviMiddle` $`h` fixes every $`e_i` and every
$`e_{-i}` ({forward}`leviMiddle_apply_e`, {forward}`leviMiddle_apply_f`) and acts as $`h` on the
middle space ({forward}`leviMiddle_apply_of_mem_middleSpace`). -/
noncomputable def leviMiddle :
    specialOrthogonalGroup (Q.restrict D.middleSpace) →* D.leviSubgroup :=
  (specialOrthogonalGroupExtendOfIsCompl D.isCompl_span_middleSpace.symm
    D.polar_eq_zero_of_mem_middleSpace).codRestrict D.leviSubgroup fun h ↦
    D.mem_leviSubgroup_iff.mpr fun i ↦ by
    rw [specialOrthogonalGroupExtendOfIsCompl_apply_of_mem _ _ _
      (Submodule.subset_span (Or.inl ⟨i, rfl⟩)), specialOrthogonalGroupExtendOfIsCompl_apply_of_mem
      _ _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))]
    exact ⟨Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton_self _⟩

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` is the extension by the identity of the span of
the $`e_{\pm i}`. -/
private theorem coe_leviMiddle (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) :
    (D.leviMiddle h : specialOrthogonalGroup Q) = specialOrthogonalGroupExtendOfIsCompl
      D.isCompl_span_middleSpace.symm D.polar_eq_zero_of_mem_middleSpace h := by
  rw [leviMiddle, MonoidHom.codRestrict_apply]

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` fixes the span of the $`e_{\pm i}` pointwise.
-/
theorem leviMiddle_apply_of_mem_span (h : specialOrthogonalGroup (Q.restrict D.middleSpace))
    {x : V} (hx : x ∈ Submodule.span K (Set.range D.e ∪ Set.range D.f)) :
    ((D.leviMiddle h : specialOrthogonalGroup Q) : V ≃ₗ[K] V) x = x := by
  rw [coe_leviMiddle]
  exact specialOrthogonalGroupExtendOfIsCompl_apply_of_mem _ _ h hx

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` acts as {lean}`h` on the middle space. -/
theorem leviMiddle_apply_of_mem_middleSpace
    (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) {x : V} (hx : x ∈ D.middleSpace) :
    ((D.leviMiddle h : specialOrthogonalGroup Q) : V ≃ₗ[K] V) x =
      ((h : D.middleSpace ≃ₗ[K] D.middleSpace) ⟨x, hx⟩ : V) := by
  rw [coe_leviMiddle]
  exact specialOrthogonalGroupExtendOfIsCompl_apply_coe _ _ h ⟨x, hx⟩

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` fixes every $`e_i`. -/
theorem leviMiddle_apply_e (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) (i : Fin ℓ) :
    ((D.leviMiddle h : specialOrthogonalGroup Q) : V ≃ₗ[K] V) (D.e i) = D.e i :=
  D.leviMiddle_apply_of_mem_span h (Submodule.subset_span (Or.inl ⟨i, rfl⟩))

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` fixes every $`e_{-i}`. -/
theorem leviMiddle_apply_f (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) (i : Fin ℓ) :
    ((D.leviMiddle h : specialOrthogonalGroup Q) : V ≃ₗ[K] V) (D.f i) = D.f i :=
  D.leviMiddle_apply_of_mem_span h (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- The factor $`\operatorname{SO}(V_{\mathcal{l}})` lies in the kernel of {name}`leviUnits`. -/
@[simp]
theorem leviUnits_leviMiddle (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) :
    D.leviUnits (D.leviMiddle h) = 1 := by
  funext i
  ext
  rw [coe_leviUnits_apply, leviMiddle_apply_e]
  simp

/-- The torus and the factor $`\operatorname{SO}(V_{\mathcal{l}})` of the Levi subgroup commute: on
$`V = \langle e_{\pm i}\rangle \oplus V_\ell` the torus preserves the first summand and fixes the
second, and $`\operatorname{SO}(V_{\mathcal{l}})` the other way round. -/
private theorem commute_leviTorus_leviMiddle (t : Fin ℓ → Kˣ)
    (h : specialOrthogonalGroup (Q.restrict D.middleSpace)) :
    Commute (D.leviTorus t) (D.leviMiddle h) := by
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))
  obtain ⟨s, hs, m, hm, rfl⟩ :=
    Submodule.mem_sup.mp (D.isCompl_span_middleSpace.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hhm := ((h : D.middleSpace ≃ₗ[K] D.middleSpace) ⟨m, hm⟩).property
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_add]
  rw [D.leviMiddle_apply_of_mem_span h hs, D.leviTorus_apply_of_mem_middleSpace t hm,
    D.leviMiddle_apply_of_mem_span h (D.apply_mem_span_of_mem_leviSubgroup (D.leviTorus t) hs),
    D.leviMiddle_apply_of_mem_middleSpace h hm, D.leviTorus_apply_of_mem_middleSpace t hhm]

private theorem injective_noncommCoprod_leviTorus_leviMiddle :
    Function.Injective (D.leviTorus.noncommCoprod D.leviMiddle D.commute_leviTorus_leviMiddle) := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨t, h⟩ hth ↦ ?_
  rw [MonoidHom.noncommCoprod_apply] at hth
  -- Reading off the scalars on the `eᵢ` gives `t = 1`.
  have ht : t = 1 := by
    simpa [D.leviUnits_leviMiddle] using congrArg D.leviUnits hth
  subst ht
  rw [map_one, one_mul] at hth
  have hh : h = 1 := specialOrthogonalGroupExtendOfIsCompl_injective _ _
    ((D.coe_leviMiddle h).symm.trans ((congrArg Subtype.val hth).trans (map_one _).symm))
  rw [hh, Prod.mk_one_one]

private theorem surjective_noncommCoprod_leviTorus_leviMiddle :
    Function.Surjective
      (D.leviTorus.noncommCoprod D.leviMiddle D.commute_leviTorus_leviMiddle) := by
  intro g
  -- Dividing `g` by the torus element with the same scalars leaves an element `k` fixing the `e±ᵢ`.
  set k := (D.leviTorus (D.leviUnits g))⁻¹ * g with hk
  have hk1 : D.leviUnits k = 1 := by simp [hk]
  have hfix : (k : specialOrthogonalGroup Q) ∈ fixingSubgroup (specialOrthogonalGroup Q)
      (Submodule.span K (Set.range D.e ∪ Set.range D.f) : Set V) := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    rw [Subgroup.smul_def, LinearEquiv.smul_def]
    refine LinearMap.eqOn_span (f := ((k : specialOrthogonalGroup Q) : V ≃ₗ[K] V).toLinearMap)
      (g := LinearMap.id) ?_ hx
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [hk1]
  rw [← range_specialOrthogonalGroupExtendOfIsCompl D.isCompl_span_middleSpace.symm
    D.polar_eq_zero_of_mem_middleSpace D.middleSpace_eq_orthogonal_polarBilin.ge] at hfix
  obtain ⟨h, hh⟩ := hfix
  refine ⟨(D.leviUnits g, h), ?_⟩
  rw [MonoidHom.noncommCoprod_apply, Subtype.ext ((D.coe_leviMiddle h).trans hh), hk,
    mul_inv_cancel_left]

/-- *The Levi decomposition.* Over a field, in finite dimension, the Levi subgroup of a Bessel datum
is the direct product
$`\operatorname{GL}_1^{\mathcal{l}} \times \operatorname{SO}(V_{\mathcal{l}})`: the pair $`(t, h)`
corresponds to the transformation scaling $`e_i` by $`t_i` and $`e_{-i}` by $`t_i^{-1}` and acting
as $`h` on the middle space ({forward}`leviUnits_leviSubgroupEquiv`,
{forward}`leviSubgroupEquiv_apply_coe`). -/
noncomputable def leviSubgroupEquiv :
    (Fin ℓ → Kˣ) × specialOrthogonalGroup (Q.restrict D.middleSpace) ≃* D.leviSubgroup :=
  MulEquiv.ofBijective (D.leviTorus.noncommCoprod D.leviMiddle D.commute_leviTorus_leviMiddle)
    ⟨D.injective_noncommCoprod_leviTorus_leviMiddle,
      D.surjective_noncommCoprod_leviTorus_leviMiddle⟩

/-- The Levi decomposition sends $`(t, h)` to the product of the torus element $`t` and the element
$`h` of the factor $`\operatorname{SO}(V_{\mathcal{l}})`. -/
theorem leviSubgroupEquiv_apply
    (p : (Fin ℓ → Kˣ) × specialOrthogonalGroup (Q.restrict D.middleSpace)) :
    D.leviSubgroupEquiv p = D.leviTorus p.1 * D.leviMiddle p.2 :=
  (MulEquiv.ofBijective_apply _ _ p).trans (MonoidHom.noncommCoprod_apply _ _ _ p)

/-- The element of the Levi subgroup attached to $`(t, h)` scales the $`e_i` by the $`t_i`. -/
@[simp]
theorem leviUnits_leviSubgroupEquiv
    (p : (Fin ℓ → Kˣ) × specialOrthogonalGroup (Q.restrict D.middleSpace)) :
    D.leviUnits (D.leviSubgroupEquiv p) = p.1 := by
  rw [leviSubgroupEquiv_apply, map_mul, leviUnits_leviTorus, leviUnits_leviMiddle, mul_one]

/-- The element of the Levi subgroup attached to $`(t, h)` acts as $`h` on the middle space. -/
@[simp]
theorem leviSubgroupEquiv_apply_coe
    (p : (Fin ℓ → Kˣ) × specialOrthogonalGroup (Q.restrict D.middleSpace)) (u : D.middleSpace) :
    ((D.leviSubgroupEquiv p : specialOrthogonalGroup Q) : V ≃ₗ[K] V) u =
      ((p.2 : D.middleSpace ≃ₗ[K] D.middleSpace) u : V) := by
  rw [leviSubgroupEquiv_apply, Subgroup.coe_mul, Subgroup.coe_mul, mul_apply_eq_comp,
    D.leviMiddle_apply_of_mem_middleSpace p.2 u.property,
    D.leviTorus_apply_of_mem_middleSpace _ (Submodule.coe_mem _)]

/-- The first component of the inverse of {name}`leviSubgroupEquiv` reads off the scalars on the
$`e_i`. -/
@[simp]
theorem leviSubgroupEquiv_symm_apply_fst (g : D.leviSubgroup) :
    (D.leviSubgroupEquiv.symm g).1 = D.leviUnits g := by
  rw [← D.leviUnits_leviSubgroupEquiv, MulEquiv.apply_symm_apply]

/-- The second component of the inverse of {name}`leviSubgroupEquiv` is the restriction to the
middle space. -/
@[simp]
theorem coe_leviSubgroupEquiv_symm_apply_snd_apply (g : D.leviSubgroup) (u : D.middleSpace) :
    (((D.leviSubgroupEquiv.symm g).2 : D.middleSpace ≃ₗ[K] D.middleSpace) u : V) =
      ((g : specialOrthogonalGroup Q) : V ≃ₗ[K] V) u := by
  conv_rhs => rw [← D.leviSubgroupEquiv.apply_symm_apply g]
  rw [leviSubgroupEquiv_apply_coe]

end Field

end OrthogonalBesselDatum

end TauCeti
