/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.NormalizedLength
public import TauCeti.Analysis.Normed.Ring.IntegralScalars
public import TauCeti.NumberTheory.ModularForms.ThetaLift.ProjectionDenominator
import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Projection denominators and normalized lengths

Let $`E` be a complex inner product space with a finite basis $`b`, $`\operatorname{place}` (a ring
homomorphism from $`\mathbb{C}` to $`K`) a place with values in an ultrametric normed field,
$`\mathfrak{o}`, the subring {name}`RingHom.integralScalarSubring` of $`\operatorname{place}`, its
valuation ring, $`L = \operatorname{coordinateIntegralSubmodule}(\operatorname{place}, b)` the
lattice of the vectors whose coordinates are integral at $`\operatorname{place}`, $`Z` a
finite-dimensional subspace with orthogonal projection $`pr_Z`, and $`A` a subspace (the admissible
vectors of {name}`TauCeti.ThetaLift.DenominatorLe`). In $`Z` lie the two $`\mathfrak{o}`-lattices
$`L \cap Z` ({forward}`TauCeti.ThetaLift.subspaceIntegralSubmodule`) and $`pr_Z (L \cap A)`
({forward}`TauCeti.ThetaLift.projectedIntegralSubmodule`); both are free, $`L \cap Z` is always
full, and when $`Z \le A` the lattice $`pr_Z (L \cap A)` is full and contains $`L \cap Z`.

An endomorphism $`\Lambda` of $`Z` makes $`\Lambda(pr_Z(y))` integral for every integral $`y \in A`
exactly when it maps $`pr_Z (L \cap A)` into $`L \cap Z`. So the determinant condition of
{name}`TauCeti.ThetaLift.DenominatorLe`, without its condition on pairings, is a bound for the
normalized length $`\operatorname{len}(pr_Z(L \cap A) / (L \cap Z))` of
{name}`Submodule.normalizedLength`. Conversely, if $`n \cdot \langle y', \varphi \rangle` is
integral at $`\operatorname{place}` for every $`\varphi \in L \cap Z` and every $`y'` integral at
every place above $`p`, then a length bound with a correction
$`-\log_{\mathcal{l}} \|\operatorname{place}(n)\|` per dimension of $`Z` gives the whole denominator
bound, through $`\Lambda = n \cdot \hat{e}` for an {forward_lean}`ê` attaining the length.

## Main definitions

* {forward}`TauCeti.ThetaLift.subspaceIntegralSubmodule`: the lattice $`L \cap Z` of $`Z`.
* {forward}`TauCeti.ThetaLift.projectedIntegralSubmodule`: the lattice $`pr_Z (L \cap A)` of $`Z`.

## Main results

* {forward}`TauCeti.ThetaLift.subspaceIntegralSubmodule_le_projectedIntegralSubmodule`: for
  $`Z \le A`, $`L \cap Z \le pr_Z (L \cap A)`.
* {forward}`TauCeti.ThetaLift.exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le`: when
  $`pr_Z (L \cap A)` is a full lattice of $`Z` (for instance $`Z \le A`), for $`1 < \mathcal{l}`,
  some $`\Lambda` with
  $`\exp(-(\dim Z \cdot r) \cdot \beta) \le \|\operatorname{place}(\det \Lambda)\|` makes every
  $`\Lambda(pr_Z(y))`, $`y \in L \cap A`, integral if and only if
  $`\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`.
* {forward}`TauCeti.ThetaLift.DenominatorLe.normalizedLength_mul_log_le`: when $`pr_Z (L \cap A)` is
  a full lattice of $`Z` (for instance $`Z \le A`), for $`1 < \mathcal{l}`, a denominator bound
  $`\beta` gives
  $`\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`.
* {forward}`TauCeti.ThetaLift.denominatorLe_of_normalizedLength_mul_log_le`: when $`pr_Z (L \cap A)`
  is a full lattice of $`Z` (for instance $`Z \le A`), for $`1 < \mathcal{l}` and $`n \ne 0` such
  that $`n \cdot \langle y', \varphi \rangle` is integral at $`\operatorname{place}` for
  $`\varphi \in L \cap Z` and $`y'` integral at every place above $`p`,
  $`(\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) - \dim Z \cdot \log_{\mathcal{l}} \|\operatorname{place}(n)\|) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`
  gives the denominator bound $`\beta`;
  {forward (full := TauCeti.ThetaLift.denominatorLe_of_normalizedLength_top_mul_log_le)}`denominatorLe_of_normalizedLength_top_mul_log_le`
  is the same with the larger length $`\operatorname{len}(pr_Z(L) / (L \cap Z))` and no full-lattice
  hypothesis.

## References

The denominator bound is {name}`TauCeti.ThetaLift.DenominatorLe`, whose statement follows the
source's definition New.Selmer.DenominatorLe in the folder grh of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti.ThetaLift

variable {ι E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Lattices

section Definitions

variable [SeminormedRing K] [NormOneClass K] [IsUltrametricDist K]
  (place : ℂ →+* K) (b : Basis ι ℂ E) (Z A : Submodule ℂ E)

/-- The lattice $`L \cap Z` of the subspace {lean}`Z`: the vectors of {lean}`Z` whose coordinates in
{lean}`b` are integral at {lean}`place`, as a module over the integral scalars of {lean}`place`. -/
noncomputable def subspaceIntegralSubmodule : Submodule place.integralScalarSubring Z :=
  (coordinateIntegralSubmodule place b).comap (Z.subtype.restrictScalars _)

/-- The lattice $`pr_Z (L \cap A)` of the subspace {lean}`Z`: the orthogonal projections to
{lean}`Z` of the vectors of {lean}`A` whose coordinates in {lean}`b` are integral at {lean}`place`.
-/
noncomputable def projectedIntegralSubmodule [Z.HasOrthogonalProjection] :
    Submodule place.integralScalarSubring Z :=
  (coordinateIntegralSubmodule place b ⊓ A.restrictScalars _).map
    ((Z.orthogonalProjectionOnto : E →ₗ[ℂ] Z).restrictScalars _)

variable {place b Z A}

/-- A vector of {lean}`Z` lies in $`L \cap Z` when its coordinates are integral at {lean}`place`. -/
@[simp]
theorem mem_subspaceIntegralSubmodule {z : Z} :
    z ∈ subspaceIntegralSubmodule place b Z ↔ IsCoordinateIntegralAt place b (z : E) :=
  mem_coordinateIntegralSubmodule

variable [Z.HasOrthogonalProjection]

/-- A vector of {lean}`Z` lies in $`pr_Z (L \cap A)` when it is the projection of a vector of
{lean}`A` whose coordinates are integral at {lean}`place`. -/
@[simp]
theorem mem_projectedIntegralSubmodule {z : Z} :
    z ∈ projectedIntegralSubmodule place b Z A ↔
      ∃ y, IsCoordinateIntegralAt place b y ∧ y ∈ A ∧ Z.orthogonalProjectionOnto y = z := by
  simp [projectedIntegralSubmodule, and_assoc]

/-- The lattice $`pr_Z (L \cap A)` grows with {lean}`A`. -/
theorem projectedIntegralSubmodule_mono {A' : Submodule ℂ E} (h : A ≤ A') :
    projectedIntegralSubmodule place b Z A ≤ projectedIntegralSubmodule place b Z A' :=
  Submodule.map_mono (inf_le_inf_left _ (Submodule.restrictScalars_mono _ h))

/-- For $`Z \le A`, $`L \cap Z \le pr_Z (L \cap A)`, since every vector of {lean}`Z` is its own
projection. -/
theorem subspaceIntegralSubmodule_le_projectedIntegralSubmodule (hZA : Z ≤ A) :
    subspaceIntegralSubmodule place b Z ≤ projectedIntegralSubmodule place b Z A :=
  Submodule.comap_subtype_le_map_inf_of_le hZA _
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

/-- An endomorphism {lean}`Λ` of {lean}`Z` maps $`pr_Z (L \cap A)` into $`L \cap Z` exactly when
$`\Lambda(pr_Z(y))` is integral at {lean}`place` for every $`y \in A` integral at {lean}`place`. -/
theorem forall_mem_projectedIntegralSubmodule_iff {Λ : Module.End ℂ Z} :
    (∀ x ∈ projectedIntegralSubmodule place b Z A, Λ x ∈ subspaceIntegralSubmodule place b Z) ↔
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ A →
        ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b := by
  simp only [mem_projectedIntegralSubmodule, mem_subspaceIntegralSubmodule,
    mem_coordinateIntegralLattice]
  exact ⟨fun h y hy hyA ↦ h _ ⟨y, hy, hyA, rfl⟩, fun h _ ⟨y, hy, hyA, hz⟩ ↦ hz ▸ h y hy hyA⟩

end Definitions

variable [NormedField K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
  {Z A : Submodule ℂ E} [Finite ι]

/-- For a finite basis, $`L \cap Z` is a full lattice of {lean}`Z`. -/
instance isFullLattice_subspaceIntegralSubmodule :
    (subspaceIntegralSubmodule place b Z).IsFullLattice ℂ := by
  unfold subspaceIntegralSubmodule
  infer_instance

/-- For a finite basis, $`L \cap Z` is a free module over the integral scalars. -/
instance free_subspaceIntegralSubmodule :
    Module.Free place.integralScalarSubring (subspaceIntegralSubmodule place b Z) :=
  Submodule.IsLattice.free_of_valuationRing ℂ _

variable [Z.HasOrthogonalProjection]

/-- For a finite basis, $`pr_Z (L \cap A)` is a free module over the integral scalars. -/
instance free_projectedIntegralSubmodule :
    Module.Free place.integralScalarSubring (projectedIntegralSubmodule place b Z A) :=
  have := Module.IsTorsionFree.trans_faithfulSMul place.integralScalarSubring ℂ Z
  Submodule.free_of_fg_of_valuationRing <|
    (Submodule.fg_inf_restrictScalars_of_valuationRing
      (Submodule.IsLattice.fg ℂ (coordinateIntegralSubmodule place b)) A).map _

/-- For a finite basis and $`Z \le A`, $`pr_Z (L \cap A)` is a full lattice of {lean}`Z`. -/
theorem isFullLattice_projectedIntegralSubmodule (hZA : Z ≤ A) :
    (projectedIntegralSubmodule place b Z A).IsFullLattice ℂ :=
  Submodule.isFullLattice_map_orthogonalProjectionOnto_inf _ hZA

/-- For a finite basis, $`pr_Z L` is a full lattice of {lean}`Z`. -/
instance isFullLattice_projectedIntegralSubmodule_top :
    (projectedIntegralSubmodule place b Z ⊤).IsFullLattice ℂ :=
  isFullLattice_projectedIntegralSubmodule le_top

end Lattices

variable [NormedField K] [IsUltrametricDist K] {place : ℂ →+* K} {b : Basis ι ℂ E}
  {Z A : Submodule ℂ E} [Finite ι]

/-- Let $`1 < \mathcal{l}` and suppose $`pr_Z (L \cap A)` is a full lattice of {lean}`Z` (for
instance $`Z \le A`). Some endomorphism $`\Lambda` of {lean}`Z` with
$`\exp(-(\dim Z \cdot r) \cdot \beta) \le \|\operatorname{place}(\det \Lambda)\|` makes
$`\Lambda(pr_Z(y))` integral at {lean}`place` for every $`y \in A` integral at {lean}`place` if and
only if
$`\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`.
-/
theorem exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le [Z.HasOrthogonalProjection]
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {ℓ : ℕ} (hℓ : 1 < ℓ)
    (r : ℕ) (β : ℝ) :
    (∃ Λ : Module.End ℂ Z,
      Real.exp (-((finrank ℂ Z * r : ℕ) : ℝ) * β) ≤ ‖place (LinearMap.det Λ)‖ ∧
      ∀ y ∈ coordinateIntegralLattice place b, y ∈ A →
        ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ coordinateIntegralLattice place b) ↔
      Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
        (subspaceIntegralSubmodule place b Z) ℓ * Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β := by
  rw [← Submodule.exists_exp_neg_le_norm_det_iff hℓ]
  simp only [neg_mul, ← forall_mem_projectedIntegralSubmodule_iff, and_comm]

variable {p : ℕ} [Fact p.Prime] [FiniteDimensional ℂ Z]

/-- If the projection to {lean}`Z` has denominator at most {lean}`β` at {lean}`place` and
$`pr_Z (L \cap A)` is a full lattice of {lean}`Z` (for instance $`Z \le A`), then
$`\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`
for every $`1 < \mathcal{l}`. -/
theorem DenominatorLe.normalizedLength_mul_log_le
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b Z A r β) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ * Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β := by
  obtain ⟨Λ, hdet, hΛ⟩ := denominatorLe_def.mp h
  exact (exists_exp_neg_le_norm_det_iff_normalizedLength_mul_log_le hℓ r β).1
    ⟨Λ, hdet, fun y hy hyA ↦ (hΛ y hy hyA).1⟩

/-- Let $`1 < \mathcal{l}`, $`pr_Z (L \cap A)` a full lattice of {lean}`Z` (for instance
$`Z \le A`), and $`n \ne 0` a natural number such that
$`\|\operatorname{place}(n \cdot \langle y', \varphi \rangle)\| \le 1` for every $`\varphi \in Z`
integral at {lean}`place` and every $`y'` integral at every place above {lean}`p`. If
$`(\operatorname{len}(pr_Z(L \cap A) / (L \cap Z)) - \dim Z \cdot \log_{\mathcal{l}} \|\operatorname{place}(n)\|) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`,
then the projection to {lean}`Z` has denominator at most {lean}`β` at {lean}`place`. -/
theorem denominatorLe_of_normalizedLength_mul_log_le
    [(projectedIntegralSubmodule place b Z A).IsFullLattice ℂ] {ℓ : ℕ} (hℓ : 1 < ℓ) {n : ℕ}
    (hn : n ≠ 0) (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ φ ∈ coordinateIntegralLattice place b, φ ∈ Z → ‖place (n * ⟪y', φ⟫_ℂ)‖ ≤ 1)
    {r : ℕ} {β : ℝ}
    (hlen : (Submodule.normalizedLength place (projectedIntegralSubmodule place b Z A)
      (subspaceIntegralSubmodule place b Z) ℓ - finrank ℂ Z * Real.logb ℓ ‖place n‖) *
        Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β) :
    DenominatorLe p place b Z A r β := by
  set N := projectedIntegralSubmodule place b Z A
  set M := subspaceIntegralSubmodule place b Z
  -- `Λ` maps `N` into `M` and attains the determinant norm of the two lattices.
  obtain ⟨Λ, hΛ, hdet⟩ := (Submodule.exists_le_norm_det_iff_le_latticeDetNorm (N := N)
    (M := M)).2 le_rfl
  have hn0 : 0 < ‖place n‖ := norm_pos_iff.2 ((map_ne_zero place).2 (Nat.cast_ne_zero.2 hn))
  have hn1 : ‖place n‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K n
  refine denominatorLe_def.mpr ⟨(n : ℂ) • Λ, ?_, fun y hy hyA ↦ ?_⟩
  · rw [LinearMap.det_smul, map_mul, norm_mul, map_pow, norm_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdet (by positivity))
    rw [← Real.le_log_iff_exp_le (by positivity [Submodule.latticeDetNorm_pos (N := N) (M := M)]),
      Real.log_mul (by positivity) Submodule.latticeDetNorm_pos.ne', Real.log_pow]
    have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ)
    rw [sub_mul, Submodule.normalizedLength_mul_log hℓ, mul_assoc, Real.logb,
      div_mul_cancel₀ _ hlog.ne'] at hlen
    linarith
  · have hmem := forall_mem_projectedIntegralSubmodule_iff.mp hΛ y hy hyA
    rw [LinearMap.smul_apply, Submodule.coe_smul]
    refine ⟨smul_mem_coordinateIntegralLattice (by simpa using hn1) hmem, fun y' hy' ↦ ?_⟩
    rw [inner_smul_right]
    exact hpair y' hy' _ hmem (Submodule.coe_mem _)

/-- Let $`1 < \mathcal{l}` and $`n \ne 0` a natural number such that
$`\|\operatorname{place}(n \cdot \langle y', \varphi \rangle)\| \le 1` for every $`\varphi \in Z`
integral at {lean}`place` and every $`y'` integral at every place above {lean}`p`. If
$`(\operatorname{len}(pr_Z(L) / (L \cap Z)) - \dim Z \cdot \log_{\mathcal{l}} \|\operatorname{place}(n)\|) \cdot \log \mathcal{l} \le \dim Z \cdot r \cdot \beta`,
then the projection to {lean}`Z` has denominator at most {lean}`β` at {lean}`place`, for every
admissible subspace {lean}`A`. -/
theorem denominatorLe_of_normalizedLength_top_mul_log_le {ℓ : ℕ} (hℓ : 1 < ℓ) {n : ℕ}
    (hn : n ≠ 0) (hpair : ∀ y', IsCoordinateIntegralEverywhere p b y' →
      ∀ φ ∈ coordinateIntegralLattice place b, φ ∈ Z → ‖place (n * ⟪y', φ⟫_ℂ)‖ ≤ 1)
    {r : ℕ} {β : ℝ}
    (hlen : (Submodule.normalizedLength place (projectedIntegralSubmodule place b Z ⊤)
      (subspaceIntegralSubmodule place b Z) ℓ - finrank ℂ Z * Real.logb ℓ ‖place n‖) *
        Real.log ℓ ≤ (finrank ℂ Z * r : ℕ) * β) :
    DenominatorLe p place b Z A r β :=
  (denominatorLe_of_normalizedLength_mul_log_le hℓ hn hpair hlen).restrict_admissible le_top

end TauCeti.ThetaLift
