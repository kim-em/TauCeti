/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized length of two lattices at a place

Let $`\operatorname{place}` from $`K` to $`F` be a ring homomorphism into an ultrametric seminormed
ring with $`\|1\| = 1`, and $`\mathfrak{o}` ({name}`RingHom.integralScalarSubring` of
$`\operatorname{place}`) the subring of the $`x \in K` with $`\|\operatorname{place}(x)\| \le 1`.
For two free full $`\mathfrak{o}`-lattices $`N`, $`M` in a
$`K`-module $`V`, every $`\mathfrak{o}`-linear equivalence $`e : N \simeq M` extends to a
$`K`-linear automorphism {forward_lean}`ê` of $`V`, and $`\|\operatorname{place}(\det \hat{e})\|`
does not depend on $`e`. This is {forward}`Submodule.latticeDetNorm` of $`\operatorname{place}`,
$`N` and $`M`; in bases of $`N` and $`M` it is the norm at $`\operatorname{place}` of the
determinant of the matrix expressing the basis of $`M` in the basis of $`N`. For a natural number
$`\mathcal{l}` (a prime in applications), the _normalized length_ is
$`\operatorname{len}(N/M) = -\log_{\mathcal{l}} \|\operatorname{place}(\det \hat{e})\|`
({forward}`Submodule.normalizedLength`).

When $`\mathfrak{o}` is a valuation ring that is not discrete (for instance for a place of
$`\mathbb{C}` above $`\mathcal{l}`), the quotient $`N / M` of lattices $`M \le N` usually has
infinite length as an $`\mathfrak{o}`-module, so the module-length index
{name (scope := "TauCeti.Algebra.Module.Lattice.LengthIndex")}`Submodule.lengthIndex`, which is
meant for Noetherian rings of dimension at most one, does not measure it; the normalized length
does.

Everything rests on one comparison: if a $`K`-linear endomorphism $`\Lambda` of $`V` maps $`N` into
$`M`, then $`\det \Lambda = \det \hat{e} \cdot r` with $`r \in \mathfrak{o}`
({name}`LinearEquiv.exists_det_eq_det_extendOfIsFullLattice_mul` in
{module}`TauCeti.Algebra.Module.Lattice`), so
$`\|\operatorname{place}(\det \Lambda)\| \le \|\operatorname{place}(\det \hat{e})\|`, and
{forward_lean}`Λ = ê` attains the bound.

## Main definitions

* {forward}`Submodule.latticeDetNorm`: the norm at $`\operatorname{place}` of the determinant of the
  change of lattices.
* {forward}`Submodule.normalizedLength`: the normalized length
  $`\operatorname{len}(N/M) = -\log_{\mathcal{l}}` of that norm.

## Main statements

* {forward}`Submodule.latticeDetNorm_eq`: the norm may be computed with any equivalence
  $`N \simeq M`, and {forward}`Submodule.latticeDetNorm_eq_norm_det_toMatrix` with any bases of $`N`
  and $`M`.
* {forward}`Submodule.latticeDetNorm_mul_latticeDetNorm`,
  {forward}`Submodule.normalizedLength_add_normalizedLength`: for a multiplicative norm,
  multiplicativity of the norm and additivity of the length along three lattices, with no inclusion
  among them.
* {forward}`Submodule.latticeDetNorm_anti_left`, {forward}`Submodule.normalizedLength_mono_left`:
  for $`N \le P`,
  $`\operatorname{latticeDetNorm}(\operatorname{place}, P, M) \le \operatorname{latticeDetNorm}(\operatorname{place}, N, M)`
  and $`\operatorname{len}(N/M) \le \operatorname{len}(P/M)`; with
  {forward}`Submodule.normalizedLength_nonneg`, $`\operatorname{len}(N/M) \ge 0` for $`M \le N`.
* {forward}`Submodule.exists_le_norm_det_iff_le_latticeDetNorm`: some $`\Lambda` mapping $`N` into
  $`M` has $`c \le \|\operatorname{place}(\det \Lambda)\|` if and only if
  $`c \le \operatorname{latticeDetNorm}(\operatorname{place}, N, M)`;
  {forward}`Submodule.exists_exp_neg_le_norm_det_iff`: for $`1 < \mathcal{l}` and real $`t`, some
  $`\Lambda` mapping $`N` into $`M` has $`\exp(-t) \le \|\operatorname{place}(\det \Lambda)\|` if
  and only if $`\operatorname{len}(N/M) \cdot \log \mathcal{l} \le t`.

## References

The determinant condition $`\exp(-t) \le \|\operatorname{place}(\det \Lambda)\|` on an endomorphism
$`\Lambda` clearing denominators is the one of the denominator bound
{name (scope := "TauCeti.NumberTheory.ModularForms.ThetaLift.ProjectionDenominator")}`TauCeti.ThetaLift.DenominatorLe`
of a projection, from the folder
[grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Module

namespace Submodule

variable {K F V : Type*} [CommRing K] [SeminormedRing F] [NormOneClass F] [IsUltrametricDist F]
  [AddCommGroup V] [Module K V] {place : K →+* F}
  {N M P : Submodule place.integralScalarSubring V} [N.IsFullLattice K] [M.IsFullLattice K]
  [P.IsFullLattice K] [Module.Free place.integralScalarSubring N]
  [Module.Free place.integralScalarSubring M] [Module.Free place.integralScalarSubring P]

omit [Module.Free place.integralScalarSubring M] in
/-- If {lean}`Λ` maps {lean}`N` into {lean}`M`, then
$`\|\operatorname{place}(\det \Lambda)\| \le \|\operatorname{place}(\det \hat{e})\|` for the
extension {forward_lean}`ê` of any equivalence $`N \simeq M`. -/
private theorem norm_det_le_norm_det_extendOfIsFullLattice
    (e : N ≃ₗ[place.integralScalarSubring] M) {Λ : V →ₗ[K] V} (hΛ : ∀ x ∈ N, Λ x ∈ M) :
    ‖place (LinearMap.det Λ)‖ ≤
      ‖place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V))‖ := by
  obtain ⟨r, hr⟩ := e.exists_det_eq_det_extendOfIsFullLattice_mul hΛ
  rw [hr, map_mul]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact RingHom.mem_integralScalarSubring.mp r.property

variable (place N M) in
/-- The *determinant norm* of two free full lattices {lean}`N`, {lean}`M` over the integral scalars
$`\mathfrak{o}` = {lean}`place.integralScalarSubring`: the norm
$`\|\operatorname{place}(\det \hat{e})\|` of the determinant of the extension
{forward_lean}`ê` of an $`\mathfrak{o}`-linear equivalence $`N \simeq M` to a
{lean}`K`-linear automorphism of {lean}`V`. It does not depend on the equivalence
({forward}`Submodule.latticeDetNorm_eq`), and is the norm of the determinant of the matrix
expressing a basis of {lean}`M` in a basis of {lean}`N`
({forward}`Submodule.latticeDetNorm_eq_norm_det_toMatrix`). -/
noncomputable def latticeDetNorm : ℝ :=
  ‖place (LinearMap.det ((nonempty_linearEquiv_of_isFullLattice K N M).some.extendOfIsFullLattice
    (K := K) : V →ₗ[K] V))‖

/-- The determinant norm may be computed with any equivalence $`e : N \simeq M`. -/
theorem latticeDetNorm_eq (e : N ≃ₗ[place.integralScalarSubring] M) :
    latticeDetNorm place N M =
      ‖place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V))‖ := by
  set e' := (nonempty_linearEquiv_of_isFullLattice K N M).some
  exact le_antisymm
    (norm_det_le_norm_det_extendOfIsFullLattice e fun _ ↦ e'.extendOfIsFullLattice_apply_mem)
    (norm_det_le_norm_det_extendOfIsFullLattice e' fun _ ↦ e.extendOfIsFullLattice_apply_mem)

/-- In bases {lean}`bN` of {lean}`N` and {lean}`bM` of {lean}`M`, the determinant norm is the norm
at {lean}`place` of the determinant of the matrix expressing {lean}`bM` in {lean}`bN`. -/
theorem latticeDetNorm_eq_norm_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bN : Basis ι place.integralScalarSubring N) (bM : Basis ι place.integralScalarSubring M) :
    latticeDetNorm place N M =
      ‖place ((bN.extendOfIsFullLattice K).toMatrix (bM.extendOfIsFullLattice K)).det‖ := by
  set e := bN.equiv bM (Equiv.refl ι)
  have h : ⇑(bM.extendOfIsFullLattice K) =
      (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V) ∘ bN.extendOfIsFullLattice K := by
    ext i
    simp [e, Basis.extendOfIsFullLattice_apply]
  rw [latticeDetNorm_eq e, ← Basis.det_apply, h, Basis.det_comp, Basis.det_self, mul_one]

/-- The determinant norm of a lattice with itself is $`1`. -/
@[simp]
theorem latticeDetNorm_self : latticeDetNorm place N N = 1 := by
  simp [latticeDetNorm_eq (LinearEquiv.refl _ N)]

/-- In the zero module the determinant norm is $`1`. -/
@[simp]
theorem latticeDetNorm_eq_one_of_subsingleton [Subsingleton V] :
    latticeDetNorm place N M = 1 := by
  simp [latticeDetNorm_eq (nonempty_linearEquiv_of_isFullLattice K N M).some,
    LinearMap.det_eq_one_of_subsingleton]

/-- *Clearing bound.* A {lean}`K`-linear endomorphism {lean}`Λ` of {lean}`V` mapping {lean}`N` into
{lean}`M` has {lean}`‖place (LinearMap.det Λ)‖ ≤ latticeDetNorm place N M`. -/
theorem norm_det_le_latticeDetNorm {Λ : V →ₗ[K] V} (hΛ : ∀ x ∈ N, Λ x ∈ M) :
    ‖place (LinearMap.det Λ)‖ ≤ latticeDetNorm place N M := by
  rw [latticeDetNorm_eq (nonempty_linearEquiv_of_isFullLattice K N M).some]
  exact norm_det_le_norm_det_extendOfIsFullLattice _ hΛ

/-- *Clearing denominators, attained.* Some {lean}`K`-linear endomorphism $`\Lambda` of {lean}`V`
maps {lean}`N` into {lean}`M` with $`c \le \|\operatorname{place}(\det \Lambda)\|` if and only if
{lean}`c ≤ latticeDetNorm place N M`. -/
theorem exists_le_norm_det_iff_le_latticeDetNorm {c : ℝ} :
    (∃ Λ : V →ₗ[K] V, (∀ x ∈ N, Λ x ∈ M) ∧ c ≤ ‖place (LinearMap.det Λ)‖) ↔
      c ≤ latticeDetNorm place N M := by
  refine ⟨fun ⟨Λ, hΛ, hc⟩ ↦ hc.trans (norm_det_le_latticeDetNorm hΛ), fun hc ↦ ?_⟩
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  exact ⟨e.extendOfIsFullLattice (K := K), fun _ ↦ e.extendOfIsFullLattice_apply_mem,
    (latticeDetNorm_eq e).ge.trans' hc⟩

/-- Enlarging the first lattice decreases the determinant norm: for $`N \le P`,
{lean}`latticeDetNorm place P M ≤ latticeDetNorm place N M`. -/
theorem latticeDetNorm_anti_left (h : N ≤ P) :
    latticeDetNorm place P M ≤ latticeDetNorm place N M := by
  set e := (nonempty_linearEquiv_of_isFullLattice K P M).some
  rw [latticeDetNorm_eq e]
  exact norm_det_le_latticeDetNorm fun _ hx ↦ e.extendOfIsFullLattice_apply_mem (h hx)

/-- Enlarging the second lattice increases the determinant norm: for $`M \le P`,
{lean}`latticeDetNorm place N M ≤ latticeDetNorm place N P`. -/
theorem latticeDetNorm_mono_right (h : M ≤ P) :
    latticeDetNorm place N M ≤ latticeDetNorm place N P := by
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  rw [latticeDetNorm_eq e]
  exact norm_det_le_latticeDetNorm fun _ hx ↦ h (e.extendOfIsFullLattice_apply_mem hx)

/-- For $`M \le N`, the determinant norm of {lean}`N` and {lean}`M` is at most $`1`. -/
theorem latticeDetNorm_le_one (h : M ≤ N) : latticeDetNorm place N M ≤ 1 :=
  (latticeDetNorm_anti_left h).trans_eq latticeDetNorm_self

/-- The determinant norm is positive. -/
theorem latticeDetNorm_pos : 0 < latticeDetNorm place N M := by
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  rw [latticeDetNorm_eq e]
  -- The determinant `d` of `ê` has an inverse `d'`, and `1 ≤ ‖place d‖ * ‖place d'‖`.
  have h := norm_mul_le (place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V)))
    (place (LinearMap.det ((e.extendOfIsFullLattice (K := K)).symm : V →ₗ[K] V)))
  rw [← map_mul, LinearEquiv.det_mul_det_symm, map_one, norm_one] at h
  refine (norm_nonneg _).lt_of_ne fun h0 ↦ ?_
  rw [← h0, zero_mul] at h
  exact one_pos.not_ge h

variable (place N M) in
/-- The *normalized length*
$`\operatorname{len}(N/M) = -\log_{\mathcal{l}}(\operatorname{latticeDetNorm}(\operatorname{place}, N, M))`
of two free full lattices over the integral scalars of {lean}`place`, for a base {lean}`ℓ` (a prime
in applications). For $`M \le N` it is nonnegative ({forward}`Submodule.normalizedLength_nonneg`).
-/
noncomputable def normalizedLength (ℓ : ℕ) : ℝ :=
  -Real.logb ℓ (latticeDetNorm place N M)

/-- The defining formula of {name}`Submodule.normalizedLength`. -/
theorem normalizedLength_def (ℓ : ℕ) :
    normalizedLength place N M ℓ = -Real.logb ℓ (latticeDetNorm place N M) := by
  rw [normalizedLength]

/-- The normalized length of a lattice in itself is $`0`. -/
@[simp]
theorem normalizedLength_self (ℓ : ℕ) : normalizedLength place N N ℓ = 0 := by
  simp [normalizedLength_def]

/-- A smaller determinant norm gives a larger normalized length: if
{lean}`latticeDetNorm place N' M' ≤ latticeDetNorm place N M`, then
$`\operatorname{len}(N/M) \le \operatorname{len}(N'/M')`, for every $`\mathcal{l} : \mathbb{N}`. -/
theorem normalizedLength_le_of_latticeDetNorm_le {N' M' : Submodule place.integralScalarSubring V}
    [N'.IsFullLattice K] [M'.IsFullLattice K] [Module.Free place.integralScalarSubring N']
    [Module.Free place.integralScalarSubring M'] (ℓ : ℕ)
    (h : latticeDetNorm place N' M' ≤ latticeDetNorm place N M) :
    normalizedLength place N M ℓ ≤ normalizedLength place N' M' ℓ := by
  simpa only [normalizedLength_def, neg_le_neg_iff, Real.logb] using
    div_le_div_of_nonneg_right (Real.log_le_log latticeDetNorm_pos h) (Real.log_natCast_nonneg ℓ)

/-- *Monotonicity.* For full lattices $`N \le P` and any {lean}`M`,
$`\operatorname{len}(N/M) \le \operatorname{len}(P/M)`; for $`M \le N \le P` this compares the
lengths of $`N / M \subseteq P / M`. -/
theorem normalizedLength_mono_left (ℓ : ℕ) (h : N ≤ P) :
    normalizedLength place N M ℓ ≤ normalizedLength place P M ℓ :=
  normalizedLength_le_of_latticeDetNorm_le ℓ (latticeDetNorm_anti_left h)

/-- *Antitonicity.* For full lattices $`M \le P` and any {lean}`N`,
$`\operatorname{len}(N/P) \le \operatorname{len}(N/M)`. -/
theorem normalizedLength_anti_right (ℓ : ℕ) (h : M ≤ P) :
    normalizedLength place N P ℓ ≤ normalizedLength place N M ℓ :=
  normalizedLength_le_of_latticeDetNorm_le ℓ (latticeDetNorm_mono_right h)

/-- For $`M \le N`, the normalized length $`\operatorname{len}(N/M)` is nonnegative. -/
theorem normalizedLength_nonneg (ℓ : ℕ) (h : M ≤ N) : 0 ≤ normalizedLength place N M ℓ :=
  (normalizedLength_self (N := M) ℓ).symm.trans_le (normalizedLength_mono_left ℓ h)

/-- For $`1 < \mathcal{l}`,
$`\operatorname{len}(N/M) \cdot \log \mathcal{l} = -\log(\operatorname{latticeDetNorm}(\operatorname{place}, N, M))`.
-/
theorem normalizedLength_mul_log {ℓ : ℕ} (hℓ : 1 < ℓ) :
    normalizedLength place N M ℓ * Real.log ℓ = -Real.log (latticeDetNorm place N M) := by
  have hlog : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast hℓ)).ne'
  rw [normalizedLength_def, ← Real.log_div_log, neg_mul, div_mul_cancel₀ _ hlog]

/-- *Clearing denominators, in lengths.* For $`1 < \mathcal{l}` and a real {lean}`t`, some
{lean}`K`-linear endomorphism $`\Lambda` of {lean}`V` maps {lean}`N` into {lean}`M` with
$`\exp(-t) \le \|\operatorname{place}(\det \Lambda)\|` if and only if
$`\operatorname{len}(N/M) \cdot \log \mathcal{l} \le t`.
-/
theorem exists_exp_neg_le_norm_det_iff {ℓ : ℕ} (hℓ : 1 < ℓ) {t : ℝ} :
    (∃ Λ : V →ₗ[K] V, (∀ x ∈ N, Λ x ∈ M) ∧ Real.exp (-t) ≤ ‖place (LinearMap.det Λ)‖) ↔
      normalizedLength place N M ℓ * Real.log ℓ ≤ t := by
  rw [exists_le_norm_det_iff_le_latticeDetNorm (place := place) (N := N) (M := M),
    ← Real.le_log_iff_exp_le latticeDetNorm_pos, normalizedLength_mul_log hℓ]
  exact _root_.neg_le

variable [NormMulClass F]

/-- *Multiplicativity.* For a multiplicative norm and free full lattices {lean}`N`, {lean}`M`,
{lean}`P`, with no inclusion among them,
{lean}`latticeDetNorm place N M * latticeDetNorm place M P = latticeDetNorm place N P`. -/
theorem latticeDetNorm_mul_latticeDetNorm :
    latticeDetNorm place N M * latticeDetNorm place M P = latticeDetNorm place N P := by
  set e₁ := (nonempty_linearEquiv_of_isFullLattice K N M).some
  set e₂ := (nonempty_linearEquiv_of_isFullLattice K M P).some
  rw [latticeDetNorm_eq e₁, latticeDetNorm_eq e₂, latticeDetNorm_eq (e₁.trans e₂),
    LinearEquiv.extendOfIsFullLattice_trans]
  simp only [LinearEquiv.coe_trans, LinearMap.det_comp, map_mul, norm_mul, mul_comm]

/-- *Additivity.* For a multiplicative norm and free full lattices {lean}`N`, {lean}`M`, {lean}`P`,
with no inclusion among them,
$`\operatorname{len}(N/M) + \operatorname{len}(M/P) = \operatorname{len}(N/P)`. -/
theorem normalizedLength_add_normalizedLength (ℓ : ℕ) :
    normalizedLength place N M ℓ + normalizedLength place M P ℓ = normalizedLength place N P ℓ := by
  simp only [normalizedLength_def]
  rw [← latticeDetNorm_mul_latticeDetNorm (N := N) (M := M) (P := P),
    Real.logb_mul latticeDetNorm_pos.ne' latticeDetNorm_pos.ne', neg_add]

end Submodule
