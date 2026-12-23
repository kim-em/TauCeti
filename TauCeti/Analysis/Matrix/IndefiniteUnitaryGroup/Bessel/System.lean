/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Algebra.Group.Units.UnitOrOne
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Cut.Pair
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.SchurBound
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.MeasureTheory.Integral.SieveSystem
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
import TauCeti.RepresentationTheory.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Local bounds and Bessel systems

Let $`G` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` with
$`\varrho` hyperbolic planes, $`n = \varrho + 1`, $`k = \#\kappa` and
$`r = \#\operatorname{BesselIndex}(\varrho, \kappa) = k + 2 \varrho + 1`.

The *orbital integral* of $`W : G \to \mathbb{C}^I` at $`\gamma` is the tensor
$`\int W(y) \otimes W(\gamma^{-1} y)^* \, d\mu(y)`, with coordinates
$`\int W_i(y) \operatorname{conj}(W_j(\gamma^{-1} y)) \, d\mu(y)`
({forward}`TauCeti.besselOrbitalIntegral`). Its *normalisation* at a fixer $`\sigma` of the
hyperbolic basis and a sequence $`p` of units is the tensor at $`\gamma = w_p \sigma`, for the Weyl
element $`w_p`, times an explicit constant ({forward}`TauCeti.besselNormalizedOrbitalIntegral`).

*Local bounds* of $`W^{\flat}` ({forward}`TauCeti.HasLocalBounds`) are forms $`J(i, p, q)` that form
a sieve system ({name}`TauCeti.SieveSystem`) over $`\mathbb{C}` and whose top form is the inner
product of the normalised orbital integrals at $`p` and $`q` when
$`p_{\varrho} = q_{\varrho} = h(z, \sigma z)`.

A *Bessel system* with parameters $`(b, f)` ({forward}`TauCeti.BesselSystem`) is a cut pair
$`(W, W^{\flat})` of continuous functions with values in $`\mathbb{C}^I` of an irreducible type,
such that $`W` has the Schur bound $`(P, \#I/\deg)` for every $`P \ge b^5`, $`8 r \le b`, and
$`W^{\flat}` has local bounds with degree {forward (full := TauCeti.BesselSystem.deg)}`deg`.

## Main definitions

* {forward_lean (ns := TauCeti)}`besselOrbitalIntegral μ W γ`: the orbital integral.
* {forward}`TauCeti.besselOpenCellConstant`, {forward}`TauCeti.besselScaledVolumeRatio`: the
  constants $`c_G` and $`\Theta`.
* {forward}`TauCeti.besselHeadWeight`, {forward}`TauCeti.besselHeadWeights`,
  {forward}`TauCeti.besselDampedPower`: the weights $`w`, $`\Lambda_i` and the function
  $`\mathcal{l}_j(t) = t^j \min(1, t)^6`.
* {forward_lean (ns := TauCeti)}`besselNormalizedOrbitalIntegral ϱ N μ W σ p`: the normalised
  orbital integral.
* {forward}`TauCeti.HasLocalBounds`: local bounds for $`W` with degree $`\mathrm{deg}`;
  {forward}`TauCeti.BesselSystem`: Bessel systems with parameters $`(b, f)`.

## Main results

* {forward}`TauCeti.BesselSystem.ext`: Bessel systems with the same index set, functions, degree and
  type are equal.
* {forward}`TauCeti.BesselSystem.nonempty`, {forward}`TauCeti.BesselSystem.eight_le`: the index set
  is nonempty, and $`8 \le b`.

## Implementation notes

The Haar measure $`\mu` of $`G` and the quotient measure $`\mu_q` of $`U \backslash G` are
parameters, as in {name}`TauCeti.HasSchurBound` and {name}`TauCeti.IsCutPair`. The type takes values
in linear isometries of $`\mathbb{C}^I`; its irreducibility is Mathlib's
{name}`Representation.IsIrreducible` for the attached continuous representation, as in the
orthonormality theorems for Bessel functions such as
{name (scope := "TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Orthonormality")}`TauCeti.IsBesselFunction.integral_rankOne_eq_smul_id`.
In particular $`\mathbb{C}^I` is nonzero, so $`I` is nonempty
({forward}`TauCeti.BesselSystem.nonempty`). $`h(z, \sigma z)` is the corner entry of
{name}`Matrix.frameGram`. A Bessel system asserts that forms $`J` with
{forward}`TauCeti.HasLocalBounds` exist and does not contain them, since the local bounds do not
determine $`J`: the top form is prescribed only where $`p_{\varrho} = q_{\varrho} = h(z, \sigma z)`.
An argument that uses the forms obtains them from {forward}`TauCeti.BesselSystem.hasLocalBounds`. As
in the source, $`k - 1` is truncated, so the exponent $`(k-1)/2` of the normalisation is the
intended one for $`k \ge 1`.

## References

* Adapted from New.besselOrbitalIntegral, New.normalizedOrbitalIntegral, New.HasLocalBounds,
  New.Shape.openCellConst, New.Shape.scaledVolumeRatio and New.BesselSystem in grh-lean (revision
  72fead1, grh/src/New/Spanning/Bessel/Basic.lean, Apache 2.0, Copyright 2026 Anthropic PBC). There
  $`W` and $`W^{\flat}` are a family indexed by New.FullOrCut, here two fields, and the forms of the
  local bounds are a field, here only their existence.
-/

public section

open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Nat

namespace TauCeti

/-! ### The orbital integral -/

section Orbital

variable {G I : Type*} [Group G] [MeasurableSpace G]

/-- The *orbital integral* $`\int W(y) \otimes W(\gamma^{-1} y)^* \, d\mu(y)` of
$`W : G \to \mathbb{C}^I` at {lean}`γ`, with coordinates
$`\int W_i(y) \operatorname{conj}(W_j(\gamma^{-1} y)) \, d\mu(y)`. -/
noncomputable def besselOrbitalIntegral (μ : Measure G) (W : G → EuclideanSpace ℂ I) (γ : G) :
    EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun x ↦ ∫ y, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ

/-- The coordinates of the orbital integral. -/
@[simp]
theorem besselOrbitalIntegral_apply (μ : Measure G) (W : G → EuclideanSpace ℂ I) (γ : G)
    (x : I × I) :
    besselOrbitalIntegral μ W γ x = ∫ y, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ :=
  (rfl)

end Orbital

/-! ### Constants and weights -/

/-- The constant $`c_G = \operatorname{vol} U(k)/\operatorname{vol} U(r) \cdot 2 \pi^k/(k-1)!` of
the open cell, $`r = k + 2 \varrho + 1`, with the volumes {name}`TauCeti.unitaryGroupVolume`. -/
noncomputable def besselOpenCellConstant (ϱ k : ℕ) : ℝ :=
  unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * (2 * (Real.pi ^ k / (k - 1)!))

/-- The defining formula of {name}`TauCeti.besselOpenCellConstant`. -/
theorem besselOpenCellConstant_def (ϱ k : ℕ) : besselOpenCellConstant ϱ k =
    unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * (2 * (Real.pi ^ k / (k - 1)!)) :=
  (rfl)

/-- The constant $`c_G` is positive. -/
theorem besselOpenCellConstant_pos (ϱ k : ℕ) : 0 < besselOpenCellConstant ϱ k :=
  mul_pos (div_pos (unitaryGroupVolume_pos _) (unitaryGroupVolume_pos _)) (by positivity)

/-- The constant $`\Theta = \pi^{(2\varrho+1)k} \operatorname{vol} U(k)/\operatorname{vol} U(r)`,
$`r = k + 2 \varrho + 1`. -/
noncomputable def besselScaledVolumeRatio (ϱ k : ℕ) : ℝ :=
  unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * Real.pi ^ ((2 * ϱ + 1) * k)

/-- The defining formula of {name}`TauCeti.besselScaledVolumeRatio`. -/
theorem besselScaledVolumeRatio_def (ϱ k : ℕ) : besselScaledVolumeRatio ϱ k =
    unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)) * Real.pi ^ ((2 * ϱ + 1) * k) :=
  (rfl)

/-- The constant $`\Theta` is positive. -/
theorem besselScaledVolumeRatio_pos (ϱ k : ℕ) : 0 < besselScaledVolumeRatio ϱ k :=
  mul_pos (div_pos (unitaryGroupVolume_pos _) (unitaryGroupVolume_pos _)) (by positivity)

/-- The weight $`w(\delta) = \max(1, |\delta|^{-1})^m` if $`|\delta| \le B`, and $`0` otherwise. -/
noncomputable def besselHeadWeight (B : ℝ) (m : ℕ) (δ : ℂ) : ℝ :=
  if ‖δ‖ ≤ B then max 1 ‖δ‖⁻¹ ^ m else 0

/-- The weights $`\Lambda_i(p) = \prod_{l<i} w(p_0 \cdots p_l)` of the heads {lean}`p`, for
{forward_lean}`w = besselHeadWeight B m`. -/
noncomputable def besselHeadWeights (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i, besselHeadWeight B m (∏ j ∈ range (l + 1), (p j : ℂ))

/-- The function $`\mathcal{l}_j(t) = t^j \min(1, t)^6`. -/
noncomputable def besselDampedPower (j : ℕ) (t : ℝ) : ℝ := t ^ j * min 1 t ^ 6

/-- The weight is $`\max(1, |\delta|^{-1})^m` where $`|\delta| \le B`. -/
theorem besselHeadWeight_of_le {B : ℝ} {m : ℕ} {δ : ℂ} (h : ‖δ‖ ≤ B) :
    besselHeadWeight B m δ = max 1 ‖δ‖⁻¹ ^ m := by
  simp [besselHeadWeight, h]

/-- The defining formula of {name}`TauCeti.besselHeadWeights`. -/
theorem besselHeadWeights_def (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) : besselHeadWeights B m i p =
    ∏ l ∈ range i, besselHeadWeight B m (∏ j ∈ range (l + 1), (p j : ℂ)) :=
  (rfl)

/-- The defining formula of {name}`TauCeti.besselDampedPower`. -/
theorem besselDampedPower_def (j : ℕ) (t : ℝ) : besselDampedPower j t = t ^ j * min 1 t ^ 6 :=
  (rfl)

/-- The weight $`w` is nonnegative. -/
theorem besselHeadWeight_nonneg (B : ℝ) (m : ℕ) (δ : ℂ) : 0 ≤ besselHeadWeight B m δ := by
  unfold besselHeadWeight
  split_ifs <;> positivity

/-- The weight vanishes where $`|\delta| > B`. -/
theorem besselHeadWeight_of_lt {B : ℝ} {m : ℕ} {δ : ℂ} (h : B < ‖δ‖) :
    besselHeadWeight B m δ = 0 := by
  simp [besselHeadWeight, h.not_ge]

/-- The weights $`\Lambda_i` are nonnegative. -/
theorem besselHeadWeights_nonneg (B : ℝ) (m i : ℕ) (p : ℕ → ℂˣ) :
    0 ≤ besselHeadWeights B m i p :=
  prod_nonneg fun _ _ ↦ besselHeadWeight_nonneg _ _ _

/-- The function $`\mathcal{l}_j` is nonnegative on $`[0, \infty)`. -/
theorem besselDampedPower_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ besselDampedPower j t :=
  mul_nonneg (pow_nonneg ht _) (pow_nonneg (le_min zero_le_one ht) _)

/-! ### Normalised orbital integrals and local bounds -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} {I : Type*} [Fintype I]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

variable (ϱ N) in
/-- The *normalised orbital integral*: the orbital integral of {lean}`W` at $`w_p \sigma`, for the
Weyl element $`w_p` ({name}`TauCeti.splitWeylElement`) with $`e_a \mapsto p_a e^*_a` and
$`e^*_a \mapsto e_a / \operatorname{conj}(p_a)` for $`a < \varrho`, times
$`c_G^{1/2} (|p_{\varrho}|^2 - 1)^{(k-1)/2} \#I^{-1} \prod_{a<\varrho} |p_a|^{k+1+2(\varrho-a-1)}`,
where {forward_lean}`k = #κ` and $`c_G = \operatorname{besselOpenCellConstant}(\varrho, k)`. -/
noncomputable def besselNormalizedOrbitalIntegral
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (p : ℕ → ℂˣ) :
    EuclideanSpace ℂ (I × I) :=
  (√(besselOpenCellConstant ϱ (Fintype.card κ)) * √(‖(p ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) /
      Fintype.card I *
      ∏ a ∈ range ϱ, ‖(p a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
    besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram N) * σ)

/-- The defining formula of {name}`TauCeti.besselNormalizedOrbitalIntegral`. -/
theorem besselNormalizedOrbitalIntegral_def
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) (p : ℕ → ℂˣ) :
    besselNormalizedOrbitalIntegral ϱ N μ W σ p =
      (√(besselOpenCellConstant ϱ (Fintype.card κ)) *
          √(‖(p ϱ : ℂ)‖ ^ 2 - 1) ^ (Fintype.card κ - 1) / Fintype.card I *
          ∏ a ∈ range ϱ, ‖(p a : ℂ)‖ ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) •
        besselOrbitalIntegral μ W (splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) (middleGram N) * σ) :=
  (rfl)

variable (ϱ N) in
/-- *Local bounds* of {lean}`W` with degree {lean}`deg`, for the forms $`J(i, p, q)` on heads
$`p, q : \mathbb{N} \to \mathbb{C}^x`. Here $`n = \varrho + 1` and {forward_lean}`k = #κ`. -/
structure HasLocalBounds (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (b : ℝ) (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → EuclideanSpace ℂ I)
    (deg : ℝ) (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop where
  /-- The forms are a sieve system of length {lean}`ϱ` over $`\mathbb{C}`, with entry map
  {name}`Units.unitOrOne`, map back $`z \mapsto z^{-1}`, twist
  $`\psi(c) = \exp(c - \operatorname{conj}(c))`, bottom bound $`(1 + b^{-10})/\deg`, weights
  $`\operatorname{besselHeadWeights}(b^{60 n^2}, n^6)` and decay
  $`\Theta b^{2000 n^9} \mathcal{l}_{k-n^7}(1/|\xi|)`, with
  {forward_lean}`Θ = besselScaledVolumeRatio ϱ k` and {forward_lean}`ℓ = besselDampedPower`. -/
  sieveSystem : SieveSystem Units.unitOrOne (fun z : ℂˣ ↦ ((z⁻¹ : ℂˣ) : ℂ)) ϱ J
    besselAddChar ((1 + b⁻¹ ^ 10) / deg) (besselHeadWeights (b ^ (60 * (ϱ + 1) ^ 2)) ((ϱ + 1) ^ 6))
    (fun ξ ↦ besselScaledVolumeRatio ϱ (Fintype.card κ) * b ^ (2000 * (ϱ + 1) ^ 9) *
      besselDampedPower (Fintype.card κ - (ϱ + 1) ^ 7) ‖ξ‖⁻¹)
  /-- If {lean}`σ` fixes the hyperbolic basis vectors and
  $`p_{\varrho} = q_{\varrho} = h(z, \sigma z)`, the top form $`J(n, p, q)` is the inner product of
  the normalised orbital integrals of {lean}`W` at {lean}`p` and {lean}`q`. -/
  top_eq_inner (σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram (κ := κ) N) ϱ) (p q : ℕ → ℂˣ)
    (hp : frameGram (middleGram N) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = p ϱ)
    (hq : q ϱ = p ϱ) :
    J (ϱ + 1) p q =
      ⟪besselNormalizedOrbitalIntegral ϱ N μ W σ p, besselNormalizedOrbitalIntegral ϱ N μ W σ q⟫_ℂ

/-! ### Bessel systems -/

variable (ϱ N) in
/-- A *Bessel system* with parameters $`(b, f)`: continuous functions $`W`
({forward (full := TauCeti.BesselSystem.full)}`full`) and $`W^{\flat}`
({forward (full := TauCeti.BesselSystem.cut)}`cut`) from $`G` to $`\mathbb{C}^I` that form a cut
pair of an irreducible type, such that $`W` has the Schur bound $`(P, \#I/\deg)` for every
$`P \ge b^5`, $`8 r \le b` for $`r = \#\operatorname{BesselIndex}(\varrho, \kappa)`, and
$`W^{\flat}` has local bounds with degree {forward (full := TauCeti.BesselSystem.deg)}`deg` for some
forms {name}`J`, which are not part of the system. -/
structure BesselSystem (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (b : ℝ) (f : ℕ) where
  /-- The index set $`I` of the coordinates of the values. -/
  Index : Type
  /-- The index set is finite. -/
  [fintype : Fintype Index]
  /-- The full Bessel function $`W`. -/
  full : C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), EuclideanSpace ℂ Index)
  /-- Its cut $`W^{\flat}`. -/
  cut : C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)), EuclideanSpace ℂ Index)
  /-- The degree. -/
  deg : ℝ
  /-- The degree is positive. -/
  deg_pos : 0 < deg
  /-- The type of $`W` and $`W^{\flat}`. -/
  type : unitaryGroup κ ℂ →* (EuclideanSpace ℂ Index ≃ₗᵢ[ℂ] EuclideanSpace ℂ Index)
  /-- The type is irreducible. -/
  irreducible : (StrongUnitary.toContRepresentation
    (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp type)).toRepresentation.IsIrreducible
  /-- $`(W, W^{\flat})` is a cut pair of type {name (full := TauCeti.BesselSystem.type)}`type` with
  parameters $`(b, f)`. -/
  isCutPair : IsCutPair ϱ N μq type b f full cut
  /-- For every $`P \ge b^5`, $`W` has the Schur bound $`(P, \#I/\deg)`. -/
  hasSchurBound (P : ℝ) (hP : b ^ 5 ≤ P) :
    HasSchurBound ϱ N μ μq type full P (ENNReal.ofReal (Fintype.card Index / deg))
  /-- $`8 r \le b`, for $`r = \#\operatorname{BesselIndex}(\varrho, \kappa)`. -/
  eight_mul_card_le : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ b
  /-- $`W^{\flat}` has local bounds with degree {name (full := TauCeti.BesselSystem.deg)}`deg`, for
  some forms {name}`J`. -/
  hasLocalBounds : ∃ J, HasLocalBounds ϱ N μ b cut deg J

attribute [instance] BesselSystem.fintype

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))} {b : ℝ} {f : ℕ}
  (S : BesselSystem ϱ N μ μq b f)

/-- The index set of a Bessel system is nonempty, since an irreducible representation is nonzero. -/
instance nonempty : Nonempty S.Index :=
  have := S.irreducible.nontrivial
  not_isEmpty_iff.mp fun _ ↦ not_subsingleton (EuclideanSpace ℂ S.Index) inferInstance

/-- Two Bessel systems are equal if their index sets, functions, degrees and types agree. -/
@[ext (iff := false)]
theorem ext {S T : BesselSystem ϱ N μ μq b f} (hIndex : S.Index = T.Index)
    (hfull : S.full ≍ T.full) (hcut : S.cut ≍ T.cut) (hdeg : S.deg = T.deg)
    (htype : S.type ≍ T.type) : S = T := by
  cases S with | @mk I hI
  cases T with | @mk I' hI'
  obtain rfl : I = I' := hIndex
  obtain rfl : hI = hI' := Subsingleton.elim _ _
  cases hfull
  cases hcut
  cases hdeg
  cases htype
  rfl

/-- The parameter {lean}`b` is at least $`8`. -/
theorem eight_le (S : BesselSystem ϱ N μ μq b f) : 8 ≤ b := by
  refine le_trans ?_ S.eight_mul_card_le
  exact le_mul_of_one_le_right (by norm_num)
    (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨BesselIndex.z _ _⟩))

end BesselSystem

end TauCeti
