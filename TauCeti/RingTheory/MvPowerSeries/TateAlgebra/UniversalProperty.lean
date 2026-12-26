/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.WeightedEval.UniversalProperty
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Reduction

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.Module.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of Gauss-normed Tate algebras at power-bounded arguments

Let $`R` be an ultrametric normed commutative ring and $`S` a complete Hausdorff nonarchimedean
commutative ring, for instance a complete ultrametric normed ring. Let $`\varphi`, a ring
homomorphism from $`R` to $`S`, be continuous, and let $`b_1, \ldots, b_k \in S` be power-bounded.
Then there is exactly one continuous ring homomorphism
$`\psi : R\langle X_1, \ldots, X_k\rangle \to S` on the Gauss-normed ring of unit-radius restricted
series with $`\psi(C(r)) = \varphi(r)` and $`\psi (X_i) = b_i`.

This is Wedhorn's Proposition 5.50,
{name}`TauCeti.Huber.existsUnique_continuous_ringHom_weightedRestrictedSubring`, carried along the
identity comparison {name}`TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv` between the Huber model
and the Gauss-normed model, which is continuous in both directions. Unlike
{name}`MvPowerSeries.restrictedEval₂`, neither $`\|\varphi r\| \le \|r\|` nor $`\|b_i\| \le 1` is
assumed. Power-boundedness is {name}`TauCeti.Huber.IsPowerBounded` for the topology of $`S`: for a
normed $`S` the powers of $`b_i` stay bounded, while $`b_i` itself may have norm larger than one.
When $`S` is a complete Hausdorff linearly topologised $`R`-algebra with continuous structure map,
open-ideal neighbourhoods make every element of $`S` power-bounded, so arbitrary variable images
$`b \colon \operatorname{Fin}(k) \to S` extend uniquely
({forward}`TauCeti.MvPowerSeries.restrictedLiftAlgHomOfIsLinearTopology`).

When $`S` is a complete Hausdorff linearly topologized ring
($`\operatorname{IsLinearTopology}(S, S)`), for example an adic ring or formal power series ring,
every element of $`S` is power-bounded, so
{forward}`TauCeti.MvPowerSeries.existsUnique_continuous_ringHom_isRestricted_subring_of_isLinearTopology`
evaluates at arbitrary $`b_1, \ldots, b_k \in S` with no boundedness hypothesis. Conversely, when
$`R` admits a pseudouniformiser — in particular when $`R` is a nontrivially normed nonarchimedean
field — every continuous ring homomorphism out of $`R\langle X_1, \ldots, X_k\rangle` sends each
$`X_i` to a power-bounded element, so power-boundedness of the $`b_i` is both necessary and
sufficient for a continuous extension to exist, and reduces to $`\|b_i\| \le 1` when the target is a
complete nonarchimedean normed field.

## Main definitions

* {forward}`TauCeti.MvPowerSeries.restrictedLift`: the continuous ring homomorphism from
  $`R\langle X_1, \ldots, X_k\rangle` to $`S` extending $`\varphi` and sending $`X_i` to
  power-bounded $`b_i`.
* {forward}`TauCeti.MvPowerSeries.restrictedRename`: for complete $`R` and
  $`f \colon \operatorname{Fin}(m) \to \operatorname{Fin}(k)`, the $`R`-algebra map from
  $`R\langle X_1, \ldots, X_m\rangle` to $`R\langle X_1, \ldots, X_k\rangle` sending $`X_i` to
  $`X_{f i}`.
* {forward}`TauCeti.MvPowerSeries.restrictedLiftAlgHomOfIsLinearTopology`: continuous $`R`-algebra
  evaluation of $`R\langle X_1, \ldots, X_k\rangle` at arbitrary points of a complete Hausdorff
  linearly topologised $`R`-algebra.

## Main results

* {forward}`TauCeti.MvPowerSeries.isPowerBounded_algebraMap`: power-bounded coefficients remain
  power-bounded as constant series.
* {forward}`TauCeti.MvPowerSeries.isPowerBounded_X`: each variable $`X_i` is power-bounded.
* {forward}`TauCeti.MvPowerSeries.restrictedLift_unique` and
  {forward}`TauCeti.MvPowerSeries.existsUnique_continuous_ringHom_isRestricted_subring`: the
  universal property at power-bounded arguments.
* {forward}`TauCeti.MvPowerSeries.existsUnique_continuous_ringHom_isRestricted_subring_of_isLinearTopology`:
  the universal property into linearly topologized targets at arbitrary arguments.
* {forward}`TauCeti.MvPowerSeries.isPowerBounded_apply_X_of_isPseudoUniformizer` and
  {forward}`TauCeti.MvPowerSeries.exists_continuous_ringHom_isRestricted_subring_iff_forall_isPowerBounded`:
  when $`R` has a pseudouniformiser, power-boundedness of the images of $`X_i` is necessary and
  sufficient for a continuous extension.
* {forward}`TauCeti.MvPowerSeries.exists_continuous_ringHom_isRestricted_subring_iff_forall_norm_le_one`:
  from a nontrivially normed nonarchimedean field into a complete nonarchimedean normed field, a
  continuous extension exists if and only if $`\forall i,\ \|b_i\| \le 1`.
* {forward}`TauCeti.MvPowerSeries.restrictedRename_id`,
  {forward}`TauCeti.MvPowerSeries.restrictedRename_comp`: renaming along the identity is the
  identity, and successive renamings compose.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Proposition 5.50.
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. 0, §§7.5.2–7.5.3.
* S. Bosch, U. Güntzer, R. Remmert, _Non-Archimedean Analysis_, §§1.4, 5.1.3, 6.1.1.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries TauCeti.Huber Topology

variable {k : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

open scoped Pointwise in
/-- A power-bounded coefficient remains power-bounded as a constant unit-radius series. -/
theorem isPowerBounded_algebraMap {σ : Type*} {a : R} (ha : IsPowerBounded a) :
    IsPowerBounded (algebraMap R (IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) a) := by
  refine isPowerBounded_iff.mpr (isBounded_iff.mpr fun U hU ↦ ?_)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨V, hV, hVε⟩ := isBounded_iff.mp (isPowerBounded_iff.mp ha) _
    (Metric.ball_mem_nhds 0 hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, ?_⟩
  rintro _ ⟨f, hf, _, ⟨n, rfl⟩, rfl⟩
  apply hεU
  rw [mem_ball_zero_iff, norm_lt_iff]
  intro t
  dsimp only
  rw [← map_pow, Subring.coe_mul, coe_algebraMap_isRestrictedSubring, coeff_mul_C]
  simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  exact mem_ball_zero_iff.mp (hVε (Set.mul_mem_mul
    (hδV (mem_ball_zero_iff.mpr ((norm_coeff_le_norm f t).trans_lt (mem_ball_zero_iff.mp hf))))
    ⟨n, rfl⟩))

/-- Each variable $`X_i` of the Gauss-normed algebra $`R\langle X_1, \ldots, X_k\rangle` is
power-bounded. -/
theorem isPowerBounded_X (i : Fin k) :
    IsPowerBounded
      (⟨X i, isRestricted_X _ i⟩ : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)) := by
  -- Transport weighted-variable power-boundedness along the Gauss comparison.
  rw [← restrictedMvPowerSeriesGaussEquiv_weightedX, isPowerBounded_ringEquiv_iff _
    continuous_restrictedMvPowerSeriesGaussEquiv continuous_restrictedMvPowerSeriesGaussEquiv_symm]
  exact isPowerBounded_weightedX_one_weight i

section PowerBounded

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [NonarchimedeanRing S]
  [CompleteSpace S] [T3Space S] {φ : R →+* S} (hφ : Continuous φ) {b : Fin k → S}
  (hb : ∀ i, IsPowerBounded (b i))

/-- *The extension of {lean}`φ` to $`R\langle X_1, \ldots, X_k\rangle` sending each $`X_i` to
$`b_i`*, for a continuous ring homomorphism {lean}`φ : R →+* S` into a complete Hausdorff
nonarchimedean ring and power-bounded $`b_1, \ldots, b_k \in S`. It is Wedhorn's evaluation
homomorphism {name}`TauCeti.Huber.weightedEvalHom`, carried along the Gauss comparison
{name}`TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv`. -/
noncomputable def restrictedLift : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →+* S :=
  (weightedEvalHom isWeightFamily_one_weight hφ.continuousAt
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded φ b).mpr hb)).comp
    (restrictedMvPowerSeriesGaussEquiv (n := k) (R := R)).symm.toRingHom

/-- {name}`restrictedLift` evaluates through {name}`weightedEvalHom` along the inverse Gauss
comparison. -/
theorem restrictedLift_apply (f : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)) :
    restrictedLift hφ hb f =
      weightedEvalHom isWeightFamily_one_weight hφ.continuousAt
        ((isWeightBounded_one_weight_iff_forall_isPowerBounded φ b).mpr hb)
        (restrictedMvPowerSeriesGaussEquiv.symm f) := (rfl)

/-- {name}`restrictedLift` is continuous. -/
theorem continuous_restrictedLift : Continuous (restrictedLift hφ hb) :=
  (continuous_weightedEvalHom _ _ _).comp continuous_restrictedMvPowerSeriesGaussEquiv_symm

/-- {name}`restrictedLift` extends {lean}`φ` on constants. -/
@[simp]
theorem restrictedLift_algebraMap (r : R) : restrictedLift hφ hb (algebraMap R _ r) = φ r := by
  simp [restrictedLift, ← restrictedMvPowerSeriesGaussEquiv_weightedC]

/-- {name}`restrictedLift` sends each variable $`X_i` to $`b_i`. -/
@[simp]
theorem restrictedLift_X (i : Fin k) : restrictedLift hφ hb ⟨X i, isRestricted_X _ i⟩ = b i := by
  simp [restrictedLift, ← restrictedMvPowerSeriesGaussEquiv_weightedX]

/-- On polynomials, {name}`restrictedLift` agrees with {name}`MvPolynomial.eval₂`. -/
@[simp]
theorem restrictedLift_polynomialToRestricted (p : MvPolynomial (Fin k) R) :
    restrictedLift hφ hb (polynomialToRestricted (fun _ : Fin k ↦ 1) p) =
      MvPolynomial.eval₂ φ b p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- {name}`restrictedLift` is the only continuous ring homomorphism extending {lean}`φ` on constants
and sending each $`X_i` to $`b_i`. -/
theorem restrictedLift_unique {ψ : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →+* S}
    (hψ : Continuous ψ) (hC : ∀ r, ψ (algebraMap R _ r) = φ r)
    (hX : ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i) : ψ = restrictedLift hφ hb :=
  isRestricted_subring_ringHom_ext_of_continuous hψ (continuous_restrictedLift hφ hb)
    (fun r ↦ by rw [hC, restrictedLift_algebraMap]) (fun i ↦ by rw [hX, restrictedLift_X])

include hφ hb in
/-- *The universal property of $`R\langle X_1, \ldots, X_k\rangle` at power-bounded arguments.* For
a continuous ring homomorphism {lean}`φ : R →+* S` into a complete Hausdorff nonarchimedean ring and
power-bounded $`b_1, \ldots, b_k \in S`, there is exactly one continuous ring homomorphism out of
the Gauss-normed unit-radius restricted series that extends {lean}`φ` on constants and sends each
$`X_i` to $`b_i`, namely {name}`TauCeti.MvPowerSeries.restrictedLift`. -/
theorem existsUnique_continuous_ringHom_isRestricted_subring :
    ∃! ψ : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →+* S,
      Continuous ψ ∧ (∀ r, ψ (algebraMap R _ r) = φ r) ∧
        ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i :=
  ⟨restrictedLift hφ hb, ⟨continuous_restrictedLift hφ hb, restrictedLift_algebraMap hφ hb,
    restrictedLift_X hφ hb⟩, fun _ ⟨hψ, hC, hX⟩ ↦ restrictedLift_unique hφ hb hψ hC hX⟩

end PowerBounded

local notation:max "Tate" k':max R':max => IsRestricted.subring (R := R') (fun _ : Fin k' ↦ 1)

section LinearTopology

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S]

/-- *Universal property of $`R\langle X_1, \ldots, X_k\rangle` into linearly topologized rings.* A
continuous ring homomorphism {lean}`φ : R →+* S` into a complete Hausdorff linearly topologized
ring, such as an adic ring, extends to exactly one continuous ring homomorphism from
$`R\langle X_1, \ldots, X_k\rangle` to $`S` sending each $`X_i` to a prescribed $`b_i`, with no
boundedness hypothesis on the $`b_i`. -/
theorem existsUnique_continuous_ringHom_isRestricted_subring_of_isLinearTopology
    {φ : R →+* S} (hφ : Continuous φ) (b : Fin k → S) :
    ∃! ψ : Tate k R →+* S, Continuous ψ ∧ (∀ r, ψ (algebraMap R _ r) = φ r) ∧
      ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i := by
  have := IsLinearTopology.isTopologicalRing (R := S)
  have := IsLinearTopology.nonarchimedeanRing S
  exact existsUnique_continuous_ringHom_isRestricted_subring hφ fun _ ↦
    isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)

end LinearTopology

section Characterization

/-- A pseudouniformiser of {lean}`R` remains a pseudouniformiser in $`R\{X/c\}` at positive
polyradii.
-/
theorem isPseudoUniformizer_algebraMap_isRestricted_subring {σ : Type*} {c : σ → ℝ}
    [∀ i, Fact (0 < c i)] {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) :
    IsPseudoUniformizer (algebraMap R (IsRestricted.subring (R := R) c) ϖ) :=
  hϖ.map isometry_algebraMap_isRestrictedSubring.continuous

/-- When {lean}`R` has a pseudouniformiser, any morphism of monoids with zero out of
$`R\langle X_1, \ldots, X_k\rangle` continuous at $`0` sends each $`X_i` to a power-bounded element.
-/
theorem isPowerBounded_apply_X_of_isPseudoUniformizer {T F : Type*} [MonoidWithZero T]
    [TopologicalSpace T] [ContinuousMul T] [FunLike F (Tate k R) T]
    [MonoidWithZeroHomClass F (Tate k R) T] {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) {ψ : F}
    (hψ : ContinuousAt ψ 0) (i : Fin k) : IsPowerBounded (ψ ⟨X i, isRestricted_X _ i⟩) :=
  (isPowerBounded_X i).map_of_isPseudoUniformizer
    (isPseudoUniformizer_algebraMap_isRestricted_subring hϖ) hψ

/-- *Characterization of continuous extensions when {lean}`R` has a pseudouniformiser*: a continuous
extension sending $`X_i` to $`b_i` exists iff every $`b_i` is power-bounded. -/
theorem exists_continuous_ringHom_isRestricted_subring_iff_forall_isPowerBounded
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [NonarchimedeanRing S]
    [CompleteSpace S] [T3Space S] {ϖ : R} (hϖ : IsPseudoUniformizer ϖ)
    {φ : R →+* S} (hφ : Continuous φ) (b : Fin k → S) :
    (∃ ψ : Tate k R →+* S, Continuous ψ ∧ (∀ r, ψ (algebraMap R _ r) = φ r) ∧
      ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i) ↔ ∀ i, IsPowerBounded (b i) :=
  ⟨fun ⟨_, hψ, _, hX⟩ i ↦ hX i ▸ isPowerBounded_apply_X_of_isPseudoUniformizer hϖ hψ.continuousAt i,
    fun hb ↦ ⟨restrictedLift hφ hb, continuous_restrictedLift hφ hb,
      restrictedLift_algebraMap hφ hb, restrictedLift_X hφ hb⟩⟩

section NormedField

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Over a nontrivially normed nonarchimedean field {lean}`K`, any morphism of monoids with zero out
of $`K\langle X_1, \ldots, X_k\rangle` continuous at $`0` sends each $`X_i` to a power-bounded
element. -/
theorem isPowerBounded_apply_X_of_continuousAt_zero {T F : Type*} [MonoidWithZero T]
    [TopologicalSpace T] [ContinuousMul T] [FunLike F (Tate k K) T]
    [MonoidWithZeroHomClass F (Tate k K) T] {ψ : F} (hψ : ContinuousAt ψ 0) (i : Fin k) :
    IsPowerBounded (ψ ⟨X i, isRestricted_X _ i⟩) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  exact isPowerBounded_apply_X_of_isPseudoUniformizer hϖ hψ i

/-- *Norm criterion over a nonarchimedean field*: a continuous extension from
$`K\langle X_1, \ldots, X_k\rangle` to $`L` into a complete nonarchimedean normed field exists iff
$`\|b_i\| \le 1` for all $`i`. -/
theorem exists_continuous_ringHom_isRestricted_subring_iff_forall_norm_le_one
    {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {φ : K →+* L} (hφ : Continuous φ) (b : Fin k → L) :
    (∃ ψ : Tate k K →+* L, Continuous ψ ∧ (∀ c, ψ (algebraMap K _ c) = φ c) ∧
      ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i) ↔ ∀ i, ‖b i‖ ≤ 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  rw [exists_continuous_ringHom_isRestricted_subring_iff_forall_isPowerBounded hϖ hφ b]
  exact forall_congr' fun _ ↦ isPowerBounded_iff_norm_le_one

end NormedField

end Characterization

section Rename

variable [CompleteSpace R] {m : ℕ}

/-- *Renaming the variables of restricted series.* For a complete ultrametric normed ring {lean}`R`
and {lean}`f : Fin m → Fin k`, this is the {lean}`R`-algebra map
$`R\langle X_1, \ldots, X_m\rangle \to R\langle X_1, \ldots, X_k\rangle` sending each $`X_i` to
$`X_{f i}`, the extension {name}`TauCeti.MvPowerSeries.restrictedLift` of the constant-series
embedding. The map {lean}`f` need not be injective. -/
noncomputable def restrictedRename (f : Fin m → Fin k) :
    IsRestricted.subring (R := R) (fun _ : Fin m ↦ 1) →ₐ[R]
      IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) :=
  { restrictedLift (φ := algebraMap R (IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)))
      isometry_algebraMap_isRestrictedSubring.continuous
      (fun i ↦ isPowerBounded_X (f i)) with
    commutes' := restrictedLift_algebraMap _ _ }

/-- {lean}`restrictedRename (R := R) f` sends each variable $`X_i` to $`X_{f i}`. -/
@[simp]
theorem restrictedRename_X (f : Fin m → Fin k) (i : Fin m) :
    restrictedRename (R := R) f ⟨X i, isRestricted_X _ i⟩ = ⟨X (f i), isRestricted_X _ (f i)⟩ :=
  restrictedLift_X (φ := algebraMap R (IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)))
    isometry_algebraMap_isRestrictedSubring.continuous (fun i ↦ isPowerBounded_X (f i)) i

/-- {lean}`restrictedRename (R := R) f` is continuous. -/
theorem continuous_restrictedRename (f : Fin m → Fin k) :
    Continuous (restrictedRename (R := R) f) :=
  continuous_restrictedLift (φ := algebraMap R (IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)))
    isometry_algebraMap_isRestrictedSubring.continuous (fun i ↦ isPowerBounded_X (f i))

/-- Renaming along the identity is the identity. -/
@[simp]
theorem restrictedRename_id :
    restrictedRename (R := R) (id : Fin k → Fin k) = AlgHom.id R _ :=
  AlgHom.toRingHom_injective <| isRestricted_subring_ringHom_ext_of_continuous
    (continuous_restrictedRename id) continuous_id (fun r ↦ by simp)
    (fun i ↦ restrictedRename_X id i)

/-- Successive renamings compose: renaming along {lean}`f` and then {lean}`g` is renaming along
$`g \circ f`. -/
@[simp]
theorem restrictedRename_comp {n : ℕ} (g : Fin k → Fin n) (f : Fin m → Fin k) :
    (restrictedRename (R := R) g).comp (restrictedRename f) = restrictedRename (g ∘ f) :=
  AlgHom.toRingHom_injective <| isRestricted_subring_ringHom_ext_of_continuous
    ((continuous_restrictedRename g).comp (continuous_restrictedRename f))
    (continuous_restrictedRename (g ∘ f)) (fun r ↦ by simp)
    (fun i ↦ by simp)

/-- Applying {lean}`restrictedRename (R := R) f` and then {lean}`restrictedRename (R := R) g` is
renaming along $`g \circ f`. -/
@[simp]
theorem restrictedRename_restrictedRename {n : ℕ} (g : Fin k → Fin n) (f : Fin m → Fin k)
    (x : IsRestricted.subring (R := R) (fun _ : Fin m ↦ 1)) :
    restrictedRename g (restrictedRename f x) = restrictedRename (g ∘ f) x :=
  congr($(restrictedRename_comp g f) x)

end Rename

section LinearTopology

variable {T : Type*} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [CompleteSpace T]
  [T2Space T]

/-- *Evaluation of {name}`restrictedLift` commutes with open-ideal polynomial reduction.* -/
theorem mk_restrictedLift_eq_eval₂_isRestrictedSubringReduction [NonarchimedeanRing T] {φ : R →+* T}
    (hφ : Continuous φ) {b : Fin k → T} (hb : ∀ i, IsPowerBounded (b i))
    (I : Ideal R) (hI : IsOpen (I : Set R)) (J : Ideal T) (hJ : IsOpen (J : Set T))
    (hIJ : I ≤ J.comap φ) (f : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1)) :
    Ideal.Quotient.mk J (restrictedLift hφ hb f) =
      (I.isRestrictedSubringReduction hI f).eval₂ (Ideal.quotientMap J φ hIJ)
        (Ideal.Quotient.mk J ∘ b) := by
  let : DiscreteTopology (T ⧸ J) := Submodule.Quotient.discreteTopology_of_isOpen J hJ
  have h := isRestricted_subring_ringHom_ext_of_continuous
    (ψ₁ := (Ideal.Quotient.mk J).comp (restrictedLift hφ hb))
    (ψ₂ := (MvPolynomial.eval₂Hom (Ideal.quotientMap J φ hIJ)
      (Ideal.Quotient.mk J ∘ b)).comp (I.isRestrictedSubringReduction (σ := Fin k) hI))
    (continuous_quot_mk.comp (continuous_restrictedLift hφ hb))
    (I.continuous_comp_isRestrictedSubringReduction hI
      (MvPolynomial.eval₂Hom (Ideal.quotientMap J φ hIJ) (Ideal.Quotient.mk J ∘ b)))
    (fun r ↦ by simp)
    (fun i ↦ by simp)
  exact RingHom.congr_fun h f

variable [IsLinearTopology T T] [Algebra R T]

/-- *Continuous {lean}`R`-algebra evaluation of Gauss-normed restricted series in a complete
Hausdorff linearly topologised {lean}`R`-algebra* (EGA I, Ch. 0, §7.5.3). When {lean}`T` is complete
and Hausdorff with continuous {lean}`algebraMap R T`, open-ideal neighbourhoods make every element
power-bounded ({name}`isBounded_of_isLinearTopology`), so arbitrary {lean}`b : Fin k → T` determine
a continuous {lean}`R`-algebra homomorphism. -/
noncomputable def restrictedLiftAlgHomOfIsLinearTopology (hR : Continuous (algebraMap R T))
    (b : Fin k → T) :
    IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →ₐ[R] T :=
  haveI := IsLinearTopology.isTopologicalRing (R := T)
  haveI := IsLinearTopology.nonarchimedeanRing T
  let φ := restrictedLift hR (b := b) fun _ ↦
    isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)
  { __ := φ, toFun := φ, commutes' := restrictedLift_algebraMap hR _ }

/-- Underlying ring homomorphism of {name}`restrictedLiftAlgHomOfIsLinearTopology`. -/
@[simp]
theorem coe_restrictedLiftAlgHomOfIsLinearTopology (hR : Continuous (algebraMap R T))
    (b : Fin k → T) :
    (restrictedLiftAlgHomOfIsLinearTopology hR b :
      IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →+* T) =
      letI := IsLinearTopology.isTopologicalRing (R := T)
      letI := IsLinearTopology.nonarchimedeanRing T
      restrictedLift hR (b := b) fun _ ↦
        isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _) :=
  RingHom.ext fun _ ↦ rfl

/-- {name}`restrictedLiftAlgHomOfIsLinearTopology` sends each variable $`X_i` to $`b_i`. -/
@[simp]
theorem restrictedLiftAlgHomOfIsLinearTopology_X (hR : Continuous (algebraMap R T))
    (b : Fin k → T) (i : Fin k) :
    restrictedLiftAlgHomOfIsLinearTopology hR b ⟨X i, isRestricted_X _ i⟩ = b i :=
  letI := IsLinearTopology.isTopologicalRing (R := T)
  letI := IsLinearTopology.nonarchimedeanRing T
  restrictedLift_X hR (b := b) (fun _ ↦ isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)) i

/-- {name}`restrictedLiftAlgHomOfIsLinearTopology` is continuous for the Gauss norm topology. -/
theorem continuous_restrictedLiftAlgHomOfIsLinearTopology (hR : Continuous (algebraMap R T))
    (b : Fin k → T) :
    Continuous (restrictedLiftAlgHomOfIsLinearTopology hR b) :=
  letI := IsLinearTopology.isTopologicalRing (R := T)
  letI := IsLinearTopology.nonarchimedeanRing T
  continuous_restrictedLift hR (b := b) fun _ ↦
    isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)

/-- *Universal property of Gauss-normed restricted series for complete Hausdorff linearly
topologised {lean}`R`-algebras.* When {lean}`T` is complete and Hausdorff with continuous
{lean}`algebraMap R T`, unlike {name}`existsUnique_continuous_ringHom_isRestricted_subring`
({lean}`∀ i, IsPowerBounded (b i)`) and {name}`RingHom.restrictedEval₂OfBound` ($`\|b i\| \le 1`),
open-ideal neighbourhoods make every element power-bounded, so arbitrary {lean}`b : Fin k → T`
extend uniquely.
-/
theorem existsUnique_continuous_algHom_isRestricted_subring_of_isLinearTopology
    (hR : Continuous (algebraMap R T)) (b : Fin k → T) :
    ∃! ψ : IsRestricted.subring (R := R) (fun _ : Fin k ↦ 1) →ₐ[R] T,
      Continuous ψ ∧ ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i :=
  letI := IsLinearTopology.isTopologicalRing (R := T)
  letI := IsLinearTopology.nonarchimedeanRing T
  ⟨restrictedLiftAlgHomOfIsLinearTopology hR b,
    ⟨continuous_restrictedLiftAlgHomOfIsLinearTopology hR b,
      restrictedLiftAlgHomOfIsLinearTopology_X hR b⟩,
    fun ψ ⟨hψ, hX⟩ ↦ AlgHom.toRingHom_injective <| isRestricted_subring_ringHom_ext_of_continuous
      hψ (continuous_restrictedLiftAlgHomOfIsLinearTopology hR b)
      (fun r ↦ (ψ.commutes r).trans ((restrictedLiftAlgHomOfIsLinearTopology hR b).commutes r).symm)
      fun i ↦ (hX i).trans (restrictedLiftAlgHomOfIsLinearTopology_X hR b i).symm⟩

end LinearTopology

end TauCeti.MvPowerSeries
