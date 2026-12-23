/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm
public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
public import TauCeti.RingTheory.FormalGroup.Rescale.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights of the formal group of a Weierstrass curve

Give the coefficient $`a_i` of a Weierstrass equation the weight $`i`
({name}`WeierstrassCurve.coefficientWeight`). The scaling $`(x, y) \mapsto (u^2x, u^3y)`, the change
of variables $`C = (u, 0, 0, 0)`, multiplies $`a_i` by $`u^{-i}`, and in the formal parameter
$`z = -x / y` it is the homothety $`z \mapsto u^{-1} z`
({name}`WeierstrassCurve.VariableChange.formalCoordinate_mk`). So the formal group law of
$`C \cdot W` is the rescaling $`u \hat{E}_W(u^{-1} X, u^{-1} Y)` of that of $`W`
({forward}`WeierstrassCurve.formalGroup_mk_smul`), whose coefficient of $`X^{d 0} Y^{d 1}` is that
of $`\hat{E}_W` times $`u^{-(d 0 + d 1 - 1)}`. Testing this on the universal curve shows that the
formal group law of the universal Weierstrass curve over $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` is
graded:

* its coefficient of $`X^{d 0} Y^{d 1}` is weighted homogeneous of weight $`d 0 + d 1 - 1`
  ({forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_formalGroup`);
* the coefficient of $`T^n` in its invariant differential has weight $`n`
  ({forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_invariantDifferential`), so the
  lift $`\operatorname{coeff}(p - 1, \omega)` of the Hasse invariant has weight $`p - 1`;
* the coefficient of $`T^m` in its $`k`-series has weight $`m - 1`
  ({forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_nsmulSeries`), so Landweber's
  $`v_j`, the coefficient of $`T^{p^j}` in the $`p`-series, has weight $`p^j - 1`.

Consequently, for a Weierstrass curve over a ring graded by an additive commutative monoid $`\iota`
(such as $`\mathbb{N}` or $`\mathbb{Z}`) whose coefficient $`a_i` has degree $`i \cdot w`, the
coefficients of the formal group law, its invariant differential and its $`k`-series are homogeneous
of the corresponding degrees ({forward}`WeierstrassCurve.coeff_formalGroup_mem` and its companions).
With $`a_i` in degree $`2i`, the topological degree of $`a_i` in a ring of graded modular forms, the
homomorphism from the Lazard ring classifying the formal group law is graded
({forward}`WeierstrassCurve.lift_formalGroup_mem`). For the universal curve this makes
$`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]`, with $`a_i` in degree $`2i`, a graded algebra over the
Lazard ring, with $`v_1` homogeneous of degree $`2 (p - 1)`.

Modulo $`p` the Hasse invariant moreover transforms with weight $`p - 1` under the whole
coordinate-change group, not only under the scalings: for every change of variables
$`C = (u, r, s, t)` over every commutative ring, $`A(C \cdot W) \equiv u^{-(p - 1)} A(W)` modulo
$`p`, by
{forward}`WeierstrassCurve.VariableChange.natCast_dvd_coeff_invariantDifferential_formalGroup_smul_sub`.
In characteristic $`p` this is an equality: the Hasse invariant transforms like a modular form of
weight $`p - 1`. The proof compares the $`p`-series of the isomorphic formal group laws of
$`C \cdot W` and $`W`, whose coefficients of $`T^p` are $`v_1` and are congruent to the Hasse
invariant modulo $`p`.

## Main results

* {forward}`WeierstrassCurve.formalGroup_mk_smul`: the formal group law of $`(u, 0, 0, 0) \cdot W`
  is the rescaling of that of $`W` by $`u^{-1}`.
* {forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_formalGroup`,
  {forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_invariantDifferential` and
  {forward}`WeierstrassCurve.Universal.isWeightedHomogeneous_coeff_nsmulSeries`: the weights of the
  coefficients of the universal formal group law, invariant differential and $`k`-series.
* {forward}`WeierstrassCurve.coeff_formalGroup_mem`,
  {forward}`WeierstrassCurve.coeff_invariantDifferential_mem` and
  {forward}`WeierstrassCurve.coeff_nsmulSeries_mem`: the same over a graded coefficient ring.
* {forward}`WeierstrassCurve.lift_formalGroup_mem`: the classifying homomorphism from the Lazard
  ring is graded when $`a_i` has degree $`2i`, along any an additive monoid homomorphism $`e` from
  $`\mathbb{N}` to $`\iota`.
* {forward}`WeierstrassCurve.VariableChange.natCast_dvd_coeff_invariantDifferential_formalGroup_smul_sub`
  and {forward}`WeierstrassCurve.VariableChange.coeff_invariantDifferential_formalGroup_smul`: the
  Hasse invariant transforms with weight $`p - 1` modulo $`p`, and exactly in characteristic $`p`.

## References

* N. M. Katz, _p-adic properties of modular schemes and modular forms_, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §2.0 (the Hasse invariant as a
  modular form of weight $`p - 1` modulo $`p`).
* P. G. Goerss, _Topological modular forms \[after Hopkins, Miller and Lurie\]_, Séminaire Bourbaki
  1005 (2009), §3.2.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1 and IV.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- *The formal group law under a scaling.* The formal group law of $`(u, 0, 0, 0) \cdot W`, whose
coefficients are $`u^{-i} a_i`, is the rescaling $`u \hat{E}_W(u^{-1} X, u^{-1} Y)` of that of
{lean}`W`. -/
@[simp]
theorem formalGroup_mk_smul (u : Rˣ) :
    formalGroup ((⟨u, 0, 0, 0⟩ : VariableChange R) • W) = (formalGroup W).rescale ↑u⁻¹ := by
  rw [VariableChange.formalGroup_smul, VariableChange.formalCoordinate_mk, ← map_inv, inv_inv,
    FormalGroup.homothety_smul]

/-! ### Weights over the universal Weierstrass curve -/

namespace Universal

/-- *The universal formal group law is graded.* The coefficient of $`X^{d 0} Y^{d 1}` in the
formal group law of the universal Weierstrass curve is weighted homogeneous of weight
$`d 0 + d 1 - 1`, for the weight $`i` of $`a_i`. -/
theorem isWeightedHomogeneous_coeff_formalGroup (d : Fin 2 →₀ ℕ) :
    (MvPowerSeries.coeff d (formalGroup curve).toPowerSeries).IsWeightedHomogeneous
      coefficientWeight (d.degree - 1) :=
  isWeightedHomogeneous_iff_forall_specialize_mk_smul.2 fun _ _ W u ↦ by
    simp only [← MvPowerSeries.coeff_map, ← FormalGroup.map_toPowerSeries,
      map_specialize_formalGroup, formalGroup_mk_smul, FormalGroup.coeff_rescale]

/-- The coefficient of $`T^n` in the invariant differential of the universal Weierstrass curve is
weighted homogeneous of weight {lean}`n`. For $`n = p - 1` this is the weight $`p - 1` of the Hasse
invariant. -/
theorem isWeightedHomogeneous_coeff_invariantDifferential (n : ℕ) :
    (PowerSeries.coeff n (formalGroup curve).invariantDifferential).IsWeightedHomogeneous
      coefficientWeight n :=
  isWeightedHomogeneous_iff_forall_specialize_mk_smul.2 fun _ _ W u ↦ by
    simp only [← PowerSeries.coeff_map, FormalGroup.map_invariantDifferential,
      map_specialize_formalGroup, formalGroup_mk_smul, FormalGroup.invariantDifferential_rescale,
      PowerSeries.coeff_rescale]

/-- The coefficient of $`T^m` in the {lean}`k`-series of the universal Weierstrass curve is weighted
homogeneous of weight $`m - 1`. In particular Landweber's $`v_j`, the coefficient of $`T^{p^j}` in
the $`p`-series, has weight $`p^j - 1`. -/
theorem isWeightedHomogeneous_coeff_nsmulSeries (k m : ℕ) :
    (PowerSeries.coeff m ((formalGroup curve).nsmulSeries k)).IsWeightedHomogeneous
      coefficientWeight (m - 1) := by
  classical
  let := MvPolynomial.weightedGradedAlgebra ℤ coefficientWeight
  simpa using FormalGroup.coeff_nsmulSeries_mem (formalGroup curve) (w := 1)
    (𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℤ coefficientWeight)
    (fun d ↦ by simpa using isWeightedHomogeneous_coeff_formalGroup d) k m

end Universal

/-! ### Weierstrass curves over graded rings -/

section Graded

variable {A ι σ : Type*} [CommRing A] [AddCommMonoid ι] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ι → σ} [SetLike.GradedMonoid 𝒜] {W : WeierstrassCurve A} {w : ι}

/-- Specializing a polynomial of weight {lean}`k` at a Weierstrass curve whose coefficient $`a_i`
has degree $`i \cdot w` gives an element of degree $`k \cdot w`. -/
private theorem specialize_mem {f : MvPolynomial Coeff ℤ} {k : ℕ}
    (hf : f.IsWeightedHomogeneous coefficientWeight k)
    (hW : ∀ i, W.specialize (MvPolynomial.X i) ∈ 𝒜 (coefficientWeight i • w)) :
    W.specialize f ∈ 𝒜 (k • w) := by
  have hf' : f.IsWeightedHomogeneous (fun i ↦ coefficientWeight i • w) (k • w) :=
    hf.comp_weight (multiplesHom ι w)
  have hspec : W.specialize f = MvPolynomial.aeval (fun i ↦ W.specialize (MvPolynomial.X i)) f :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique W.specialize.toIntAlgHom) f
  rw [hspec, MvPolynomial.aeval_def]
  exact hf'.eval₂_mem (fun r ↦ by simpa using SetLike.intCast_mem_graded 𝒜 r) hW

variable (h₁ : W.a₁ ∈ 𝒜 w) (h₂ : W.a₂ ∈ 𝒜 (2 • w)) (h₃ : W.a₃ ∈ 𝒜 (3 • w))
  (h₄ : W.a₄ ∈ 𝒜 (4 • w)) (h₆ : W.a₆ ∈ 𝒜 (6 • w))
include h₁ h₂ h₃ h₄ h₆

omit [AddSubgroupClass σ A] [SetLike.GradedMonoid 𝒜] in
private theorem specialize_X_mem (i : Coeff) :
    W.specialize (MvPolynomial.X i) ∈ 𝒜 (coefficientWeight i • w) := by
  cases i <;> simpa [specialize_X]

/-- *A Weierstrass curve over a graded ring has a graded formal group law.* If the coefficient
$`a_i` of {lean}`W` has degree $`i \cdot w`, then the coefficient of $`X^{d 0} Y^{d 1}` in the
formal group law of {lean}`W` has degree {lean}`(d 0 + d 1 - 1) • w`. -/
theorem coeff_formalGroup_mem (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (formalGroup W).toPowerSeries ∈ 𝒜 ((d.degree - 1) • w) := by
  rw [← map_specialize_formalGroup, FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map]
  exact specialize_mem (Universal.isWeightedHomogeneous_coeff_formalGroup d)
    (specialize_X_mem h₁ h₂ h₃ h₄ h₆)

/-- If the coefficient $`a_i` of {lean}`W` has degree $`i \cdot w`, then the coefficient of $`T^n`
in the invariant differential of the formal group law of {lean}`W` has degree $`n \cdot w`. -/
theorem coeff_invariantDifferential_mem (n : ℕ) :
    PowerSeries.coeff n (formalGroup W).invariantDifferential ∈ 𝒜 (n • w) := by
  rw [← map_specialize_formalGroup, ← FormalGroup.map_invariantDifferential,
    PowerSeries.coeff_map]
  exact specialize_mem (Universal.isWeightedHomogeneous_coeff_invariantDifferential n)
    (specialize_X_mem h₁ h₂ h₃ h₄ h₆)

/-- If the coefficient $`a_i` of {lean}`W` has degree $`i \cdot w`, then the coefficient of $`T^m`
in the {lean}`k`-series of the formal group law of {lean}`W` has degree $`(m - 1) \cdot w`. -/
theorem coeff_nsmulSeries_mem (k m : ℕ) :
    PowerSeries.coeff m ((formalGroup W).nsmulSeries k) ∈ 𝒜 ((m - 1) • w) := by
  rw [← map_specialize_formalGroup, ← FormalGroup.map_nsmulSeries, PowerSeries.coeff_map]
  exact specialize_mem (Universal.isWeightedHomogeneous_coeff_nsmulSeries k m)
    (specialize_X_mem h₁ h₂ h₃ h₄ h₆)

end Graded

/-- *The classifying homomorphism of a graded Weierstrass curve is graded.* Let {lean}`A` be graded
by {lean}`𝒜` over an additive monoid {lean}`ι` receiving the degrees along {lean}`e : ℕ →+ ι` (for
instance $`\iota = \mathbb{N}` with $`e = \operatorname{id}`, or $`\iota = \mathbb{Z}` with
{lean}`e` the inclusion). If the coefficient $`a_i` of {lean}`W` has degree $`e(2i)`, then the
homomorphism from the Lazard ring classifying the formal group law of {lean}`W` maps the piece
$`L_n` of degree {lean}`n` into degree {lean}`e n`. For the universal curve over
$`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` with $`a_i` in degree $`2i`, this makes the Weierstrass
coefficient ring a graded algebra over the Lazard ring. -/
theorem lift_formalGroup_mem {A ι σ : Type*} [CommRing A] [AddCommMonoid ι] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ι → σ} [SetLike.GradedMonoid 𝒜] (e : ℕ →+ ι)
    {W : WeierstrassCurve A} (h₁ : W.a₁ ∈ 𝒜 (e 2)) (h₂ : W.a₂ ∈ 𝒜 (e 4)) (h₃ : W.a₃ ∈ 𝒜 (e 6))
    (h₄ : W.a₄ ∈ 𝒜 (e 8)) (h₆ : W.a₆ ∈ 𝒜 (e 12)) {n : ℕ} {x : LazardRing}
    (hx : x ∈ LazardRing.grading n) :
    LazardRing.lift ⟨formalGroup W, inferInstance⟩ x ∈ 𝒜 (e n) := by
  have he (k : ℕ) : e (2 * k) = k • e 2 := by rw [← map_nsmul, smul_eq_mul, mul_comm]
  refine (LazardRing.lift_mem_iff e ⟨formalGroup W, inferInstance⟩).2 (fun d ↦ ?_) hx
  rw [he]
  exact coeff_formalGroup_mem h₁ (by rwa [← he]) (by rwa [← he]) (by rwa [← he]) (by rwa [← he]) d

/-! ### The Hasse invariant modulo $`p` -/

namespace VariableChange

variable {p : ℕ}

/-- *Landweber's $`v_1` has weight $`p - 1` modulo {lean}`p`.* For every change of variables
$`C = (u, r, s, t)`, the coefficient of $`T^p` in the {lean}`p`-series of the formal group law of
$`C \cdot W` is $`u^{-(p - 1)}` times that of {lean}`W`, modulo {lean}`p`. -/
theorem natCast_dvd_coeff_nsmulSeries_formalGroup_smul_sub (C : VariableChange R)
    (hp : p.Prime) :
    (p : R) ∣ PowerSeries.coeff p ((formalGroup (C • W)).nsmulSeries p) -
      ↑C.u⁻¹ ^ (p - 1) * PowerSeries.coeff p ((formalGroup W).nsmulSeries p) := by
  -- The transition `ψ` from `C • W` to `W` is an isomorphism of formal group laws with linear
  -- coefficient `u⁻¹`; compare the coefficients `v₁` of the two `p`-series modulo `I₁ = (p)`.
  have h := (FormalGroup.smulIso (C.formalCoordinate W) (formalGroup (C • W))).toHom
    |>.coeff_nsmulSeries_mul_coeff_one_pow_sub_mem_heightIdeal p 1
  rw [FormalGroup.smulIso_toHom_toPowerSeries, coeff_one_formalCoordinate,
    formalCoordinate_smul_formalGroup, pow_one, FormalGroup.heightIdeal_one _ hp,
    FormalGroup.heightIdeal_one _ hp, sup_idem, Ideal.mem_span_singleton] at h
  -- Multiply `v₁(W) u^-p - u⁻¹ v₁(C • W)` by `-u`.
  convert dvd_mul_of_dvd_left h (-(C.u : R)) using 1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
  rw [Nat.add_sub_cancel]
  linear_combination (PowerSeries.coeff (q + 1) ((formalGroup W).nsmulSeries (q + 1)) *
    ↑C.u⁻¹ ^ q - PowerSeries.coeff (q + 1) ((formalGroup (C • W)).nsmulSeries (q + 1))) *
    C.u.inv_mul

/-- *The Hasse invariant has weight $`p - 1` modulo {lean}`p`.* For every change of variables
$`C = (u, r, s, t)` over every commutative ring, the coefficient $`A` of $`T^{p-1}` in the invariant
differential, a lift of the Hasse invariant, satisfies $`A(C \cdot W) \equiv u^{-(p - 1)} A(W)`
modulo {lean}`p`. -/
theorem natCast_dvd_coeff_invariantDifferential_formalGroup_smul_sub
    (C : VariableChange R) (hp : p.Prime) :
    (p : R) ∣ PowerSeries.coeff (p - 1) (formalGroup (C • W)).invariantDifferential -
      ↑C.u⁻¹ ^ (p - 1) * PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential := by
  have h₁ := (C • W).natCast_dvd_coeff_nsmulSeries_formalGroup_sub_coeff_invariantDifferential hp
  have h₂ := W.natCast_dvd_coeff_nsmulSeries_formalGroup_sub_coeff_invariantDifferential hp
  have h := natCast_dvd_coeff_nsmulSeries_formalGroup_smul_sub W C hp
  convert (h.sub h₁).add (dvd_mul_of_dvd_right h₂ (↑C.u⁻¹ ^ (p - 1))) using 1
  ring

/-- *The Hasse invariant transforms like a modular form of weight $`p - 1`.* In characteristic
{lean}`p`, for every change of variables $`C = (u, r, s, t)`, the coefficient of $`T^{p-1}` in the
invariant differential of $`C \cdot W` is $`u^{-(p - 1)}` times that of {lean}`W`. -/
theorem coeff_invariantDifferential_formalGroup_smul [CharP R p] (C : VariableChange R)
    (hp : p.Prime) :
    PowerSeries.coeff (p - 1) (formalGroup (C • W)).invariantDifferential =
      ↑C.u⁻¹ ^ (p - 1) * PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential := by
  have h := natCast_dvd_coeff_invariantDifferential_formalGroup_smul_sub W C hp
  rwa [CharP.cast_eq_zero R p, zero_dvd_iff, sub_eq_zero] at h

end VariableChange

end WeierstrassCurve
