/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.Analysis.AbsoluteValue.FiniteOrder
import Mathlib.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponents in a finitely generated group of S-units are bounded by heights

Let $`S` be a finite set of finite places of a number field $`K`, and let
$`\gamma_1, \ldots, \gamma_t` be $`S`-units that are multiplicatively independent:
$`\prod_j \gamma_j^{z_j}` is a root of unity only for $`z = 0`. Their images under the
$`S`-logarithmic embedding $`\mathcal{l}` are then linearly independent over $`\mathbb{R}`, because
they span a subgroup of the discrete $`S`-unit lattice, where the ranks over $`\mathbb{Z}` and over
$`\mathbb{R}` agree. So the map $`z \mapsto \sum_j z_j \cdot \mathcal{l}(\gamma_j)` has a continuous
left inverse $`T`, and since the supremum norm of $`\mathcal{l}(x)` is at most the logarithmic
height of $`x`,

$`|z_j| \le \|T\| \cdot \operatorname{logHeight}_1(\zeta \cdot \prod_i \gamma_i^{z_i})`

for every root of unity $`\zeta`, every $`z \in \mathbb{Z}^t` and every $`j`. This turns height
bounds for the elements of a finitely generated subgroup of $`K^x` into bounds for their exponents,
which is how effective results on $`S`-unit equations bound the exponents of the solutions.

## Main results

* {forward}`TauCeti.NumberField.SUnit.linearIndependent_logEmbedding`: multiplicatively independent
  $`S`-units have $`\mathbb{R}`-linearly independent $`S`-logarithmic images.
* {forward}`TauCeti.NumberField.SUnit.linearIndependent_logEmbedding_pi`: the corresponding
  independence statement for tuples of $`S`-units modulo coordinatewise torsion.
* {forward}`TauCeti.NumberField.SUnit.abs_le_opNorm_mul_logHeight₁`: the exponent bound for a given
  left inverse $`T`.
* {forward}`TauCeti.NumberField.SUnit.exists_abs_le_mul_logHeight₁`: for multiplicatively
  independent elements $`\gamma j` of $`K` which are units outside $`S`, some $`\kappa \ge 0` bounds
  every exponent $`|z_j|` by
  $`\kappa \cdot \operatorname{logHeight}_1(\zeta \cdot \prod_i \gamma_i^{z_i})`.

## References

* Y. Bugeaud and K. Győry, _Bounds for the solutions of unit equations_, Acta Arith. *74*
  (1996), 67–80, §3, Lemma 1.
* \[J.-H. Evertse, _Diophantine Approximation_, lecture notes, Leiden/Mastermath, 2019\],
  Chapter 5, Lemma 5.9.
-/

public section

open Finset Height IsDedekindDomain Module NumberField

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
  {ι : Type*} [Fintype ι]

/-- Tuples of {lean}`S`-units independent modulo coordinatewise torsion have real-linearly
independent logarithmic images. -/
theorem linearIndependent_logEmbedding_pi {κ : Type*} [Finite κ]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {γ : ι → κ → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hγ : ∀ z : ι → ℤ,
      (∀ k, ∏ j, γ j k ^ z j ∈
        CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) → z = 0) :
    LinearIndependent ℝ (fun j k ↦ logEmbedding S (Additive.ofMul (γ j k))) := by
  classical
  let := Fintype.ofFinite κ
  let v := fun j k ↦ logEmbedding S (Additive.ofMul (γ j k))
  have hℤ : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun z hz ↦ ?_
    have h0 : z = 0 := hγ z fun k ↦ (logEmbedding_eq_zero_iff S).mp <| by
      have h := logEmbedding_mul_prod_zpow (γ := fun j ↦ γ j k) (one_mem _) z
      have hz' : ∑ j, z j • logEmbedding S (Additive.ofMul (γ j k)) = 0 := by
        simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hz k
      simpa only [one_mul] using h.trans hz'
    exact fun j ↦ congrFun h0 j
  have hle : Submodule.span ℤ (Set.range v) ≤
      Submodule.pi Set.univ (fun _ : κ ↦ unitLattice S) := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j k _ ↦ ?_)
    exact logEmbedding_mem_unitLattice S (Additive.ofMul (γ j k))
  -- The product lattice is discrete; the span inherits discreteness through its
  -- continuous injection into that product.
  let f : Submodule.span ℤ (Set.range v) → κ → unitLattice S :=
    fun x k ↦ ⟨x.val k, hle x.property k (Set.mem_univ k)⟩
  have hf : Continuous f := continuous_pi fun k ↦
    ((continuous_apply k).comp continuous_subtypeVal).subtype_mk _
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact funext fun k ↦ congrArg Subtype.val (congrFun h k)
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range v)) :=
    DiscreteTopology.of_continuous_injective hf hinj
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Real.finrank_eq_int_finrank_of_discrete hdisc]
  exact linearIndependent_iff_card_eq_finrank_span.mp hℤ

/-- *Multiplicatively independent {lean}`S`-units have linearly independent logarithms.* If no
product $`\prod_j \gamma_j^{z_j}` with $`z \ne 0` is torsion, then the {lean}`S`-logarithmic images
of the $`\gamma j` are linearly independent over $`\mathbb{R}`. -/
theorem linearIndependent_logEmbedding {γ : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hγ : ∀ z : ι → ℤ,
      ∏ j, γ j ^ z j ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) → z = 0) :
    LinearIndependent ℝ fun j ↦ logEmbedding S (Additive.ofMul (γ j)) :=
  LinearIndependent.of_comp (LinearMap.pi fun _ : Unit ↦ LinearMap.id)
    (linearIndependent_logEmbedding_pi S (γ := fun j _ ↦ γ j) fun z hz ↦ hγ z (hz ()))

open Classical in
/-- *Exponent bound for {lean}`S`-units.* Let {lean}`T` be a continuous left inverse of the map
$`z \mapsto \sum_j z_j \cdot \mathcal{l}(\gamma_j)`, where $`\mathcal{l}` is the
{lean}`S`-logarithmic embedding. If {lean}`ζ` is torsion, then for every $`z \in \mathbb{Z}^{\iota}`
and every {lean}`j`,
$`|z_j| \le \|T\| \cdot \operatorname{logHeight}_1(\zeta \cdot \prod_i \gamma_i^{z_i})`. -/
theorem abs_le_opNorm_mul_logHeight₁ {γ : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    {T : logSpace S →L[ℝ] ι → ℝ}
    (hT : ∀ z : ι → ℝ, T (∑ j, z j • logEmbedding S (Additive.ofMul (γ j))) = z)
    {ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hζ : ζ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) (z : ι → ℤ)
    (j : ι) :
    |(z j : ℝ)| ≤ ‖T‖ * logHeight₁ (((ζ * ∏ i, γ i ^ z i : _) : Kˣ) : K) := by
  set x := ζ * ∏ i, γ i ^ z i
  have hTx : T (logEmbedding S (Additive.ofMul x)) = fun i ↦ (z i : ℝ) := by
    rw [logEmbedding_mul_prod_zpow hζ, ← hT fun i ↦ (z i : ℝ)]
    simp only [Int.cast_smul_eq_zsmul]
  calc |(z j : ℝ)| = ‖T (logEmbedding S (Additive.ofMul x)) j‖ := by
        rw [hTx, Real.norm_eq_abs]
    _ ≤ ‖T (logEmbedding S (Additive.ofMul x))‖ := norm_le_pi_norm _ j
    _ ≤ ‖T‖ * ‖logEmbedding S (Additive.ofMul x)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * logHeight₁ ((x : Kˣ) : K) :=
        mul_le_mul_of_nonneg_left (norm_logEmbedding_le_logHeight₁ S x) (norm_nonneg T)

/-- *Exponent–height bound for finitely generated groups.* Let $`\gamma j` be nonzero elements of a
number field {lean}`K` with absolute value $`1` at every finite place outside a finite set
{lean}`S`, and multiplicatively independent: $`\prod_j \gamma_j^{z_j}` is a root of unity only for
$`z = 0`. Then there is $`\kappa \ge 0` such that
$`|z_j| \le \kappa \cdot \operatorname{logHeight}_1(\zeta \cdot \prod_i \gamma_i^{z_i})` for every
root of unity $`\zeta`, every $`z \in \mathbb{Z}^{\iota}` and every $`j`. One may take for $`\kappa`
the operator norm of any continuous left inverse of
$`z \mapsto \sum_j z_j \cdot \mathcal{l}(\gamma_j)`, where $`\mathcal{l}` is the
{lean}`S`-logarithmic embedding; see {name}`abs_le_opNorm_mul_logHeight₁`. -/
theorem exists_abs_le_mul_logHeight₁ {γ : ι → K} (hγ0 : ∀ j, γ j ≠ 0)
    (hγS : ∀ j, ∀ v ∉ S, HeightOneSpectrum.adicAbv K v (γ j) = 1)
    (hγ : ∀ z : ι → ℤ, IsOfFinOrder (∏ j, γ j ^ z j) → z = 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ζ : K, IsOfFinOrder ζ → ∀ (z : ι → ℤ) (j : ι),
      |(z j : ℝ)| ≤ κ * logHeight₁ (ζ * ∏ i, γ i ^ z i) := by
  classical
  choose γ' hγ' using fun j ↦
    exists_sUnit_coe_eq (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (hγ0 j) (hγS j)
  have hcoe (ζ' : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (z : ι → ℤ) :
      (((ζ' * ∏ i, γ' i ^ z i : _) : Kˣ) : K) = ((ζ' : Kˣ) : K) * ∏ i, γ i ^ z i := by
    simp [hγ']
  -- The `S`-logarithmic images of the `γ' j` are linearly independent, so the map
  -- `z ↦ ∑ j, z j • ℓ(γ' j)` has a continuous left inverse `T`.
  have hind : LinearIndependent ℝ fun j ↦ logEmbedding S (Additive.ofMul (γ' j)) := by
    refine linearIndependent_logEmbedding fun z hz ↦ hγ z ?_
    have h := ((Units.coeHom K).comp (Subgroup.subtype _)).isOfFinOrder
      ((CommGroup.mem_torsion _).mp hz)
    simpa [hγ'] using h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℝ fun j ↦ logEmbedding S (Additive.ofMul (γ' j)))
    (LinearMap.ker_eq_bot.mpr
      (linearIndependent_iff_injective_fintypeLinearCombination.mp hind))
  have hT (z : ι → ℝ) : LinearMap.toContinuousLinearMap g
      (∑ j, z j • logEmbedding S (Additive.ofMul (γ' j))) = z := by
    have h := LinearMap.congr_fun hg z
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply] at h
  refine ⟨‖LinearMap.toContinuousLinearMap g‖, norm_nonneg _, fun ζ hζ z j ↦ ?_⟩
  obtain ⟨ζ', hζ'⟩ := exists_sUnit_coe_eq (S := (S : Set (HeightOneSpectrum (𝓞 K))))
    hζ.isUnit.ne_zero fun v _ ↦ AbsoluteValue.map_eq_one_of_isOfFinOrder _ hζ
  have hζt : ζ' ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := by
    rw [CommGroup.mem_torsion, ← Submonoid.isOfFinOrder_coe, ← Units.isOfFinOrder_val]
    simpa [hζ'] using hζ
  have h := abs_le_opNorm_mul_logHeight₁ hT hζt z j
  rwa [hcoe, hζ'] at h

end TauCeti.NumberField.SUnit
