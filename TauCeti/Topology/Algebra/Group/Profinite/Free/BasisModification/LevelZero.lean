/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The basis-modification map at level zero

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a finite
linearly ordered type $`X`, with canonical generators $`x_i` given by {name}`TauCeti.freeProP.of`
$`i` and lower $`p`-series $`\lambda_k = \lambda_k(F)`. A family $`w : X \to \lambda_0(F) = F`
defines the basis modification $`\theta_w : x_i \mapsto x_i \cdot w_i`
({name}`TauCeti.freeProP.basisModification`), which at this level is an arbitrary continuous
endomorphism of $`F` ({name}`TauCeti.freeProP.eq_basisModification`). For a relator
$`r \in \lambda_1(F)` with class $`\rho \in gr_1(F)` it moves $`r` inside its coset by the element
$`r^{-1} \cdot \theta_w(r) \in \lambda_1(F)`, whose class in $`gr_1(F)` depends only on the classes
$`\omega_i \in gr_0(F)` of the $`w_i`.

That class is the *level-zero basis-modification map* $`\delta^0_{\rho}(\omega)`
({forward}`TauCeti.freeProP.basisModificationDeltaZero`), the map $`\delta_1` into $`gr_1(F)` in the
indexing of the maps by their target degree: writing
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]` in the standard basis
{name}`TauCeti.freeProP.degreeOneBasis`, with $`\xi_i \in gr_0(F)` the class of $`x_i`,

  $`\delta^0_{\rho}(\omega) = \Sigma_i c_i (\pi \omega_i + \binom{p}{2} \cdot [\omega_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([\omega_i, \xi_k] - [\omega_k, \xi_i] + [\omega_i, \omega_k])`.

It is $`\mathbb{F}_p`-linear in $`\rho`, and it is the level-zero instance of the maps $`\delta` of
{name}`TauCeti.freeProP.basisModificationDelta`, which are stated there for modifications by
elements of $`\lambda_m(F)` with $`m \ge 1` and are $`\mathbb{F}_p`-linear in the classes
$`\omega_i` as well. At level zero the map is *not* linear in $`\omega`, for two reasons that are
both visible in the formula: the $`p`-power operator $`\pi` is not additive on $`gr_0(F)` when
$`p = 2` ({name}`TauCeti.gradedPow_add_zero`), and the bracket part of $`\rho` contributes the
quadratic terms $`a_{ik} [\omega_i, \omega_k]`, because $`[\xi_i + \omega_i, \xi_k + \omega_k]`
expands bilinearly. The *polarization identity*
({forward}`TauCeti.freeProP.basisModificationDeltaZero_add`) records the exact defect:

  $`\delta^0_{\rho}(v + w) - \delta^0_{\rho}(v) - \delta^0_{\rho}(w) = \binom{p}{2} \cdot \Sigma_i c_i [w_i, v_i] + \Sigma_{i<k} a_{ik} ([v_i, w_k] + [w_i, v_k])`,

so for odd $`p` only the bracket part of $`\rho` obstructs additivity, and for $`p = 2` the
$`p`-power part contributes $`\Sigma_i c_i [v_i, w_i]` in addition. The second sum is not an
artifact of the presentation: for the bracket class $`\rho = [\xi_0, \xi_1]` in rank two, the
modification $`x_0 \mapsto x_0 \cdot x_1`, $`x_1 \mapsto x_1 \cdot x_0` has deviation
$`\delta^0_{\rho}(\omega) = -\rho`
({forward}`TauCeti.freeProP.basisModificationDeltaZero_gradedBracket_gradedMkZero_fin_two`), whereas
the terms linear in $`\omega` vanish there. Equivalently, the induced map $`\theta_*` sends $`\rho`
to $`\rho + \delta^0_{\rho}(\omega) = 0`: with $`r = [x_0, x_1]` one has
$`\theta_w(r) = [x_0 \cdot x_1, x_1 \cdot x_0] \in \lambda_2(F)`, so $`\theta_w r \equiv 1` modulo
$`\lambda_2(F)` and $`r^{-1} \cdot \theta_w(r) \equiv r^{-1}`.

Through the deviation $`\theta_* - \operatorname{id}` of an arbitrary endomorphism, the same formula
computes the induced map of any continuous endomorphism $`\varphi` of $`F` on $`gr_1(F)` from its
effect on the generator classes
({forward}`TauCeti.freeProP.gradedMap_one_eq_add_basisModificationDeltaZero`).

## Main definitions

* {forward}`TauCeti.freeProP.basisModificationDeltaZero`: the level-zero basis-modification map
  $`\delta^0 : gr_0(F)^X \to (gr_1(F) \to_{\mathbb{F}_p} gr_1(F))` (into
  $`\mathbb{F}_p`-linear maps), $`(\omega, \rho) \mapsto \delta^0_{\rho}(\omega)`.

## Main results

* {forward}`TauCeti.freeProP.gradedDeviation_basisModification_zero`,
  {forward}`TauCeti.freeProP.gradedMk_inv_mul_basisModification_zero`: the class of
  $`r^{-1} \cdot \theta_w(r)` in $`gr_1(F)` is $`\delta^0_{\rho}(\omega)`; in particular it depends
  only on the classes $`\omega_i`.
* {forward}`TauCeti.freeProP.basisModificationDeltaZero_apply`,
  {forward}`TauCeti.freeProP.basisModificationDeltaZero_eq_sum_gradedPow_add_sum_add_sum`: the
  formula for $`\delta^0_{\rho}(\omega)`, in the standard basis and through the partial derivatives
  $`\delta^0_{\rho}(\omega) = \Sigma_i c_i \cdot \pi \omega_i + \Sigma_i [\omega_i, \partial_i \rho] + \Sigma_{i<k} a_{ik} [\omega_i, \omega_k]`.
* {forward}`TauCeti.freeProP.basisModificationDeltaZero_add`,
  {forward}`TauCeti.freeProP.basisModificationDeltaZero_add_of_odd`,
  {forward}`TauCeti.freeProP.basisModificationDeltaZero_add_of_two`: the polarization identity.
* {forward}`TauCeti.freeProP.gradedMap_one_eq_add_basisModificationDeltaZero`: the induced map of a
  continuous endomorphism of $`F` on $`gr_1(F)` is
  $`\rho \mapsto \rho + \delta^0_{\rho}(\varphi_* \xi - \xi)`.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §2,
  Proposition 5 and the formula on p. 124.
-/

public section

namespace TauCeti.freeProP

open Subgroup Submodule
open scoped commutatorElement

universe u

variable {p : ℕ} {X : Type u} [Fact p.Prime] [LinearOrder X]

/-! ### The map $`\delta^0` -/

section

variable [Finite X]

variable (p X) in
/-- *The level-zero basis-modification map $`\delta^0`*: for a family $`\omega : X \to gr_0(F)` of
degree-zero classes, the $`\mathbb{F}_p`-linear map $`gr_1(F) \to gr_1(F)` sending a class
$`\rho \in gr_1(F)` to

  $`\delta^0_{\rho}(\omega) = \Sigma_i c_i (\pi \omega_i + \binom{p}{2} \cdot [\omega_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([\omega_i, \xi_k] - [\omega_k, \xi_i] + [\omega_i, \omega_k])`

where $`c_i` and $`a_{ik}` are the coordinates of $`\rho` in the standard basis
{name}`TauCeti.freeProP.degreeOneBasis` of $`gr_1(F)`, that is
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]` with $`\xi_i \in gr_0(F)` the
class of $`x_i`. It is defined by its values on that basis
({forward}`TauCeti.freeProP.basisModificationDeltaZero_degreeOneBasis_inl`,
{forward}`TauCeti.freeProP.basisModificationDeltaZero_degreeOneBasis_inr`), and its value at a
general $`\rho` is {forward}`TauCeti.freeProP.basisModificationDeltaZero_apply`. For a relator
$`r \in \lambda_1(F)` with class $`\rho` and a family $`w : X \to F` with classes
$`\omega_i \in gr_0(F)`, $`\delta^0_{\rho}(\omega)` is the class in $`gr_1(F)` of
$`r^{-1} \cdot \theta_w(r)`, the amount by which the basis modification
$`\theta_w : x_i \mapsto x_i \cdot w_i` moves $`r`
({forward}`TauCeti.freeProP.gradedMk_inv_mul_basisModification_zero`). Unlike the maps
{name}`TauCeti.freeProP.basisModificationDelta` at the levels $`m \ge 1`, it is quadratic and not
linear in {lean}`ω`, with polarization {forward}`TauCeti.freeProP.basisModificationDeltaZero_add`.
-/
noncomputable def basisModificationDeltaZero (ω : X → gradedPiece p (freeProP p X) 0) :
    gradedPiece p (freeProP p X) 1 →ₗ[ZMod p] gradedPiece p (freeProP p X) 1 :=
  (degreeOneBasis p X).constr (ZMod p) <| Sum.elim
    (fun i ↦ gradedPow p (freeProP p X) 0 (ω i) +
      p.choose 2 • gradedBracket p (freeProP p X) 0 0 (ω i) (gradedMkZero p (freeProP p X) (of i)))
    fun ij ↦
      gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (gradedMkZero p (freeProP p X)
          (of ij.val.2)) -
        gradedBracket p (freeProP p X) 0 0 (ω ij.val.2) (gradedMkZero p (freeProP p X)
            (of ij.val.1)) +
        gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (ω ij.val.2)

/-- *The value of $`\delta^0` on a {lean}`p`-power basis vector*:
$`\delta^0_{\pi \xi_i}(\omega) = \pi \omega_i + \binom{p}{2} \cdot [\omega_i, \xi_i]`. -/
theorem basisModificationDeltaZero_degreeOneBasis_inl (ω : X → gradedPiece p (freeProP p X) 0)
    (i : X) :
    basisModificationDeltaZero p X ω (degreeOneBasis p X (Sum.inl i)) =
      gradedPow p (freeProP p X) 0 (ω i) +
        p.choose 2 • gradedBracket p (freeProP p X) 0 0 (ω i)
          (gradedMkZero p (freeProP p X) (of i)) := by
  rw [basisModificationDeltaZero, Module.Basis.constr_basis, Sum.elim_inl]

/-- *The value of $`\delta^0` on a bracket basis vector*:
$`\delta^0_{[\xi_i, \xi_k]}(\omega) = [\omega_i, \xi_k] - [\omega_k, \xi_i] + [\omega_i, \omega_k]`.
-/
theorem basisModificationDeltaZero_degreeOneBasis_inr (ω : X → gradedPiece p (freeProP p X) 0)
    (ij : {ij : X × X // ij.1 < ij.2}) :
    basisModificationDeltaZero p X ω (degreeOneBasis p X (Sum.inr ij)) =
      gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (gradedMkZero p (freeProP p X)
          (of ij.val.2)) -
        gradedBracket p (freeProP p X) 0 0 (ω ij.val.2) (gradedMkZero p (freeProP p X)
            (of ij.val.1)) +
        gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (ω ij.val.2) := by
  rw [basisModificationDeltaZero, Module.Basis.constr_basis, Sum.elim_inr]

end

/-- *The value of $`\delta^0`*: with
$`\rho = \Sigma_i c_i \pi \xi_i + \Sigma_{i<k} a_{ik} [\xi_i, \xi_k]`,
$`\delta^0_{\rho}(\omega) = \Sigma_i c_i (\pi \omega_i + \binom{p}{2} \cdot [\omega_i, \xi_i]) + \Sigma_{i<k} a_{ik} ([\omega_i, \xi_k] - [\omega_k, \xi_i] + [\omega_i, \omega_k])`.
-/
theorem basisModificationDeltaZero_apply [Fintype X] (ω : X → gradedPiece p (freeProP p X) 0)
    (ρ : gradedPiece p (freeProP p X) 1) :
    basisModificationDeltaZero p X ω ρ =
      ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) •
          (gradedPow p (freeProP p X) 0 (ω i) +
            p.choose 2 • gradedBracket p (freeProP p X) 0 0 (ω i)
              (gradedMkZero p (freeProP p X) (of i))) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) 0 0 (ω ij.val.1)
              (gradedMkZero p (freeProP p X) (of ij.val.2)) -
            gradedBracket p (freeProP p X) 0 0 (ω ij.val.2)
              (gradedMkZero p (freeProP p X) (of ij.val.1)) +
            gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (ω ij.val.2)) := by
  conv_lhs => rw [← (degreeOneBasis p X).sum_repr ρ]
  simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul,
    basisModificationDeltaZero_degreeOneBasis_inl, basisModificationDeltaZero_degreeOneBasis_inr]

/-! ### The class of the moved relator -/

section

variable [Finite X]

/-- *The class of the moved relator is $`\delta^0_{\rho}(\omega)`.* For
$`w : X \to \lambda_0(F) = F` and $`\rho \in gr_1(F)`, the graded deviation of the basis
modification $`\theta_w` on {lean}`ρ` is $`\delta^0_{\rho}(\omega)`, where $`\omega_i \in gr_0(F)`
is the class of $`w_i`. -/
theorem gradedDeviation_basisModification_zero (w : X → pLowerCentralSeries p (freeProP p X) 0)
    (ρ : gradedPiece p (freeProP p X) 1) :
    gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
        (inv_mul_basisModification_mem_pLowerCentralSeries w) 1 ρ =
      basisModificationDeltaZero p X (fun i ↦ gradedMkZero p (freeProP p X) (w i)) ρ := by
  -- Both sides are linear in `ρ`, and they agree on the standard basis of `gr_1(F)` by the
  -- degree-zero rules for the deviation against `π` and against the bracket.
  have key : (gradedDeviation (basisModification w).toMonoidHom (basisModification w).continuous
      (inv_mul_basisModification_mem_pLowerCentralSeries w) 1).toZModLinearMap p =
        basisModificationDeltaZero p X fun i ↦ gradedMkZero p (freeProP p X) (w i) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    rw [AddMonoidHom.coe_toZModLinearMap]
    rcases b with i | ij
    · rw [basisModificationDeltaZero_degreeOneBasis_inl, degreeOneBasis_apply, degreeOneFamily_inl,
        gradedDeviation_gradedPow_zero, gradedDeviation_basisModification_gradedMkZero_of,
        gradedMk_zero]
    · rw [basisModificationDeltaZero_degreeOneBasis_inr, degreeOneBasis_apply, degreeOneFamily_inr,
        gradedDeviation_gradedBracket_zero_zero, gradedDeviation_basisModification_gradedMkZero_of,
        gradedDeviation_basisModification_gradedMkZero_of, gradedMk_zero, gradedMk_zero]
  exact LinearMap.congr_fun key ρ

/-- *The basis modification $`\theta_w` by an arbitrary family $`w : X \to F` moves a relator
$`r \in \lambda_1(F)` by $`\delta^0_{\rho}(\omega)`*: the class in $`gr_1(F)` of
$`r^{-1} \cdot \theta_w(r)` is $`\delta^0_{\rho}(\omega)`, where $`\rho \in gr_1(F)` is the class of
{lean}`r` and $`\omega_i \in gr_0(F)` the class of $`w_i`. In particular that class depends only on
the classes $`\omega_i` of the modifications. -/
@[simp]
theorem gradedMk_inv_mul_basisModification_zero (w : X → pLowerCentralSeries p (freeProP p X) 0)
    (r : pLowerCentralSeries p (freeProP p X) 1) :
    gradedMk p (freeProP p X) 1 ⟨(r : freeProP p X)⁻¹ * basisModification w r,
        inv_mul_apply_mem_pLowerCentralSeries (basisModification w).toMonoidHom
          (basisModification w).continuous
          (inv_mul_basisModification_mem_pLowerCentralSeries w) r.property⟩ =
      basisModificationDeltaZero p X (fun i ↦ gradedMkZero p (freeProP p X) (w i))
        (gradedMk p (freeProP p X) 1 r) := by
  have h := gradedDeviation_basisModification_zero w (gradedMk p (freeProP p X) 1 r)
  rwa [gradedDeviation_gradedMk] at h

/-- *The induced map of a continuous endomorphism on $`gr_1(F)`*, from its effect on the generator
classes: $`\varphi_* \rho = \rho + \delta^0_{\rho}(\omega)` with
$`\omega_i = \varphi_* \xi_i - \xi_i`, since {lean}`φ` is the basis modification by
$`x_i^{-1} \cdot \varphi(x_i)`. -/
theorem gradedMap_one_eq_add_basisModificationDeltaZero (φ : freeProP p X →ₜ* freeProP p X)
    (ρ : gradedPiece p (freeProP p X) 1) :
    gradedMap p φ.toMonoidHom φ.continuous 1 ρ =
      ρ + basisModificationDeltaZero p X
        (fun i ↦ gradedMkZero p (freeProP p X) (φ (of i)) - gradedMkZero p (freeProP p X) (of i))
        ρ := by
  -- `φ` is the basis modification by `w_i = x_i⁻¹ * φ x_i`, whose deviation on `ρ` is `δ⁰_ρ(ω)`.
  have h := gradedDeviation_basisModification_zero (fun i ↦ (⟨(of i)⁻¹ * φ (of i),
    mem_pLowerCentralSeries_zero p _⟩ : pLowerCentralSeries p (freeProP p X) 0)) ρ
  rw [gradedDeviation_one_eq_gradedMap_sub, sub_eq_iff_eq_add'] at h
  simp only [gradedMkZero_mul, gradedMkZero_inv, neg_add_eq_sub] at h
  exact (congrArg (fun ψ : freeProP p X →ₜ* freeProP p X ↦
    gradedMap p ψ.toMonoidHom ψ.continuous 1 ρ) (eq_basisModification φ)).trans h

end

/-! ### The formula through the partial derivatives -/

/-- *$`\delta^0` through the partial derivatives*:
$`\delta^0_{\rho}(\omega) = \Sigma_i c_i \cdot \pi \omega_i + \Sigma_i [\omega_i, \partial_i \rho] + \Sigma_{i<k} a_{ik} [\omega_i, \omega_k]`,
where $`c_i` and $`a_{ik}` are the coordinates of {lean}`ρ`. The terms linear in {lean}`ω` are those
of the higher-degree maps {name}`TauCeti.freeProP.basisModificationDelta_eq_gradedPow_add_sum`,
except that the {lean}`p`-powers are not collected into a single $`\pi(\Sigma_i c_i \omega_i)`,
since $`\pi` is not additive in degree zero; the quadratic terms are the bracket part of {lean}`ρ`
evaluated on {lean}`ω`. -/
theorem basisModificationDeltaZero_eq_sum_gradedPow_add_sum_add_sum [Fintype X]
    (ω : X → gradedPiece p (freeProP p X) 0) (ρ : gradedPiece p (freeProP p X) 1) :
    basisModificationDeltaZero p X ω ρ =
      ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) • gradedPow p (freeProP p X) 0 (ω i) +
        ∑ i, gradedBracket p (freeProP p X) 0 0 (ω i) (degreeOneDeriv p X i ρ) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (ω ij.val.2) := by
  -- Both sides are linear in `ρ`; compare them on the standard basis of `gr_1(F)`.
  have key : basisModificationDeltaZero p X ω =
      ∑ i, (FunLike.evalLinearMap _ _ (Sum.inl i) ∘ₗ (degreeOneBasis p
          X).repr.toLinearMap).smulRight
          (gradedPow p (freeProP p X) 0 (ω i)) +
        ∑ i, gradedBracketLinear p (freeProP p X) 0 0 (ω i) ∘ₗ degreeOneDeriv p X i +
        ∑ ij : {ij : X × X // ij.1 < ij.2},
          (FunLike.evalLinearMap _ _ (Sum.inr ij) ∘ₗ (degreeOneBasis p
              X).repr.toLinearMap).smulRight
            (gradedBracket p (freeProP p X) 0 0 (ω ij.val.1) (ω ij.val.2)) := by
    refine (degreeOneBasis p X).ext fun b ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
          FunLike.evalLinearMap_apply,
      gradedBracketLinear_apply, Finsupp.single_apply]
    rcases b with j | jk
    · rw [basisModificationDeltaZero_degreeOneBasis_inl]
      simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, add_zero,
        degreeOneDeriv_degreeOneBasis_inl]
      congr 1
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij), map_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl, map_nsmul]
    · rw [basisModificationDeltaZero_degreeOneBasis_inr]
      simp only [reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_smul, Finset.sum_const_zero,
        zero_add, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ,
        degreeOneDeriv_degreeOneBasis_inr, map_sub, Finset.sum_sub_distrib]
      congr 2
      · rw [Finset.sum_eq_single jk.val.1 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
      · rw [Finset.sum_eq_single jk.val.2 (fun i _ hij ↦ by rw [ite_eq_right (Ne.symm hij),
          map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have h := LinearMap.congr_fun key ρ
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    gradedBracketLinear_apply] using h

/-! ### The polarization identity -/

/-- *The polarization identity for $`\delta^0`.* The level-zero basis-modification map is quadratic
in the family of classes: for $`v, w : X \to gr_0(F)`,
$`\delta^0_{\rho}(v + w) = \delta^0_{\rho}(v) + \delta^0_{\rho}(w) + \binom{p}{2} \cdot \Sigma_i c_i [w_i, v_i] + \Sigma_{i<k} a_{ik} ([v_i, w_k] + [w_i, v_k])`,
where $`c_i` and $`a_{ik}` are the coordinates of {lean}`ρ`. The first correction is the defect of
additivity of $`\pi` in degree zero ({name}`TauCeti.gradedPow_add_zero`), the second the bilinear
expansion of the quadratic brackets $`a_{ik} [\omega_i, \omega_k]`. -/
theorem basisModificationDeltaZero_add [Fintype X] (v w : X → gradedPiece p (freeProP p X) 0)
    (ρ : gradedPiece p (freeProP p X) 1) :
    basisModificationDeltaZero p X (v + w) ρ =
      basisModificationDeltaZero p X v ρ + basisModificationDeltaZero p X w ρ +
        p.choose 2 • ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) •
          gradedBracket p (freeProP p X) 0 0 (w i) (v i) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) 0 0 (v ij.val.1) (w ij.val.2) +
            gradedBracket p (freeProP p X) 0 0 (w ij.val.1) (v ij.val.2)) := by
  simp only [basisModificationDeltaZero_apply, Pi.add_apply, gradedPow_add_zero, map_add,
    AddMonoidHom.add_apply, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_comm (p.choose 2)]
  abel

/-- *The polarization identity for odd {lean}`p`*: $`\pi` is additive in degree zero, so only the
bracket part of {lean}`ρ` obstructs the additivity of $`\delta^0`:
$`\delta^0_{\rho}(v + w) = \delta^0_{\rho}(v) + \delta^0_{\rho}(w) + \Sigma_{i<k} a_{ik} ([v_i, w_k] + [w_i, v_k])`.
-/
theorem basisModificationDeltaZero_add_of_odd [Fintype X] (hp : Odd p)
    (v w : X → gradedPiece p (freeProP p X) 0) (ρ : gradedPiece p (freeProP p X) 1) :
    basisModificationDeltaZero p X (v + w) ρ =
      basisModificationDeltaZero p X v ρ + basisModificationDeltaZero p X w ρ +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) 0 0 (v ij.val.1) (w ij.val.2) +
            gradedBracket p (freeProP p X) 0 0 (w ij.val.1) (v ij.val.2)) := by
  rw [basisModificationDeltaZero_add, choose_two_nsmul_gradedPiece_eq_zero_of_odd hp]
  abel

/-- *The polarization identity for $`p = 2`*: the $`2`-power part of {lean}`ρ` contributes the
brackets $`\Sigma_i c_i [v_i, w_i]` of the two families, and the bracket part its bilinear
expansion:
$`\delta^0_{\rho}(v + w) = \delta^0_{\rho}(v) + \delta^0_{\rho}(w) + \Sigma_i c_i [v_i, w_i] + \Sigma_{i<k} a_{ik} ([v_i, w_k] + [w_i, v_k])`.
-/
theorem basisModificationDeltaZero_add_of_two [Fintype X] (hp : p = 2)
    (v w : X → gradedPiece p (freeProP p X) 0) (ρ : gradedPiece p (freeProP p X) 1) :
    basisModificationDeltaZero p X (v + w) ρ =
      basisModificationDeltaZero p X v ρ + basisModificationDeltaZero p X w ρ +
        ∑ i, (degreeOneBasis p X).repr ρ (Sum.inl i) •
          gradedBracket p (freeProP p X) 0 0 (v i) (w i) +
        ∑ ij : {ij : X × X // ij.1 < ij.2}, (degreeOneBasis p X).repr ρ (Sum.inr ij) •
          (gradedBracket p (freeProP p X) 0 0 (v ij.val.1) (w ij.val.2) +
            gradedBracket p (freeProP p X) 0 0 (w ij.val.1) (v ij.val.2)) := by
  subst hp
  -- Since `gr_1(F)` is killed by `2`, `[w_i, v_i] = -[v_i, w_i] = [v_i, w_i]`.
  have hswap (i : X) : gradedBracket 2 (freeProP 2 X) 0 0 (w i) (v i) =
      gradedBracket 2 (freeProP 2 X) 0 0 (v i) (w i) := by
    have h := gradedCast_gradedBracket_swap (v i) (w i)
    rw [gradedCast_rfl] at h
    rw [h, ZModModule.neg_eq_self]
  simp only [basisModificationDeltaZero_add, Nat.choose_self, one_nsmul, hswap]

/-! ### The quadratic term is not an artifact -/

/-- *A basis modification moving a bracket class by a quadratic term.* In
{forward_lean}`F = freeProP p (Fin 2)` the modification $`x_0 \mapsto x_0 \cdot x_1`,
$`x_1 \mapsto x_1 \cdot x_0`, with classes $`\omega = (\xi_1, \xi_0)`, has deviation
$`\delta^0_{\rho}(\omega) = -\rho` at the bracket class $`\rho = [\xi_0, \xi_1]`: the terms of
$`\delta^0_{\rho}(\omega)` linear in $`\omega` are $`[\xi_1, \xi_1] - [\xi_0, \xi_0] = 0`, and the
quadratic term is $`[\xi_1, \xi_0] = -[\xi_0, \xi_1]`. The induced map $`\theta_*` therefore sends
$`\rho` to $`\rho + \delta^0_{\rho}(\omega) = 0`, as $`[\xi_0 + \xi_1, \xi_1 + \xi_0] = 0` confirms.
For $`p = 2` the class $`-\rho` is nonzero ({name}`TauCeti.gradedBracket_freeProP_two_ne_zero`), so
the quadratic term of $`\delta^0` cannot be dropped. -/
theorem basisModificationDeltaZero_gradedBracket_gradedMkZero_fin_two :
    basisModificationDeltaZero p (Fin 2)
        ![gradedMkZero p (freeProP p (Fin 2)) (of 1), gradedMkZero p (freeProP p (Fin 2)) (of 0)]
        (gradedBracket p (freeProP p (Fin 2)) 0 0 (gradedMkZero p (freeProP p (Fin 2)) (of 0))
          (gradedMkZero p (freeProP p (Fin 2)) (of 1))) =
      -gradedBracket p (freeProP p (Fin 2)) 0 0 (gradedMkZero p (freeProP p (Fin 2)) (of 0))
        (gradedMkZero p (freeProP p (Fin 2)) (of 1)) := by
  have h := basisModificationDeltaZero_degreeOneBasis_inr (p := p)
    ![gradedMkZero p (freeProP p (Fin 2)) (of 1), gradedMkZero p (freeProP p (Fin 2)) (of 0)]
    ⟨(0, 1), by decide⟩
  rw [degreeOneBasis_apply, degreeOneFamily_inr] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gradedBracket_self, sub_self,
    zero_add] at h
  rw [h]
  have hs := gradedCast_gradedBracket_swap (gradedMkZero p (freeProP p (Fin 2)) (of 0))
    (gradedMkZero p (freeProP p (Fin 2)) (of 1))
  rwa [gradedCast_rfl] at hs

end TauCeti.freeProP
