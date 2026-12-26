/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.EquivEven
public import TauCeti.RepresentationTheory.Spin.Polarization.OddVolume
public import TauCeti.RepresentationTheory.Spin.OddStructure
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Intertwiner
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Odd spinor modules as restricted half-spinors

Let $`V` be an oriented real inner product space of odd dimension $`n = 2\mathcal{l} + 1` with
$`Q(v) = -\|v\|^2`, and let $`V \oplus \mathbb{R}` be the $`L^2` product with the form
$`Q_1 (m, r) = Q m - r^2`, again $`Q_1(x) = -\|x\|^2`, and the new unit vector $`e_0 = (0, 1)`. The
complexified dimension-raising map
$`\psi : \operatorname{C\ell}(\mathbb{C} \otimes V, Q_{\mathbb{C}}) \to \operatorname{C\ell}(\mathbb{C} \otimes (V \oplus \mathbb{R}), Q_{1,\mathbb{C}})`,
$`c(v) \mapsto c(e_0) c(v)`, lands in the even part, so
$`\operatorname{C\ell}(\mathbb{C} \otimes V, Q_{\mathbb{C}})` acts through $`\psi` on each
half-spinor space $`S^{\mu}`, the $`\mu`-eigenspace of the chirality element $`\Gamma` of
$`V \oplus \mathbb{R}`, of every module $`S` over
$`\operatorname{C\ell}(\mathbb{C} \otimes (V \oplus \mathbb{R}), Q_{1,\mathbb{C}})`
({name}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction`).

This file identifies these restricted half-spinors of a spinor module $`S` of
$`V \oplus \mathbb{R}`, one on which
$`\operatorname{C\ell}(\mathbb{C} \otimes (V \oplus \mathbb{R}), Q_{1,\mathbb{C}})` acts as the
whole of $`\operatorname{End}_{\mathbb{C}} S`, with the odd spinor modules of $`V`. Take a
polarization of $`\mathbb{C} \otimes V` and a positively oriented orthonormal basis
$`(e_1, f_1, \ldots, e_{\mathcal{l}}, f_{\mathcal{l}}, u)` of $`V` adapted to it, as in
{name}`TauCeti.SpinPolarizationData.spinAction_complexVolume`, so that the central volume element
$`\omega_{\mathbb{C}}` of $`V` acts on the spinor module $`\bigwedge W` by $`i \lambda`, where
$`\lambda = \pm i` is the line coordinate of $`u`. Orient $`V \oplus \mathbb{R}` by
$`(e_1, f_1, \ldots, u, e_0)`. Then $`\omega_{\mathbb{C}}` acts on $`S^{\mu}` through $`\psi` by
$`-\mu` ({name}`CliffordAlgebra.EquivEven.eigenspaceComplexVolumeAction_complexVolume`), and for the
matching label $`i \lambda = -\mu` there is a linear isomorphism

  $`T : \bigwedge W \simeq S^{\mu}`,  $`T (x \cdot s) = \psi(x) \cdot T s`,

unique up to a scalar. Thus the odd module labelled $`\omega_{\mathbb{C}} = 1` ($`\lambda = -i`) is
the restriction of the negative half-spinors $`S^-` of $`V \oplus \mathbb{R}`, and the odd module
labelled $`\omega_{\mathbb{C}} = -1` ($`\lambda = i`) is the restriction of the positive
half-spinors $`S^+`. Orienting $`V \oplus \mathbb{R}` instead by $`(e_0, e_1, f_1, \ldots, u)`, the
opposite orientation since $`n + 1` is even, interchanges the two: $`\omega_{\mathbb{C}}` acts on
$`S^{\mu}` by $`\mu`, and $`\bigwedge W \simeq S^{\mu}` for $`i \lambda = \mu`.

The proof compares even parts. The even Clifford algebra of $`V` acts on $`\bigwedge W` as the whole
of $`\operatorname{End}_{\mathbb{C}}(\bigwedge W)`
({name}`TauCeti.SpinPolarizationData.evenCliffordEquivEnd`), both spaces have dimension
$`2^{\mathcal{l}}`, and a rescaling of the odd element $`\omega_{\mathbb{C}}` acts by the identity
on both, so {name}`CliffordAlgebra.exists_linearEquiv_apply_eq_apply_of_mem_odd` applies.

## Main results

* {forward}`TauCeti.SpinPolarizationData.exists_linearEquiv_eigenspaceComplexVolume`: for
  $`V \oplus \mathbb{R}` oriented by $`(e_1, \ldots, e_n, e_0)`, the adapted odd spinor module
  $`\bigwedge W` is isomorphic to the restricted half-spinors $`S^{\mu}` with $`i \lambda = -\mu`,
  uniquely up to a scalar.
* {forward}`TauCeti.SpinPolarizationData.exists_linearEquiv_eigenspaceComplexVolume_of_cons`: the
  same for the orientation $`(e_0, e_1, \ldots, e_n)`, with $`i \lambda = \mu`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §3 and §5.
-/

public section

noncomputable section

namespace TauCeti.SpinPolarizationData

open CliffordAlgebra CliffordAlgebra.EquivEven Module
open scoped TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : QuadraticForm ℝ V} {Q₁ : QuadraticForm ℝ (WithLp 2 (V × ℝ))}
  (P : SpinPolarizationData (Q.baseChange ℂ))
  {ℓ : ℕ} [Fact (finrank ℝ V = 2 * ℓ + 1)] [Fact (finrank ℝ (WithLp 2 (V × ℝ)) = 2 * ℓ + 1 + 1)]
  {o : Orientation ℝ V (Fin (2 * ℓ + 1))}
  {o' : Orientation ℝ (WithLp 2 (V × ℝ)) (Fin (2 * ℓ + 1 + 1))}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hQ₁ : ∀ x, Q₁ x = Q' Q (WithLp.ofLp x))
  (b : OrthonormalBasis (Fin (2 * ℓ + 1)) ℝ V) (hb : b.toBasis.orientation = o)
  -- Term-mode index bounds, as in `TauCeti.SpinPolarizationData.spinAction_complexVolume`.
  (hbW : ∀ k : Fin ℓ,
    1 ⊗ₜ b ⟨2 * k, k.two_mul_val_lt_two_mul_add_one⟩ -
      Complex.I ⊗ₜ b ⟨2 * k + 1, k.two_mul_val_add_one_lt_two_mul_add_one⟩ ∈ P.W)
  (hbW' : ∀ k : Fin ℓ,
    1 ⊗ₜ b ⟨2 * k, k.two_mul_val_lt_two_mul_add_one⟩ +
      Complex.I ⊗ₜ b ⟨2 * k + 1, k.two_mul_val_add_one_lt_two_mul_add_one⟩ ∈ P.W')
  (hline : 1 ⊗ₜ b (Fin.last (2 * ℓ)) ∈ P.line)
  {S : Type*} [AddCommGroup S] [Module ℂ S] [Module (CliffordAlgebra (Q₁.baseChange ℂ)) S]
  [IsScalarTower ℂ (CliffordAlgebra (Q₁.baseChange ℂ)) S] [FiniteDimensional ℂ S]
  (hS : Function.Bijective
    (Algebra.lsmul ℂ ℂ S : CliffordAlgebra (Q₁.baseChange ℂ) →ₐ[ℂ] Module.End ℂ S))

include hQ hQ₁ hb hbW hbW' hS

/-- The comparison behind both orientations: if $`\omega_{\mathbb{C}}` acts on $`S^{\mu}` through
$`\psi` by the same scalar $`i \lambda` by which it acts on $`\bigwedge W`, then
$`\bigwedge W \simeq S^{\mu}` as
$`\operatorname{C\ell}(\mathbb{C} \otimes V, Q_{\mathbb{C}})`-modules, uniquely up to a scalar. -/
private theorem exists_linearEquiv_of_eigenspaceComplexVolumeAction_complexVolume {μ : ℂ}
    (hμ : μ = 1 ∨ μ = -1)
    (h : eigenspaceComplexVolumeAction (E := S) hQ₁ o' μ (complexVolume Q o) =
      algebraMap ℂ _ (Complex.I * P.lineCoordinate ⟨_, hline⟩)) :
    ∃ T : ExteriorAlgebra ℂ P.W ≃ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
      (∀ x s, T (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (T s)) ∧
      ∀ U : ExteriorAlgebra ℂ P.W →ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
        (∀ x s, U (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (U s)) →
          ∃ c : ℂ, U = c • T.toLinearMap := by
  have hV : finrank ℂ (ℂ ⊗[ℝ] V) = 2 * ℓ + 1 := by
    rw [Module.finrank_baseChange, Fact.out (p := finrank ℝ V = 2 * ℓ + 1)]
  have hQ₁' (x : WithLp 2 (V × ℝ)) : Q₁ x = -‖x‖ ^ 2 :=
    (hQ₁ x).trans (Q'_ofLp_eq_neg_norm_sq hQ x)
  -- The even Clifford algebra of `V` acts on `⋀ W` as all of its endomorphisms.
  have hρ : Function.Bijective ((spinAction _ P).comp (even (Q.baseChange ℂ)).val) := by
    convert (P.evenCliffordEquivEnd (hV ▸ odd_two_mul_add_one ℓ)).bijective using 1
    ext x : 1
    simp
  -- Rescale `ω_ℂ` to act by the identity on both modules; `i λ ≠ 0` since `λ² = Q u = -1`.
  set c := Complex.I * P.lineCoordinate ⟨_, hline⟩
  have hc : c ≠ 0 := by
    rcases P.lineCoordinate_eq_neg_I_or_eq_I hQ b hline with h | h <;> simp [c, h]
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hω : c⁻¹ • complexVolume Q o ∈ evenOdd (Q.baseChange ℂ) 1 := by
    refine Submodule.smul_mem _ _ (involute_eq_neg_iff.1 ?_)
    rw [involute_complexVolume, (odd_two_mul_add_one ℓ).neg_one_pow, neg_one_smul]
  have h₁ : spinAction _ P (c⁻¹ • complexVolume Q o) = 1 := by
    rw [map_smul, P.spinAction_complexVolume hQ b hb hbW hbW' hline, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  have h₂ : eigenspaceComplexVolumeAction (E := S) hQ₁ o' μ (c⁻¹ • complexVolume Q o) = 1 := by
    rw [map_smul, h, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  -- Both modules have dimension `2 ^ ℓ`.
  have hdim : finrank ℂ (ExteriorAlgebra ℂ P.W) =
      finrank ℂ ((Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ) := by
    rw [P.finrank_exteriorAlgebra_W_of_finrank_eq_two_mul_add_one hV,
      finrank_eigenspace_complexVolume_of_bijective_lsmul o' hQ₁' hS (by omega) hμ]
    congr 1
    omega
  obtain ⟨T, hT⟩ := exists_linearEquiv_apply_eq_apply_of_mem_odd hρ hω h₁ h₂ hdim
  exact ⟨T, hT, fun U hU ↦ exists_eq_smul_of_apply_eq_apply hρ.2 hT hU⟩

/-- *The odd spinor modules are the restricted half-spinors of $`V \oplus \mathbb{R}`.* Let
$`(e_1, f_1, \ldots, e_{\mathcal{l}}, f_{\mathcal{l}}, u)` be a positively oriented orthonormal
basis of {lean}`V` adapted to the polarization, so that $`\omega_{\mathbb{C}}` acts on
$`\bigwedge W` by $`i \lambda` with $`\lambda = \pm i` the line coordinate of $`u`, and orient
$`V \oplus \mathbb{R}` by $`(e_1, f_1, \ldots, u, e_0)`. If $`i \lambda = -\mu`, then for every
spinor module {lean}`S` of $`V \oplus \mathbb{R}` there is a linear isomorphism $`T` from
$`\bigwedge W` onto the half-spinor space $`S^{\mu}` intertwining the Fock action with the action
through $`\psi`, and every linear map intertwining them is a scalar multiple of $`T`.

For $`\lambda = -i`, the module labelled $`\omega_{\mathbb{C}} = 1`, this identifies $`\bigwedge W`
with the negative half-spinors $`S^-`; for $`\lambda = i`, the module labelled
$`\omega_{\mathbb{C}} = -1`, with the positive half-spinors $`S^+`. -/
theorem exists_linearEquiv_eigenspaceComplexVolume
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).toBasis.orientation = o') {μ : ℂ}
    (hμ : Complex.I * P.lineCoordinate ⟨_, hline⟩ = -μ) :
    ∃ T : ExteriorAlgebra ℂ P.W ≃ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
      (∀ x s, T (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (T s)) ∧
      ∀ U : ExteriorAlgebra ℂ P.W →ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
        (∀ x s, U (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (U s)) →
          ∃ c : ℂ, U = c • T.toLinearMap := by
  refine exists_linearEquiv_of_eigenspaceComplexVolumeAction_complexVolume P hQ hQ₁ b hb hbW hbW'
    hline hS ?_ ?_
  · rcases P.lineCoordinate_eq_neg_I_or_eq_I hQ b hline with h | h <;>
      rw [h] at hμ <;> [right; left]
    · linear_combination hμ + Complex.I_mul_I
    · linear_combination hμ - Complex.I_mul_I
  · rw [eigenspaceComplexVolumeAction_complexVolume hQ₁ o o' (odd_two_mul_add_one ℓ) b hb
      (b.isOrthoᵢ_associated hQ) ho', hμ]

/-- *Putting $`e_0` first interchanges the labels.* With the basis and polarization as in
{name}`TauCeti.SpinPolarizationData.exists_linearEquiv_eigenspaceComplexVolume`, but
$`V \oplus \mathbb{R}` oriented by $`(e_0, e_1, f_1, \ldots, u)`, the opposite orientation: if
$`i \lambda = \mu`, then $`\bigwedge W` is isomorphic to the half-spinor space $`S^{\mu}` of every
spinor module {lean}`S` of $`V \oplus \mathbb{R}` through $`\psi`, uniquely up to a scalar. Now the
module labelled $`\omega_{\mathbb{C}} = 1` is the restriction of $`S^+` and the module labelled
$`\omega_{\mathbb{C}} = -1` is the restriction of $`S^-`. -/
theorem exists_linearEquiv_eigenspaceComplexVolume_of_cons
    (ho' : ((b.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
      (((Equiv.sumComm _ _).trans finSumFinEquiv).trans
        (finCongr (add_comm 1 (2 * ℓ + 1))))).toBasis.orientation = o') {μ : ℂ}
    (hμ : Complex.I * P.lineCoordinate ⟨_, hline⟩ = μ) :
    ∃ T : ExteriorAlgebra ℂ P.W ≃ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
      (∀ x s, T (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (T s)) ∧
      ∀ U : ExteriorAlgebra ℂ P.W →ₗ[ℂ] (Algebra.lsmul ℂ ℂ S (complexVolume Q₁ o')).eigenspace μ,
        (∀ x s, U (spinAction _ P x s) = eigenspaceComplexVolumeAction hQ₁ o' μ x (U s)) →
          ∃ c : ℂ, U = c • T.toLinearMap := by
  refine exists_linearEquiv_of_eigenspaceComplexVolumeAction_complexVolume P hQ hQ₁ b hb hbW hbW'
    hline hS ?_ ?_
  · rcases P.lineCoordinate_eq_neg_I_or_eq_I hQ b hline with h | h <;>
      rw [h] at hμ <;> [left; right]
    · linear_combination -hμ - Complex.I_mul_I
    · linear_combination -hμ + Complex.I_mul_I
  · rw [eigenspaceComplexVolumeAction_complexVolume_of_cons hQ₁ o o' (odd_two_mul_add_one ℓ) b hb
      (b.isOrthoᵢ_associated hQ) ho', hμ]

end TauCeti.SpinPolarizationData
