/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Prod.Metric
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian vector fields of split Hamiltonians on a direct sum

On the Euclidean direct sum {forward_lean}`WithLp 2 (V × W)` of two finite-dimensional symplectic
vector spaces, with the direct-sum form $`\omega_1 \oplus \omega_2`
({name}`TauCeti.SymplecticForm.prodL2`), a _split_ Hamiltonian $`(v, w) \mapsto K_1 v + K_2 w`
generates the direct sum of the two Hamiltonian vector fields:

$`X_{K_1 \oplus K_2}(v, w) = (X_{K_1}(v), X_{K_2}(w))`

({forward}`TauCeti.SymplecticForm.hamiltonianVectorField_prodL2`), and so its derivative is the
block sum of the derivatives of the two fields
({forward}`TauCeti.SymplecticForm.fderiv_hamiltonianVectorField_prodL2`). These are the
linear-algebra inputs for splitting linearized Floer operators of split Floer data into their
blocks.

## References

* D. McDuff and D. Salamon, _Introduction to symplectic topology_, 3rd ed., Oxford Graduate Texts
  in Mathematics, 2017, Section 1.1, on Hamiltonian vector fields and product symplectic forms.
-/

public section

open Filter Topology

namespace TauCeti.SymplecticForm

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- *The Hamiltonian vector field of a split Hamiltonian* $`(v, w) \mapsto K_1 v + K_2 w` for the
direct-sum form $`\omega_1 \oplus \omega_2` on {lean}`WithLp 2 (V × W)` is
$`(X_{K_1}(v), X_{K_2}(w))`, at a point where both Hamiltonians are differentiable. -/
theorem hamiltonianVectorField_prodL2 (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {K₁ : V → ℝ} {K₂ : W → ℝ} {p : WithLp 2 (V × W)} (hK₁ : DifferentiableAt ℝ K₁ p.fst)
    (hK₂ : DifferentiableAt ℝ K₂ p.snd) :
    (ω₁.prodL2 ω₂).hamiltonianVectorField (fun q ↦ K₁ q.fst + K₂ q.snd) p =
      WithLp.toLp 2 (ω₁.hamiltonianVectorField K₁ p.fst, ω₂.hamiltonianVectorField K₂ p.snd) := by
  have hd : HasFDerivAt (fun q : WithLp 2 (V × W) ↦ K₁ q.fst + K₂ q.snd)
      ((fderiv ℝ K₁ p.fst).comp (WithLp.fstL 2 ℝ V W) +
        (fderiv ℝ K₂ p.snd).comp (WithLp.sndL 2 ℝ V W)) p :=
    (hK₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V W).hasFDerivAt).add
      (hK₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V W).hasFDerivAt)
  refine ((eq_hamiltonianVectorField_iff _ _ _ _).2 fun v ↦ ?_).symm
  simp [hd.fderiv]

/-- *The derivative of the Hamiltonian vector field of a split Hamiltonian* is the block sum of
the derivatives of the Hamiltonian vector fields of its two summands, at a point near which both
Hamiltonians are $`C^2`. -/
theorem fderiv_hamiltonianVectorField_prodL2 (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    {K₁ : V → ℝ} {K₂ : W → ℝ} {p : WithLp 2 (V × W)} (hK₁ : ContDiffAt ℝ 2 K₁ p.fst)
    (hK₂ : ContDiffAt ℝ 2 K₂ p.snd) :
    fderiv ℝ ((ω₁.prodL2 ω₂).hamiltonianVectorField fun q ↦ K₁ q.fst + K₂ q.snd) p =
      (fderiv ℝ (ω₁.hamiltonianVectorField K₁) p.fst).withLpProdMap 2
        (fderiv ℝ (ω₂.hamiltonianVectorField K₂) p.snd) := by
  -- Near `p` both Hamiltonians are differentiable, so the field is the pair of the two fields.
  have hev : ((ω₁.prodL2 ω₂).hamiltonianVectorField fun q ↦ K₁ q.fst + K₂ q.snd) =ᶠ[𝓝 p]
      fun q ↦ WithLp.toLp 2
        (ω₁.hamiltonianVectorField K₁ q.fst, ω₂.hamiltonianVectorField K₂ q.snd) := by
    have h₁ := (WithLp.fstL 2 ℝ V W).continuous.continuousAt.eventually
      (hK₁.eventually (by simp))
    have h₂ := (WithLp.sndL 2 ℝ V W).continuous.continuousAt.eventually
      (hK₂.eventually (by simp))
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    exact hamiltonianVectorField_prodL2 ω₁ ω₂ (hq₁.differentiableAt (by norm_num))
      (hq₂.differentiableAt (by norm_num))
  have hX₁ := (ω₁.contDiffAt_hamiltonianVectorField (n := 1) hK₁).differentiableAt one_ne_zero
  have hX₂ := (ω₂.contDiffAt_hamiltonianVectorField (n := 1) hK₂).differentiableAt one_ne_zero
  have hd := ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.hasFDerivAt.comp p
    ((hX₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V W).hasFDerivAt).prodMk
      (hX₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V W).hasFDerivAt)))
  rw [hev.fderiv_eq]
  exact hd.fderiv.trans (by ext v; simp)

end TauCeti.SymplecticForm
