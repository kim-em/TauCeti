/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Rational

set_option doc.verso true

/-!
# Rational Heisenberg translations of matrix slices

For a splitting $`D = (k, l, \iota)` of $`V` over $`V_0`, the theta value of a rational matrix slice
of a datum on $`\operatorname{Hom}(V, T)` transforms by translation of its index. The action of a
rational matrix $`Y` shifts the index by $`Y k`. In particular the rational maps
$`Z (c (k \mid \iota))^{H} J` used in the decay argument for theta terms preserve each such value.

The original form $`\theta` is lattice-invariant. The measure $`\mu` and bounded form $`\theta_0` on
the core are arbitrary.

## Attribution

The invariance for $`Y k = 0` and the frame specialization come from
the source's lemma theta\_homSlice\_rho\_ratMap and
the source's lemma theta\_homSlice\_rho\_ratMap\_frame in
[src/Lib/Weil/DualPair/ThetaIntegrals.lean][ThetaIntegrals] of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean). Here we compute the shift for arbitrary $`Y`.

[ThetaIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)

variable (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- Translating by a rational map $`Y : V \to T` sends the theta value of the matrix slice at
$`x_T^{-1} \xi` to that at $`x_T^{-1} (\xi + Y k)`. In particular a map killing {name}`k` fixes
every such value. -/
theorem apply_homSlice_dataHeisenbergRep_rationalVectors (ξ : Matrix n' p E) (Y : Matrix n' n E)
    (f : W.spaceOfData (pairSigns s' s)) :
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.dataHeisenbergRep (pairSigns s' s) ((V.hom T).rationalVectors (vec Yᵀ)) f)) =
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * (ξ + Y * D.k).map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * (ξ + Y * D.k).map (algebraMap E _)) f) := by
  rw [homSlice_inv_frame_mul_map, homSlice_inv_frame_mul_map,
    (D.homSource T).apply_slice_rationalVectors_dataHeisenbergRep W μ θ₀ hθ,
    homSource_lCoord, ← vec_mul_eq_mulVec, transpose_add, transpose_mul, vec_add]

include hθ in
/-- The translations by the rational maps $`Z (c (k \mid \iota))^{H} J` used in the decay argument
for theta terms fix the theta values of all rational matrix slices. -/
theorem apply_homSlice_dataHeisenbergRep_rationalVectors_frame (ξ : Matrix n' p E) (c : E)
    (Z : Matrix n' (p ⊕ n₀) E) (f : W.spaceOfData (pairSigns s' s)) :
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.dataHeisenbergRep (pairSigns s' s) ((V.hom T).rationalVectors
        (vec (Z * (c • D.k.fromCols D.ι)ᴴ * V.gram)ᵀ)) f)) =
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f) := by
  have hk : (D.k.fromCols D.ι)ᴴ * V.gram * D.k = 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul, D.gram_kk,
      D.gram_ιk, fromRows_zero]
  rw [D.apply_homSlice_dataHeisenbergRep_rationalVectors T W μ θ₀ hθ, conjTranspose_smul,
    Matrix.mul_assoc Z, Matrix.mul_assoc Z, Matrix.smul_mul, Matrix.smul_mul, hk, smul_zero,
    Matrix.mul_zero, add_zero]

end TauCeti.IsotropicSplitting
