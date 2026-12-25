/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Basis
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rapid decay of theta kernels of a pair under support conditions

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, containing a primitive fourth and
a primitive seventh root of unity, $`S`, $`T` hermitian spaces with adelic frames of signs $`s` on
$`n` and $`s'` on $`n'`, $`a`, $`b` automorphic characters of $`U(1)`, $`\omega_{a,b}` the Weil
representation of $`G(s) \times G(s')` on the space of data of $`\operatorname{Hom}(S, T)` and
$`\theta_{a,b}(f; g, h) = \theta(\omega_{a,b}(g, h) f)` its theta kernel
({name}`TauCeti.WeilData.pairTheta`), for a bounded form $`\theta` invariant under the rational
vectors of $`\operatorname{Hom}(S, T)`, for instance a theta functional of
$`\operatorname{Hom}(S, T)`.

Let $`\varphi : \mathbb{A}_f \to R` be a ring homomorphism to a nonzero semiring, $`P` a set of
finite places disjoint from its conjugate, $`\Psi` Schwartz–Bruhat above $`P` on finite adelic
$`n' \times n` maps and $`f_0` a finite datum, for instance the vacuum. If $`\varphi(y)^T` has a
left inverse for every $`y` with $`\Psi(y) \ne 0`, the theta kernel of $`v \otimes \Psi\cdot f_0`
decays rapidly in $`h`:
$`|\theta_{a,b}(v \otimes \Psi\cdot f_0; g, h)| \operatorname{ht}(h)^N \le C M_M(v) \operatorname{ht}(g)^B`.
If instead $`\varphi(y)` has a left inverse for every such $`y`, it decays rapidly in $`g`. In the
first case, for $`v` of finite moments, the datum $`v \otimes \Psi\cdot f_0` is target-bounded for
the theta kernel of the pair.

## Main results

* {forward}`TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_onto`: rapid decay in $`h`
  for data supported on maps $`y` with $`\varphi(y)^T` left invertible.
* {forward}`TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_injective`: rapid decay in
  $`g` for data supported on maps $`y` with $`\varphi(y)` left invertible.
* {forward}`TauCeti.WeilData.isTargetBounded_realIntegrated_schrodingerOp_of_onto`: data supported
  on maps $`y` with $`\varphi(y)^T` left invertible, with a Fock vector of finite moments, are
  target-bounded.

## References

* S. S. Kudla and S. Rallis, _A regularized Siegel–Weil formula: the first term identity_, Ann. of
  Math. (2) 140 (1994), 1–80. The decay statements adapt their regularisation of theta integrals
  to data on the space of data, with short pairs of rational vectors in place of Siegel sets.

## Attribution

Ported from the source's decay theorem for the pair theta kernel in the onto case and
[New.pairTheta\_decay\_of\_injective][KernelDecay-465] in
[src/Lib/Weil/DualPair/KernelDecay.lean][KernelDecay], with the support steps the source's lemma
that a coordinate matrix times a map is nonzero and the source's lemma that a map times a coordinate
matrix is nonzero of
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean][ShortIsotropicVectors], of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), and target-boundedness from the source's target-boundedness
lemma for exchange data read at a point in
[src/Lib/Weil/DualPair/ThetaIntegrals.lean][ThetaIntegrals] there. There $`\theta` is the theta
functional of $`\operatorname{Hom}(S, T)`; here it is any bounded form invariant under the rational
vectors.

[KernelDecay]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean
[KernelDecay-465]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean#L465
[ShortIsotropicVectors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ThetaIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField Module
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [Semiring R] [Nontrivial R]

/-! ### Rapid decay -/

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {P : Set (HeightOneSpectrum (𝓞 E))}

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- *Rapid decay in $`h` for data on maps $`y` with $`\varphi(y)^T` left invertible.* Let {lean}`θ`
be a bounded form invariant under the rational vectors of $`\operatorname{Hom}(S, T)`,
$`\varphi : \mathbb{A}_f \to R` a ring homomorphism to a nonzero semiring, {lean}`P` disjoint from
its conjugate, {lean}`Ψ` Schwartz–Bruhat above {lean}`P` on finite adelic $`n' \times n` maps such
that $`\varphi(y)^T` has a left inverse whenever $`\Psi(y) \ne 0`, and {lean}`f₀` a finite datum.
For every {lean}`N` there are $`B`, $`M`, $`C` with
$`|\theta_{a,b}(v \otimes \Psi\cdot f_0; g, h)| \operatorname{ht}_T(h)^N \le C M_M(v) \operatorname{ht}_S(g)^B`
for all $`g`, $`h` and all Fock vectors $`v` of finite moment $`M_M(v)`. -/
theorem exists_norm_pairTheta_mul_height_pow_le_of_onto
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (φ : 𝔸ᶠ[E] →+* R) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (h_onto : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n R, L * ((of (Function.curry y)).map φ)ᵀ = 1)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            f₀)) (g, h)‖ * T.height h ^ N ≤
        C * (Fock.moment M v).toReal * S.height g ^ B := by
  -- The abstract estimate for `ℓ = θ`, `ρ = ht(g)`, `H = ht(h)`, with a short isotropic vector of
  -- `T · h` and a short basis of `S · g`.
  obtain ⟨Y, A, h_growth⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_norm_theta_omega_le
  simp only [pairThetaKernel_omega, pairThetaKernel_theta] at h_growth
  obtain ⟨K, -, h_basis⟩ := S.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ
    hf₀ N A Y K Unit n
  refine ⟨N + 2 * A, N + A, C, fun v g h hv ↦ ?_⟩
  rw [pairTheta_apply]
  refine h_decay S T v g h θ (S.height g) (T.height h) hv (S.one_le_height g) (T.height_pos h)
    (h_growth g h) fun hH ↦ ?_
  obtain ⟨d, hd_mem, hd_ne, hd_iso, hd_len⟩ :=
    T.exists_isotropic_vectorLength_eq_inv_height (one_lt_two.trans hH)
  obtain ⟨c, hc_short⟩ := h_basis g
  refine ⟨fun _ ↦ d, c, 2 / T.height h, K * S.height g,
    { mem_lattice_target := fun _ ↦ hd_mem
      vectorLength_target_le := fun _ ↦ hd_len.trans_le ?_
      mem_lattice_source := fun j ↦ (hc_short j).1
      vectorLength_source_le := fun j ↦ (hc_short j).2
      mul_le := (mul_comm _ _).le
      isotropic := .inl fun _ _ ↦ by rwa [FramedHermitianSpace.gramForm_apply]
      invariant := fun z f ↦ by
        rw [dataHeisenbergRep_eq]
        exact isLatticeInvariant_iff.1 hθ _ f
      support_or_mean_eq_zero := .inl fun y hy ↦ ?_ }⟩
  · rw [inv_eq_one_div]
    gcongr
    exact one_le_two
  · -- `c′ = (x_S g)_f⁻¹ c` is invertible, as `c` is a basis.
    have h_supp := φ.conjTranspose_mul_mul_ne_zero_of_transpose (MulOpposite.op h • T).frame.2⁻¹
      hd_ne ((MulOpposite.op g • S).isUnit_of_snd_rationalVectors c).unit (h_onto y hy)
    rw [IsUnit.unit_spec] at h_supp
    simpa only [FramedHermitianSpace.rationalVectors_apply, replicateCol] using h_supp

/-- *Data supported on maps with left invertible transpose are target-bounded.* Let {lean}`θ`,
{lean}`φ`, {lean}`P`, {lean}`Ψ` and {lean}`f₀` be as in
{name}`TauCeti.WeilData.exists_norm_pairTheta_mul_height_pow_le_of_onto`. For a Fock vector
{lean}`v` of finite moments, there are $`C` and $`B` with
$`|\theta_{a,b}(v \otimes \Psi\cdot f_0; g, h)| \le C \operatorname{ht}_S(g)^B` for all $`g` and
$`h`: the datum $`v \otimes \Psi\cdot f_0` is target-bounded for the theta kernel of the pair. -/
theorem isTargetBounded_realIntegrated_schrodingerOp_of_onto
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (φ : 𝔸ᶠ[E] →+* R) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (h_onto : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n R, L * ((of (Function.curry y)).map φ)ᵀ = 1)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s))
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).IsTargetBounded (W.realIntegrated (pairSigns s' s) v
      (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀)) := by
  -- Rapid decay with the exponent `N = 0` of the height of `h`.
  obtain ⟨B, M, C, h_decay⟩ :=
    W.exists_norm_pairTheta_mul_height_pow_le_of_onto h₄ h₇ a b hθ φ hc hΨ h_onto hf₀ 0
  rw [FramedHermitianSpace.ThetaKernel.isTargetBounded_iff]
  refine ⟨fun g ↦ C * (Fock.moment M v).toReal * S.height g ^ B,
    S.hasModerateGrowth_iff.2 ⟨|C * (Fock.moment M v).toReal|, B, fun g ↦ ?_⟩, fun g h ↦ ?_⟩
  · rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (S.height_pos g)]
  · simpa only [pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply, pow_zero, mul_one]
      using h_decay v g h (hv.moment_ne_top M)

/-- *Rapid decay in $`g` for data on maps $`y` with $`\varphi(y)` left invertible.* Let {lean}`θ` be
a bounded form invariant under the rational vectors of $`\operatorname{Hom}(S, T)`,
$`\varphi : \mathbb{A}_f \to R` a ring homomorphism to a nonzero semiring, {lean}`P` disjoint from
its conjugate, {lean}`Ψ` Schwartz–Bruhat above {lean}`P` on finite adelic $`n' \times n` maps such
that $`\varphi(y)` has a left inverse whenever $`\Psi(y) \ne 0`, and {lean}`f₀` a finite datum. For
every {lean}`N` there are $`B`, $`M`, $`C` with
$`|\theta_{a,b}(v \otimes \Psi\cdot f_0; g, h)| \operatorname{ht}_S(g)^N \le C M_M(v) \operatorname{ht}_T(h)^B`
for all $`g`, $`h` and all Fock vectors $`v` of finite moment $`M_M(v)`. -/
theorem exists_norm_pairTheta_mul_height_pow_le_of_injective
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (φ : 𝔸ᶠ[E] →+* R) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    (h_inj : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' R, L * (of (Function.curry y)).map φ = 1)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      ‖W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            f₀)) (g, h)‖ * S.height g ^ N ≤
        C * (Fock.moment M v).toReal * T.height h ^ B := by
  -- The abstract estimate for `ℓ = θ`, `ρ = ht(h)`, `H = ht(g)`, with a short basis of `T · h`
  -- and a short isotropic vector of `S · g`.
  obtain ⟨Y, A, h_growth⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).swap.exists_norm_theta_omega_le
  obtain ⟨K, -, h_basis⟩ := T.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ
    hf₀ N A Y K n' Unit
  refine ⟨N + 2 * A, N + A, C, fun v g h hv ↦ ?_⟩
  rw [pairTheta_apply]
  refine h_decay S T v g h θ (T.height h) (S.height g) hv (T.one_le_height h) (S.height_pos g)
    (fun f ↦ ?_) fun hH ↦ ?_
  · simpa using h_growth h g f
  obtain ⟨d, hd_short⟩ := h_basis h
  obtain ⟨c, hc_mem, hc_ne, hc_iso, hc_len⟩ :=
    S.exists_isotropic_vectorLength_eq_inv_height (one_lt_two.trans hH)
  refine ⟨d, fun _ ↦ c, K * T.height h, 2 / S.height g,
    { mem_lattice_target := fun i ↦ (hd_short i).1
      vectorLength_target_le := fun i ↦ (hd_short i).2
      mem_lattice_source := fun _ ↦ hc_mem
      vectorLength_source_le := fun _ ↦ hc_len.trans_le ?_
      mul_le := le_rfl
      isotropic := .inr fun _ _ ↦ by rwa [FramedHermitianSpace.gramForm_apply]
      invariant := fun z f ↦ by
        rw [dataHeisenbergRep_eq]
        exact isLatticeInvariant_iff.1 hθ _ f
      support_or_mean_eq_zero := .inl fun y hy ↦ ?_ }⟩
  · rw [inv_eq_one_div]
    gcongr
    exact one_le_two
  · -- `d′ = (x_T h)_f⁻¹ d` is invertible, as `d` is a basis.
    have h_supp := φ.conjTranspose_mul_mul_ne_zero
      ((MulOpposite.op h • T).isUnit_of_snd_rationalVectors d).unit
      (MulOpposite.op g • S).frame.2⁻¹ hc_ne (h_inj y hy)
    rw [IsUnit.unit_spec] at h_supp
    simpa only [FramedHermitianSpace.rationalVectors_apply, replicateCol] using h_supp

end WeilData

end TauCeti
