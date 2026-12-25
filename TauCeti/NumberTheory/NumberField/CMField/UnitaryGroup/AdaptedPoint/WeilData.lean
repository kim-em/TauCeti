/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted points from Weil data

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`. Adapted
points exist ({name}`TauCeti.IsotropicSplitting.exists_isAdapted`) once there are integral finite
adeles $`c` and $`\varepsilon` with $`\operatorname{conj}(c) \cdot c = -1` and
$`\varepsilon + \operatorname{conj}(\varepsilon) = 1`. When the CM field $`E` contains primitive
fourth and seventh roots of unity, $`c` is supplied by
{name}`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`, and Weil data $`W` of $`E` supply
$`\varepsilon` as the image of their trace-one element ({name}`TauCeti.WeilData.traceOne`). So
adapted points exist for every $`t \in \operatorname{GL}_p(\mathbb{A})`, with no constants to
choose.

## Main results

* {forward}`TauCeti.IsotropicSplitting.exists_isAdapted_of_isPrimitiveRoot`: adapted points, with
  their frame data and integral constants, exist for Weil data with primitive fourth and seventh
  roots of unity.

## References

Ported from the construction of adapted points in [src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm]
of https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)

include W in
/-- *Adapted points exist* for a CM field with Weil data containing primitive fourth and seventh
roots of unity: for every $`t \in \operatorname{GL}_p(\mathbb{A})` there are integral finite adeles
$`c` and $`\varepsilon` with $`\operatorname{conj}(c) \cdot c = -1` and
$`\varepsilon + \operatorname{conj}(\varepsilon) = 1`, a point $`\gamma \in G(s)` adapted to
{lean}`t` and a bijection $`e : (p \oplus p) \oplus n_0 \simeq n` such that $`s \circ e` is the sign
vector of $`H_p \oplus V_0` and the matrix of $`\gamma` with columns reordered by $`e` is
$`(x^{-1} l (t^{-1})^*, x^{-1} k t, x^{-1} \iota x_0) \cdot \operatorname{diag}(x_H, 1)`, with
$`x_H` the adelic frame of the hyperbolic space $`H_p` of $`c` and $`\varepsilon`. -/
theorem exists_isAdapted_of_isPrimitiveRoot {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ (c ε : 𝔸ᶠ[E]) (hc : star c * c = -1) (hε : ε + star ε = 1),
      c ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ε ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∧
        (D.adelicFramesAt 1 t).1 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0
              (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)) =
          (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e ∧
        (D.adelicFramesAt 1 t).2 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) =
          (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  have hνO := (ν : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
  exact ⟨_, _, _, hε, hνO, W.algebraMap_traceOne_mem_integralAdeles,
    D.exists_isAdapted (IsCMField.coe_star_mul_self_eq_neg_one hν) hε hνO
      W.algebraMap_traceOne_mem_integralAdeles t⟩

end TauCeti.IsotropicSplitting
