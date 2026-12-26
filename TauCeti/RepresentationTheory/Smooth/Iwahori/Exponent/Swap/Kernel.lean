/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Step
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.RepresentationTheory.GL.Invariants
import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
import TauCeti.RepresentationTheory.Smooth.Iwahori.SwapAverage
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjacent-swap exponents on the kernel of a pro-$`p` Iwahori exponent

Let $`K` be a valued field with valuation subring
$`\mathcal{O} := \operatorname{valuationSubring}(v)`, let $`m` be a finite linearly ordered index
type, let $`I_1 \subseteq \operatorname{GL}_m(K)` be the image of the pro-$`p` Iwahori subgroup
$`\operatorname{iwahoriOne}(m, \mathcal{O})` ({name}`TauCeti.iwahoriOne`) (assumed compact with
invertible pro-order over a commutative ring $`R`), and let $`\rho` be a smooth $`R`-linear
representation of $`\operatorname{GL}_m(K)` on $`V`.

Given adjacent indices $`a \lessdot b`, the simple reflection
$`s = \operatorname{permutationGL}(\operatorname{swap}(a, b))` ({name}`TauCeti.permutationGL`,
{name}`Equiv.swap`), and an exponent $`\mathcal{l}` (an $`R`-linear map from $`V` to $`W`) for
$`I_1` and the dominant diagonal submonoid $`T^+` whose character agrees on $`T^+` with $`\xi'` (a
monoid homomorphism from $`m \to K^\times` to $`R`), this file establishes:

* {forward}`Representation.IsExponent.map_apply_permutationGL_swap_diagGL`: moving a dominant
  diagonal matrix {name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal`
  of $`t` past {name (full := TauCeti.permutationGL)}`permutationGL` applied to {name}`Equiv.swap`
  of $`a` and $`b` pulls out $`\xi'(t \circ \operatorname{swap}(a, b))` on $`V^{I_1}` whenever any
  element of valuation $`< 1` absorbs the valuation drop from $`t(b)` to $`t(a)`.
* {forward}`Representation.IsExponent.map_apply_permutationGL_swap_uOperator_of_valuation_eq`: for
  any value group $`\Gamma_0`, dominant $`t : m \to K^x` with {name}`Valued.v` of $`t(a)` equal to
  {name}`Valued.v` of $`t(b)` (that is, $`v(t(a)) = v(t(b))`), and $`z \in V^{I_1}`,
  $`\mathcal{l}(\rho(s, U_t(z))) = \xi'(t \circ \operatorname{swap}(a, b)) \cdot \mathcal{l}(\rho(s, z))`.
* {forward}`Representation.IsExponent.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step`:
  when $`\Gamma_0 = \mathbb{Z}^{m0}` and $`v(\varpi) = \exp(-1)`, the quadratic relation at the step
  cocharacter $`\operatorname{stepTorus}(\varpi, b)` ({name}`TauCeti.stepTorus`).
* {forward}`Representation.IsExponent.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero`,
  {forward}`Representation.IsExponent.map_apply_permutationGL_swap_uOperator_of_map_eq_zero`,
  {forward}`Representation.IsExponent.map_apply_permutationGL_swap_smoothAverage_of_map_eq_zero`,
  and
  {forward}`Representation.IsExponent.map_apply_permutationGL_swap_smoothAverage_normalizedTorusChar`:
  on $`V^{I_1} \cap \ker \mathcal{l}`, $`\mathcal{l} \circ \rho s` (and
  $`\mathcal{l} \circ \rho s \circ e_{I_1}` on $`\ker \mathcal{l}`) is an eigenfunctional of $`U_t`
  for every dominant $`t`, with swapped character
  $`\xi_{\mathrm{swap}}(t) = \xi'(t \circ \operatorname{swap}(a, b)) \cdot \delta(t(a) / t(b))`.
* {forward}`Representation.IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul` and
  {forward}`Representation.IsExponent.comp_permutationGL_swap_normalizedTorusChar_sub_smul`:
  composing $`\mathcal{l} \circ \rho s \circ e_{I_1}` with
  $`\rho(\operatorname{diag}(w_0)) \circ e_{I_1} - \xi'(w_0) \cdot \operatorname{id}` yields a
  functional satisfying {name}`Representation.IsExponent` for $`\xi_{\mathrm{swap}}` (in particular
  for $`\operatorname{normalizedTorusChar}(\delta, \theta \circ \operatorname{swap}(a, b))`
  ({name}`TauCeti.normalizedTorusChar`)).

## References

* J. Bernstein and A. Zelevinsky, _Induced representations of reductive $`p`-adic groups. I_,
  Ann. Sci. Éc. Norm. Supér. (4) *10* (1977), 441–472.
* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC),
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  (the source's lemma moving a transvection past a diagonal compact mean, the source's quadratic
  relation at the step torus, the source's vanishing lemma for the swapped compact mean, and the
  swapped-exponent construction in the source's sorted-exponent existence theorem), generalized from
  {forward_lean}`GL (Fin N)` over $`\mathbb{C}` to any finite linearly ordered index type $`m`, any
  commutative ring $`R`, and any $`R`-module $`W`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix WithZero

namespace Representation

section EqualValuation

variable {R K Γ₀ V W m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W}

/-- For adjacent indices {lean}`a ⋖ b`, a dominant $`t : m \to K^x` whose valuation drop from
{lean}`t b` to {lean}`t a` is absorbed by any element of valuation $`< 1`, and $`z \in V^{I_1}`,
moving {lean}`GeneralLinearGroup.diagonal t` past
{name (full := TauCeti.permutationGL)}`permutationGL` applied to {name}`Equiv.swap` of $`a` and $`b`
pulls out {lean}`ξ' (t ∘ Equiv.swap a b)`. -/
theorem IsExponent.map_apply_permutationGL_swap_diagGL
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {a b : m} (hab : a ⋖ b) {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K))
    (hdrop : ∀ x : K, Valued.v x < 1 → Valued.v x * Valued.v (t b : K) ≤ Valued.v (t a : K))
    {z : V} (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ (GeneralLinearGroup.diagonal t) z)) =
      ξ' (t ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let σ : Equiv.Perm m := Equiv.swap a b
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL, Equiv.swap_inv]
  refine hℓ.map_apply_diagGL_mul_permutationGL (ξ' := ξ')
    (fun s hs ↦ hξ s hs) (τ := OrderDual.toDual)
    (fun g hg hdiag ↦ hz ⟨g,
      TauCeti.mem_map_iwahoriOne_of_mem_map_parahoricSubgroup_toDual _ hg hdiag⟩)
    σ (t ∘ σ) fun i j hji ↦ ?_
  simp only [Function.comp_apply, σ, Equiv.swap_apply_self]
  by_cases h : j ≤ i
  · exact Or.inl (heq.le_iff_le.mp (ht h))
  · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by
      have := lt_of_not_ge h
      have : ∀ x, a < x → b ≤ x := fun x hx ↦ hab.ge_of_gt hx
      have : ∀ x, x < b → x ≤ a := fun x hx ↦ hab.le_of_lt hx
      grind [hab.lt]
    refine Or.inr ⟨OrderDual.toDual_le_toDual.mpr hab.le, fun x hx ↦ ?_⟩
    rw [← map_mul]
    exact heq.le_iff_le.mp (by rw [map_mul]; exact hdrop x (heq.lt_one_iff_lt_one.mpr hx))

/-- For adjacent indices {lean}`a ⋖ b`, a dominant $`t : m \to K^x` with {name}`Valued.v` of $`t(a)`
equal to {name}`Valued.v` of $`t(b)` (that is, $`v(t(a)) = v(t(b))`), and $`z \in V^{I_1}`, the
pro-$`p` Iwahori average in $`U_t` drops out under
$`\mathcal{l} \circ \rho(\operatorname{swap}(a, b))`, giving
$`\mathcal{l}(\rho(s, U_t(z))) = \xi'(t \circ \operatorname{swap}(a, b)) \cdot \mathcal{l}(\rho(s, z))`.
-/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_valuation_eq
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {a b : m} (hab : a ⋖ b) {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K))
    (hval_eq : Valued.v (t a : K) = Valued.v (t b : K)) {z : V}
    (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (GeneralLinearGroup.diagonal
        t) z)) =
      ξ' (t ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hmem (r : 𝒪) :
      TauCeti.transvectionUnit hab.ne ((((t a)⁻¹ : Kˣ) : K) * (r : K) * (t b : K)) ∈ I₁ :=
    TauCeti.transvectionUnit_mem_map_iwahoriOne hab.ne (.inr ⟨heq.le_one_iff_le_one.mp (by
      calc Valued.v ((((t a)⁻¹ : Kˣ) : K) * (r : K) * (t b : K))
          = (Valued.v (t b : K))⁻¹ * Valued.v (r : K) * Valued.v (t b : K) := by simp [hval_eq]
        _ = Valued.v (r : K) := by rw [mul_right_comm, inv_mul_cancel₀ (by simp), one_mul]
        _ ≤ 1 := r.prop), hab.lt⟩)
  rw [uOperator_apply,
    map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hab ℓ
      (fun g hg v ↦ hℓ.map_apply_of_mem hg v)
      (fun r ↦ apply_transvectionUnit_diagGL_of_mem_invariants hab.ne hz (hmem r))]
  exact hℓ.map_apply_permutationGL_swap_diagGL hξ hab ht
    (fun x hx ↦ by rw [hval_eq]; exact mul_le_of_le_one_left' hx.le) hz

end EqualValuation

section DiscreteValuation

variable {R K V W m : Type*} [CommRing R] [Field K]
  [Valued K (WithZero (Multiplicative ℤ))] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Fintype m] [LinearOrder m]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W}

/-- The Iwahori–Hecke quadratic relation for an exponent {lean}`ℓ` at the step cocharacter
{lean}`TauCeti.stepTorus ϖ b` attached to {lean}`a ⋖ b`, on $`z \in V^{I_1}`. -/
theorem IsExponent.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b) {z : V}
    (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (c : W)
    (hc : ∀ u : Kˣ, Valued.v (u : K) = 1 →
      ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))
        (ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z)) = c) :
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (ρ.uOperator _ hI (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z)) =
      ξ' (TauCeti.stepTorus ϖ b ∘ Equiv.swap a b) •
          ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) +
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1) • c := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hϖ_lt : Valued.v (ϖ : K) < 1 := TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le
  have hfix (r : 𝒪) :
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) (ρ (GeneralLinearGroup.diagonal
          (TauCeti.stepTorus ϖ b)) z) =
        ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z :=
    apply_transvectionUnit_diagGL_of_mem_invariants hab.ne' hz <|
      TauCeti.transvectionUnit_mem_map_iwahoriOne hab.ne' (.inl (heq.lt_one_iff_lt_one.mp (by
        simp only [TauCeti.stepTorus_of_lt _ hab.lt, TauCeti.stepTorus_of_not_lt _ (lt_irrefl b),
          map_mul, inv_one, Units.val_one, one_mul]
        exact (mul_le_of_le_one_left' r.prop).trans_lt hϖ_lt)))
  have hquad := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage ρ hI hab ℓ c
    (fun g hg v ↦ hℓ.map_apply_of_mem hg v) hfix hc
  have hmon : ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z)) =
      ξ' (TauCeti.stepTorus ϖ b ∘ Equiv.swap a b) •
        ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
    refine hℓ.map_apply_permutationGL_swap_diagGL hξ hab
      ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mp
        ((Valued.v (R := K)).stepTorus_mem_dominantTorus hϖ_lt.le b)) (fun x hx ↦ ?_) hz
    simp only [TauCeti.stepTorus_of_lt _ hab.lt, TauCeti.stepTorus_of_not_lt _ (lt_irrefl b),
      Units.val_one, map_one, mul_one, hϖ]
    exact TauCeti.lt_one_iff_le_exp_neg_one.mp hx
  rw [uOperator_apply, hquad, hmon]

/-- Single step-cocharacter eigenvalue on $`V^{I_1} \cap \ker \mathcal{l}`: for $`w` =
{lean}`TauCeti.stepTorus ϖ b`,
$`\mathcal{l}(\rho(s, U_w(z))) = \xi_{\mathrm{swap}}(w) \cdot \mathcal{l}(\rho(s, z))`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    {z : V} (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (ρ.uOperator _ hI (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z)) =
      ξ_swap (TauCeti.stepTorus ϖ b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hl_Uw : ℓ (ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z) = 0 := by
    have hw_mem : GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b) ∈
        𝒪.valuation.dominantDiagSubmonoid m :=
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
        ((Valued.v (R := K)).monotone_valuationSubring_valuation_stepTorus
          (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le b)
    have h := hℓ.apply ⟨GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b), hw_mem⟩ z
    rwa [smoothAverage_apply_of_mem_invariants _ hI hz_inv, hz, smul_zero] at h
  have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step
    hξ hϖ hab hz_inv 0 fun u hu ↦ by
      have hunit (i : m) : Valued.v (((Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-u⁻¹) *
          Pi.mulSingle (M := fun _ : m ↦ Kˣ) b u) i : Kˣ) : K) = 1 :=
        heq.eq_one_iff_eq_one.mpr
          (𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b
            (heq.eq_one_iff_eq_one.mp hu) i)
      rw [hℓ.map_apply_diagGL_of_valuation_eq (fun i j ↦ (hunit i).trans (hunit j).symm),
        hl_Uw, smul_zero]
  have hcancel : ∀ x : W, δ ϖ • (Nat.card (IsLocalRing.ResidueField 𝒪) • x) = x := fun x ↦ by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm, hδ_unif, one_smul]
  have hmul := congrArg (δ ϖ • ·) (by simpa only [smul_zero, add_zero] using hquad)
  rw [hcancel] at hmul
  have hdiv : TauCeti.stepTorus ϖ b a / TauCeti.stepTorus ϖ b b = ϖ := by
    have h := TauCeti.stepTorus_div_of_covBy ϖ b hab
    simp only [↓reduceIte] at h
    rw [← inv_div, h, inv_inv]
  rw [hswap (TauCeti.stepTorus ϖ b), hdiv, mul_comm, mul_smul]
  exact hmul

/-- On $`V^{I_1} \cap \ker \mathcal{l}`, {lean}`ℓ ∘ ρ (TauCeti.permutationGL (Equiv.swap a b))` is
an eigenfunctional of $`U_t` for every dominant $`t : m \to K^x`, with eigenvalue
$`\xi_{\mathrm{swap}}(t) = \xi'(t \circ \operatorname{swap}(a, b)) \cdot \delta(t(a) / t(b))`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K)) {z : V}
    (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (GeneralLinearGroup.diagonal
        t) z)) =
      ξ_swap t • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  have hw_dom : TauCeti.stepTorus ϖ b ∈ TauCeti.dominantTorus m (Valued.v (R := K)) :=
    (Valued.v (R := K)).stepTorus_mem_dominantTorus
      (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le b
  have hhw : Monotone fun i ↦
      (Valued.v (R := K)).valuationSubring.valuation ((TauCeti.stepTorus ϖ b i : Kˣ) : K) :=
    (Valued.v (R := K)).monotone_valuationSubring_valuation_stepTorus
      (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le b
  obtain ⟨t', k, ht', rfl, hval_eq⟩ :=
    (Valued.v (R := K)).exists_eq_mul_stepTorus_pow_of_covBy hab hϖ
      ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mpr ht)
  clear ht
  induction k generalizing z with
  | zero =>
    rw [pow_zero, mul_one]
    simpa only [hswap t', hδ_one (t' a / t' b) (by simp [hval_eq]), mul_one] using
      hℓ.map_apply_permutationGL_swap_uOperator_of_valuation_eq hξ hab
        ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mp ht') hval_eq hz_inv
  | succ k ih =>
    have htk_dom : t' * TauCeti.stepTorus ϖ b ^ k ∈ TauCeti.dominantTorus m (Valued.v (R := K)) :=
      Submonoid.mul_mem _ ht' (Submonoid.pow_mem _ hw_dom k)
    have hl_Uw : ℓ (ρ.uOperator _ hI (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b)) z) =
        0 := by
      rw [hℓ.map_uOperator_apply ⟨GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ b),
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hhw⟩ hz_inv, hz, smul_zero]
    rw [pow_succ, ← mul_assoc, ← uOperator_diagGL_uOperator_diagGL_apply ρ hI
      ((Valuation.monotone_iff_valuationSubring (Valued.v (R := K))
        (fun i ↦ ((t' * TauCeti.stepTorus ϖ b ^ k) i : K))).mp
          ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mp htk_dom)) hhw hz_inv,
      ih (uOperator_apply_mem_invariants ρ _ hI _ _) hl_Uw,
      hℓ.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero hξ hϖ hab hswap hδ_unif
        hz_inv hz, smul_smul, ← map_mul]

/-- On $`\ker \mathcal{l}`, the smoothed swapped functional
$`S = (\mathcal{l} \circ \rho(\operatorname{permutationGL}(\operatorname{swap}(a, b)))) \circ e_I`
is an eigenfunctional of $`d \mapsto \rho(d) \circ e_I` for every
$`d \in \operatorname{dominantDiagSubmonoid}(m)`, with eigenvalue {lean}`ξ_swap_dom d`. -/
theorem IsExponent.map_apply_permutationGL_swap_smoothAverage_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨GeneralLinearGroup.diagonal t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        ξ_swap t)
    (d : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {z : V} (hz : ℓ z = 0) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    let S : V →ₗ[R] W := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI
    S (ρ d.val (eI z)) = ξ_swap_dom d • S z := by
  intro eI S
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  obtain ⟨t, ht, hd⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp d.prop
  have hd_eq :
      d = ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff
          _).mpr ht⟩ :=
    Subtype.ext hd.symm
  have hker : ℓ (eI z) = 0 := by rw [hℓ.map_smoothAverage, hz]
  simpa only [hd_eq, hξ_swap t ht, LinearMap.comp_apply, uOperator_apply, S, eI, I₁, 𝒪] using
    hℓ.map_apply_permutationGL_swap_uOperator_of_map_eq_zero hξ hϖ hab hswap hδ_one hδ_unif
      ((Valuation.monotone_iff_valuationSubring (Valued.v (R := K)) (fun i ↦ (t i : K))).mpr ht)
      (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI z) hker

/-- Specialization of
{name}`IsExponent.map_apply_permutationGL_swap_smoothAverage_of_map_eq_zero` to the
modulus-normalized torus character {lean}`TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.map_apply_permutationGL_swap_smoothAverage_normalizedTorusChar
    (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨GeneralLinearGroup.diagonal t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b) t)
    (d : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {z : V} (hz : ℓ z = 0) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    let S : V →ₗ[R] W := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI
    S (ρ d.val (eI z)) = ξ_swap_dom d • S z :=
  hℓ.map_apply_permutationGL_swap_smoothAverage_of_map_eq_zero
    (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))
    (ξ_swap := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b)))
    (δ := (Units.coeHom R).comp δ)
    hξ hϖ hab
    (fun t ↦ by
      simp only [MonoidHom.comp_apply, Units.coeHom_apply,
        TauCeti.normalizedTorusChar_comp_swap δ θ hab t, Units.val_mul, map_div])
    (fun u hu ↦ by simp [hδ_one u hu])
    hδ_unif ξ_swap_dom hξ_swap d hz

/-- Composing
$`\mathcal{l} \circ \rho(\operatorname{permutationGL}(\operatorname{swap}(a, b))) \circ e_{I_1}`
with the operator
$`\rho(\operatorname{diag}(w_0)) \circ e_{I_1} - \xi'(w_0) \cdot \operatorname{id}` (for any
dominant $`w_0 : m \to K^x`), which $`e_{I_1}` sends into $`\ker \mathcal{l}`, produces a functional
satisfying {name}`Representation.IsExponent` for the swapped character {lean}`ξ_swap` (the resulting
functional may be zero; nonvanishing is proved separately). -/
theorem IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨GeneralLinearGroup.diagonal t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        ξ_swap t)
    {w₀ : m → Kˣ} (hw₀ : Monotone fun i ↦ Valued.v (w₀ i : K)) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ_swap_dom
      (((ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI) ∘ₗ
        (ρ (GeneralLinearGroup.diagonal w₀) ∘ₗ eI - ξ' w₀ • LinearMap.id)) := by
  intro eI
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hw₀' : Monotone fun i ↦ 𝒪.valuation (w₀ i : K) :=
    (Valuation.monotone_iff_valuationSubring (Valued.v (R := K)) (fun i ↦ (w₀ i : K))).mp hw₀
  let w₀' : 𝒪.valuation.dominantDiagSubmonoid m :=
    ⟨GeneralLinearGroup.diagonal w₀, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw₀'⟩
  rw [← hξ w₀ hw₀']
  exact hℓ.comp_sub_smul (S := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI)
    (fun d _ hz ↦ hℓ.map_apply_permutationGL_swap_smoothAverage_of_map_eq_zero
      hξ hϖ hab hswap hδ_one hδ_unif ξ_swap_dom hξ_swap d hz)
    w₀' (fun d _ hv ↦ uOperator_comm_iwahori ρ hI w₀' d hv)

/-- Specialization of {name}`IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul` to the
modulus-normalized torus character {lean}`TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.comp_permutationGL_swap_normalizedTorusChar_sub_smul
    (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨GeneralLinearGroup.diagonal t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b) t)
    {w₀ : m → Kˣ} (hw₀ : Monotone fun i ↦ Valued.v (w₀ i : K)) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ_swap_dom
      (((ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI) ∘ₗ
        (ρ (GeneralLinearGroup.diagonal w₀) ∘ₗ eI -
          (TauCeti.normalizedTorusChar δ θ w₀ : R) • LinearMap.id)) :=
  hℓ.comp_permutationGL_swap_smoothAverage_sub_smul
    (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))
    (ξ_swap := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b)))
    (δ := (Units.coeHom R).comp δ)
    hξ hϖ hab
    (fun t ↦ by
      simp only [MonoidHom.comp_apply, Units.coeHom_apply,
        TauCeti.normalizedTorusChar_comp_swap δ θ hab t, Units.val_mul, map_div])
    (fun u hu ↦ by simp [hδ_one u hu])
    hδ_unif ξ_swap_dom hξ_swap hw₀

end DiscreteValuation

end Representation
