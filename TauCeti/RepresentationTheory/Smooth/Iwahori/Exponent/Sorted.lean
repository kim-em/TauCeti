/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.RepresentationTheory.Smooth.Exponent.Adjoint
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.CyclicSpan
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Eigenvector
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Swap.Sort
import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective
import TauCeti.RepresentationTheory.Smooth.UOperator.Eigencharacter
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Sorted pro-$`p` Iwahori eigenvectors of unitary representations

Let $`K` be a discretely valued field ({name}`Valued` over $`\mathbb{Z}^{m0}`) with valuation
subring $`\mathcal{O}`, uniformizer $`\varpi` and finite residue field of cardinality $`q`,
let $`\delta` be a character of
$`K^x` trivial on units with $`q \cdot \delta(\varpi) = 1`, and let $`\rho` be a smooth complex
representation of $`\operatorname{GL}_N(K)` carrying a $`\rho`-invariant anisotropic sesquilinear
form $`B` (for instance a unitary representation). Let $`x \ne 0` be fixed by the pro-$`p` Iwahori
subgroup $`I_1`, let the unit diagonal matrices act on $`x` by $`\tau`, let every permutation matrix
whose permutation preserves the values of $`\tau` on units act on $`x` by a scalar, and let the
$`I_1`-invariants of the cyclic subrepresentation of $`x` be finite dimensional. Then there are
characters $`\theta i` of $`K^x` such that

* some pro-$`p` Iwahori exponent for $`\operatorname{normalizedTorusChar}(\delta, \theta)` does not
  vanish at $`x`,
* $`\theta(i)(\varepsilon) = \tau(m)`, where $`m` is {name}`Pi.mulSingle` applied to $`i` and
  $`\varepsilon` for every unit $`\varepsilon`, and
* for some permutation $`\sigma` the absolute values $`\|\theta (\sigma i) \varpi\|` do not increase
  in $`i`, and the cyclic subrepresentation of $`x` contains a nonzero $`I_1`-invariant joint
  eigenvector of the $`U`-operators for
  $`\operatorname{normalizedTorusChar}(\delta, \theta \circ \sigma)`.

## Main results

* {forward}`Representation.exists_antitone_normalizedTorusChar_uOperator_eigenvector`: the statement
  above.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups. I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, _Iwahori–Hecke algebras_,
  arXiv:math/0309168, §1.
* Ported from the source's theorem on sorted Iwahori eigenvectors for the diagonal action in
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean][SortedExponents] of
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
  https://github.com/lsernau/grh-lean).

[SortedExponents]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/LocalGL/Iwahori/SortedExponents.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix WithZero

namespace Representation

/-- If {lean}`ε` has valuation $`1`, so does every entry of {lean}`(Pi.mulSingle i ε : Fin N → Kˣ)`.
-/
private theorem valued_mulSingle_eq_one {K : Type*} [Field K] [Valued K ℤᵐ⁰] {N : ℕ} (i : Fin N)
    {ε : Kˣ} (hε : Valued.v (ε : K) = 1) (j : Fin N) :
    Valued.v ((Pi.mulSingle (M := fun _ ↦ Kˣ) i ε j : Kˣ) : K) = 1 := by
  rcases eq_or_ne j i with rfl | h
  · simpa using hε
  · simp [Pi.mulSingle_eq_of_ne h]

variable {K V : Type*} [Field K] [Valued K ℤᵐ⁰] [AddCommGroup V] [Module ℂ V] {N : ℕ}
  {ρ : Representation ℂ (GL (Fin N) K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder ℂ
    ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}

/-- A uniformizer {lean}`ϖ` gives a strictly dominant diagonal $`s` whose pro-$`p` Iwahori
$`U`-operator is bijective on the $`I_1`-invariants. -/
private theorem exists_strictMono_iwahoriUOperatorHom_bijective_of_valued_eq
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) :
    ∃ (s : Fin N → Kˣ) (hs : StrictMono fun i ↦
        (Valued.v (R := K)).valuationSubring.valuation (s i : K)),
      Function.Bijective (ρ.iwahoriUOperatorHom hI
        ⟨GeneralLinearGroup.diagonal s,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hs.monotone⟩) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  refine exists_strictMono_iwahoriUOperatorHom_bijective ρ hI (ϖ := ϖ) ?_ fun z hz ↦ ?_
  · rw [← map_one 𝒪.valuation, ← hequiv.lt_iff_lt, hϖ, map_one]
    exact exp_lt_exp.mpr (by norm_num)
  · rw [← map_one 𝒪.valuation, ← hequiv.lt_iff_lt, map_one] at hz
    rw [← hequiv.le_iff_le, hϖ]
    exact TauCeti.lt_one_iff_le_exp_neg_one.mp hz

/-- The cyclic subrepresentation of an $`I_1`-fixed $`x \ne 0` on which the unit diagonal matrices
act by {lean}`τ` contains a nonzero joint eigenvector of the $`U`-operators whose eigencharacter is
$`\operatorname{normalizedTorusChar}(\delta, \theta)`, for characters $`\theta i` of $`K^x` agreeing
with {lean}`τ` on units. -/
private theorem exists_normalizedTorusChar_uOperator_eigenvector
    (δ : Kˣ →* ℂˣ) (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1) {s : Fin N → Kˣ}
    (hs : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (s i : K))
    (hs_bij : Function.Bijective (ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal s, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          hs.monotone⟩))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hx_ne : x ≠ 0)
    [Module.Finite ℂ ((ρ.cyclicSubrepresentation x).toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    (τ : (Fin N → Kˣ) → ℂ)
    (hτ : ∀ t : Fin N → Kˣ, (∀ i, Valued.v (t i : K) = 1) →
        ρ (GeneralLinearGroup.diagonal t) x = τ t • x) :
    ∃ θ : Fin N → Kˣ →* ℂˣ,
      (∀ (i : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 → (θ i ε : ℂ) = τ (Pi.mulSingle i ε)) ∧
      ∃ y ∈ ρ.cyclicSubrepresentation x, y ≠ 0 ∧
        ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
          uOperator ρ _ hI t y =
            (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
              ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ)) t • y := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have : MulArchimedean 𝒪.ValueGroupˣ :=
    (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  -- a joint eigenvector `y` of all `U_t`, with eigencharacter `ξ` of the whole torus
  let ι := Fin N × {ε : Kˣ // Valued.v (ε : K) = 1}
  have hsingle (p : ι) : Pi.mulSingle p.1 p.2.val ∈ TauCeti.dominantTorus (Fin N) 𝒪.valuation :=
    (TauCeti.mem_dominantTorus_iff _ _).mpr fun i j _ ↦ by
      dsimp only
      rw [hequiv.eq_one_iff_eq_one.mp (valued_mulSingle_eq_one p.1 p.2.property i),
        hequiv.eq_one_iff_eq_one.mp (valued_mulSingle_eq_one p.1 p.2.property j)]
  obtain ⟨ξ, y, hyW, -, hy_ne, hy_eig, hy_τ⟩ :=
    ρ.exists_unitHom_jointEigenvector_uOperator_of_apply_eq_smul _ hI
      (GeneralLinearGroup.diagonal.comp (TauCeti.dominantTorus (Fin N) 𝒪.valuation).subtype)
      (fun t t' c hc ↦ by
        obtain ⟨a, b, hcab, ha, hb⟩ := 𝒪.exists_map_iwahoriOne_split hc
        exact ⟨a, b, hcab, ha t ((TauCeti.mem_dominantTorus_iff _ _).mp t.prop),
          hb t' ((TauCeti.mem_dominantTorus_iff _ _).mp t'.prop)⟩)
      _ (𝒪.valuation.dominantTorusAwayMap hs) (ρ.cyclicSubrepresentation x)
      (fun v _ hvC hv0 ↦ congrArg Subtype.val (hs_bij.injective (a₁ := ⟨v, hvC⟩) (a₂ := 0)
        (Subtype.ext (by simpa [coe_iwahoriUOperatorHom_apply] using hv0))))
      (fun p : ι ↦ ⟨Pi.mulSingle p.1 p.2.val, hsingle p⟩) (fun p ↦ τ (Pi.mulSingle p.1 p.2.val))
      (ρ.mem_cyclicSubrepresentation_self x) hx hx_ne
      (fun p ↦ hτ _ (valued_mulSingle_eq_one p.1 p.2.property))
  let θ := (TauCeti.normalizedTorusChar δ).symm ξ
  have hξθ : TauCeti.normalizedTorusChar δ θ = ξ :=
    (TauCeti.normalizedTorusChar δ).apply_symm_apply ξ
  refine ⟨θ, fun i ε hε ↦ ?_, y, hyW, hy_ne, fun t ↦ ?_⟩
  · rw [← hy_τ (i, ⟨ε, hε⟩)]
    simp [θ, hδ_one ε hε]
  · obtain ⟨t', ht', ht⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp t.prop
    obtain rfl : t =
        ⟨GeneralLinearGroup.diagonal t', (Valuation.diagGL_mem_dominantDiagSubmonoid_iff
            _).mpr ht'⟩ :=
      Subtype.ext ht.symm
    rw [Valuation.dominantDiagChar_diagGL, MonoidHom.comp_apply, hξθ]
    simpa using hy_eig ⟨t', (TauCeti.mem_dominantTorus_iff _ _).mpr ht'⟩

/-- An exponent for $`\operatorname{normalizedTorusChar}(\delta, \theta)`, with $`\theta i` agreeing
with {lean}`τ` on units, that does not vanish on the cyclic subrepresentation of {lean}`x` does not
vanish at {lean}`x`. -/
private theorem map_ne_zero_of_isExponent_normalizedTorusChar
    (δ : Kˣ →* ℂˣ) {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : (Fin N → Kˣ) → ℂ)
    (hτ : ∀ t : Fin N → Kˣ, (∀ i, Valued.v (t i : K) = 1) →
        ρ (GeneralLinearGroup.diagonal t) x = τ t • x)
    (hP : ∀ σ : Equiv.Perm (Fin N),
      (∀ (a : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : ℂ, ρ (TauCeti.permutationGL σ) x = c • x)
    {θ : Fin N → Kˣ →* ℂˣ}
    (hθτ : ∀ (i : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 → (θ i ε : ℂ) = τ (Pi.mulSingle i ε))
    {ℓ : V →ₗ[ℂ] ℂ}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
        ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ))) ℓ)
    {w : V} (hw : w ∈ ρ.cyclicSubrepresentation x) (hw_ne : ℓ w ≠ 0) : ℓ x ≠ 0 := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have : MulArchimedean 𝒪.ValueGroupˣ :=
    (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  obtain ⟨s, hs, -⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective_of_valued_eq (ρ := ρ) (hI := hI) hϖ
  have hunit (ε : 𝒪ˣ) : Valued.v ((ε : 𝒪) : K) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr (𝒪.valuation_unit ε)
  -- on `unitDiag (Pi.mulSingle i ε)` the character takes the value of `τ`
  have hχ_unit (i : Fin N) (ε : 𝒪ˣ) : 𝒪.valuation.dominantDiagChar
      ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ)) (𝒪.unitDiag (Pi.mulSingle i ε)) =
        τ (Pi.mulSingle i (Units.map (algebraMap 𝒪 K : 𝒪 →* K) ε)) := by
    rw [← hθτ i _ (hunit ε)]
    have := 𝒪.valuation.dominantDiagChar_diagGL
      ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ))
      (t := Pi.mulSingle i (Units.map (algebraMap 𝒪 K : 𝒪 →* K) ε))
      (by rw [← 𝒪.unitDiag_mulSingle_coe]; exact (𝒪.unitDiag _).prop)
    simp only [← 𝒪.unitDiag_mulSingle_coe, Subtype.coe_eta] at this
    rw [this, MonoidHom.comp_apply, TauCeti.normalizedTorusChar_mulSingle, hδ_one _ (hunit ε)]
    simp
  exact hℓ.map_ne_zero_of_ne_zero_on_cyclicSubrepresentation_iwahoriOne
    (ξ' := (Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ)) (fun t ht ↦ by simp) hx hs
    (fun i ε ↦ by
      rw [hχ_unit, 𝒪.unitDiag_mulSingle_coe]
      exact hτ _ (valued_mulSingle_eq_one i (hunit ε)))
    (fun σ hσ ↦ hP σ fun a ε hε ↦ by
      -- `ε` is the image of a unit of `𝒪`, whose value in `K` is `ε` by definition
      obtain ⟨u, rfl⟩ : ∃ u : 𝒪ˣ, Units.map (algebraMap 𝒪 K : 𝒪 →* K) u = ε :=
        ⟨𝒪.unitGroupMulEquiv ⟨ε, (Valuation.mem_unitGroup_iff (v := Valued.v) (x := ε)).mpr hε⟩,
          Units.ext rfl⟩
      have h := hσ a u
      rwa [hχ_unit, hχ_unit] at h)
    hw hw_ne

/-- Let {lean}`ρ` be a smooth complex representation of $`\operatorname{GL}_N(K)` with a
{lean}`ρ`-invariant anisotropic sesquilinear form {lean}`B`, {lean}`ϖ` a uniformizer, and {lean}`δ`
a character of $`K^x` trivial on units with $`q \cdot \delta(\varpi) = 1`. Let $`x \ne 0` be fixed
by $`I_1`, let the unit diagonal matrices act on {lean}`x` by {lean}`τ`, let every permutation
matrix whose permutation preserves {lean}`τ` on units act on {lean}`x` by a scalar, and let the
$`I_1`-invariants of the cyclic subrepresentation of {lean}`x` be finite dimensional. Then there are
characters $`\theta i` of $`K^x` with $`\theta(i)(\varepsilon) = \tau(m)`, where $`m` is
{name}`Pi.mulSingle` applied to $`i` and $`\varepsilon` for units $`\varepsilon`, a pro-$`p` Iwahori
exponent for $`\operatorname{normalizedTorusChar}(\delta, \theta)` not vanishing at {lean}`x`, and a
permutation $`\sigma` with $`\|\theta (\sigma i) \varpi\|` non-increasing such that the cyclic
subrepresentation of {lean}`x` contains a nonzero $`I_1`-invariant $`y` with
$`U_t(y) = \operatorname{normalizedTorusChar}(\delta, \theta \circ \sigma, t) \cdot y` for every
dominant diagonal $`t`. -/
theorem exists_antitone_normalizedTorusChar_uOperator_eigenvector
    (δ : Kˣ →* ℂˣ) {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : ℂ) * (δ ϖ : ℂ) = 1)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ g v w, B (ρ g v) (ρ g w) = B v w)
    (hB_aniso : ∀ v, v ≠ 0 → B v v ≠ 0)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hx_ne : x ≠ 0)
    [Module.Finite ℂ ((ρ.cyclicSubrepresentation x).toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    (τ : (Fin N → Kˣ) → ℂ)
    (hτ : ∀ t : Fin N → Kˣ, (∀ i, Valued.v (t i : K) = 1) →
        ρ (GeneralLinearGroup.diagonal t) x = τ t • x)
    (hP : ∀ σ : Equiv.Perm (Fin N),
      (∀ (a : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : ℂ, ρ (TauCeti.permutationGL σ) x = c • x) :
    ∃ θ : Fin N → Kˣ →* ℂˣ,
      (∃ ℓ : V →ₗ[ℂ] ℂ,
        IsExponent ρ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧ ℓ x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 → (θ i ε : ℂ) = τ (Pi.mulSingle i ε)) ∧
      ∃ σ : Equiv.Perm (Fin N), Antitone (fun i ↦ ‖(θ (σ i) ϖ : ℂ)‖) ∧
        ∃ y ∈ ρ.cyclicSubrepresentation x, y ≠ 0 ∧ y ∈ invariants (ρ.comp
          ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
          ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
            uOperator ρ _ hI t y =
              (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
                ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ))) t • y := by
  -- the residue field is finite, since its cardinality is not `0` by `hδ_unif`
  have : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) :=
    Nat.finite_of_card_ne_zero (Nat.cast_ne_zero.mp (left_ne_zero_of_mul_eq_one hδ_unif))
  obtain ⟨s, hs, hs_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective_of_valued_eq (ρ := ρ) (hI := hI) hϖ
  -- a joint eigenvector `y`, with eigencharacter `normalizedTorusChar δ θ`
  obtain ⟨θ, hθτ, y, hyW, hy_ne, hy_eig⟩ :=
    exists_normalizedTorusChar_uOperator_eigenvector δ hδ_one hs hs_bij hx hx_ne τ hτ
  -- the form `B w` is an exponent for `θ`, and it does not vanish at `x`
  obtain ⟨w, hwW, -, hww, hexp⟩ :=
    ρ.exists_isExponent_sesquilinear_of_uOperator_eigenvector _ hI B hB _
      (fun v _ _ hv ↦ hB_aniso v hv) _
      (fun s t ↦ LinearMap.ext fun v ↦ Subtype.ext (by
        simpa [coe_invariantsUOperator_apply] using (uOperator_comm_iwahori ρ hI s t v.prop)))
      _ hyW hy_ne hy_eig
  have hwx := map_ne_zero_of_isExponent_normalizedTorusChar δ hϖ hδ_one hx τ hτ hP hθτ hexp hwW hww
  -- sort the exponent, and take an eigenvector for the sorted character
  obtain ⟨σ, hanti, ℓ', hexp', hℓ'⟩ :=
    hexp.exists_antitone_normalizedTorusChar_norm δ θ
      (fun σ ↦ (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
        ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ))))
      (fun σ t ht ↦ by simp) hϖ hδ_one hδ_unif hx τ hτ hP hwx
  obtain ⟨y', hy'W, hy'_ne, hy'C, hy'_eig⟩ :=
    hexp'.exists_uOperator_eigenvector_of_subrepresentation_iwahoriOne _
      ((ρ.cyclicSubrepresentation x).apply_mem_toSubmodule _ (ρ.mem_cyclicSubrepresentation_self x))
      hℓ'
  exact ⟨θ, ⟨B w, hexp, hwx⟩, hθτ, σ, hanti, y', hy'W, hy'_ne, hy'C, hy'_eig⟩

end Representation
