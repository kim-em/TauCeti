/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.MaximalProPExtension
public import TauCeti.NumberTheory.LocalField.ProP.Marked.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The dyadic marked presentations along finite extensions

Let $`L/K` be a finite extension, embedded in a separable closure $`K^s` by $`\sigma`, where $`L` is
a finite extension of $`\mathbb{Q}_2` with $`q(L) = 2`. The marked theorems of
{module}`TauCeti.NumberTheory.LocalField.ProP.Marked.Basic` present $`G_L(2)` by one of Labute's
dyadic relators on $`[L : \mathbb{Q}_2] + 2` generators,

$`x_1^2 x_2^4 (x_2, x_3) (x_4, x_5) \cdots (x_{N+1}, x_{N+2})`  if $`[L : \mathbb{Q}_2]` is odd,

$`x_1^{2 + \alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{N+1}, x_{N+2})` if
$`[L : \mathbb{Q}_2]` is even,

and record the values of the cyclotomic orientation on the marked generators. This file carries that
marking along $`L/K`: for any presentation $`m_K : G_K(2) \simeq_{t*} P` of the maximal pro-$`2`
Galois group of $`K`, the map $`G_L(2) \to G_K(2)` induced by $`\sigma` is read off as a continuous
homomorphism $`\varphi` from the presented group of $`L` to $`P`, its image is open of index
dividing $`[L : K]`, and the cyclotomic orientation of $`G_K(2)` takes on the images under
$`\varphi` of the marked generators the values recorded for $`L`.

The presentation $`m_K` is arbitrary, and no local-field structure on $`K` is assumed, so the
extension may change the arithmetic branch and the number of generators: for instance
$`[K : \mathbb{Q}_2]` may be odd while $`[L : \mathbb{Q}_2]` is even. The map $`\varphi` need not be
injective, and the images of the marked generators of $`L` need not generate $`P`. When $`\sigma(L)`
lies in the maximal pro-$`2` extension of $`K`,
{name}`TauCeti.exists_continuousMulEquiv_of_le_range_absoluteGaloisGroupExtend` identifies the
presented group of $`L` with an open subgroup of $`P` of index $`[L : K]`.

Each statement is the marked theorem for $`L` composed with
{name}`TauCeti.exists_continuousMonoidHom_absoluteGaloisGroupExtend`, the compatibility of arbitrary
presentations with finite extensions, which rests on the naturality of the cyclotomic orientation
({name}`TauCeti.cyclotomicOrientation_maximalProPQuotient_map_absoluteGaloisGroupExtend`).

## Main results

* {forward}`TauCeti.absoluteGaloisGroupProP_two_marked_of_degree_odd_finiteExtension`: the
  odd-degree marked presentation of $`G_L(2)` along $`L/K`.
* {forward}`TauCeti.absoluteGaloisGroupProP_two_marked_of_degree_even_plusMinus_finiteExtension`,
  {forward}`TauCeti.absoluteGaloisGroupProP_two_marked_of_degree_even_principal_finiteExtension`:
  the even-degree marked presentations of $`G_L(2)` along $`L/K`, according as the cyclotomic image
  of $`L` is $`\{\pm 1\} \times U^{(f)}` or $`U^k`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106-132, §5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.5.11) and
  (7.5.12).
-/

public section

namespace TauCeti

variable (K : Type*) (L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra ℚ_[2] L] [ValuativeExtension ℚ_[2] L]
  {P : Type*} [Group P] [TopologicalSpace P]

/-- *The odd-degree marked presentation of $`G_L(2)` along a finite extension.* Let $`L/K` be a
finite extension embedded in $`K^s` by {lean}`σ`, where {lean}`K` contains a primitive square root
of unity and {lean}`L` is a finite extension of $`\mathbb{Q}_2` of odd degree $`N`, and let
$`m_K : G_K(2) \simeq_{t*} P` be any presentation of $`G_K(2)`. Then the marked presentation $`e` of
$`G_L(2)` by
$`\langle x_1, \ldots, x_{N+2} \mid x_1^2 x_2^4 (x_2, x_3) (x_4, x_5) \cdots (x_{N+1}, x_{N+2})\rangle`
maps to {lean}`P` by the continuous homomorphism $`\varphi` that $`e` and $`m_K` read off from
$`G_L(2) \to G_K(2)`, the image of $`\varphi` is open of index dividing $`[L : K]`, and the
cyclotomic orientation of $`G_K(2)`, read on {lean}`P` through $`m_K`, takes the value $`-1` on
$`\varphi(x_1)`, the value $`(1 - 4)^{-1}` on $`\varphi(x_3)`, and the value $`1` on the image of
every other marked generator. -/
theorem absoluteGaloisGroupProP_two_marked_of_degree_odd_finiteExtension
    (σ : L →ₐ[K] SeparableClosure K) (hmuK : ∃ ζ : K, IsPrimitiveRoot ζ 2)
    (hodd : Odd (Module.finrank ℚ_[2] L)) (mK : absoluteGaloisGroupProP 2 K ≃ₜ* P) :
    ∃ e : absoluteGaloisGroupProP 2 L ≃ₜ*
        presentedProP 2 (Fin (Module.finrank ℚ_[2] L + 2))
          {demushkinWordTwoOdd 2 (Module.finrank ℚ_[2] L + 2)
            (freeProPGen 2 (Module.finrank ℚ_[2] L + 2))},
      ∃ φ : _ →ₜ* P,
        (∀ x, φ (e x) = mK (maximalProPQuotient.map (absoluteGaloisGroupExtend K L σ)
          (continuous_absoluteGaloisGroupExtend K L σ) x)) ∧
        IsOpen (φ.toMonoidHom.range : Set P) ∧ φ.toMonoidHom.range.index ∣ Module.finrank K L ∧
        cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 0))) = -1 ∧
        ((cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 2))) : ℤ_[2]) *
          (1 - 2 ^ 2) = 1) ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i < Module.finrank ℚ_[2] L + 2 →
          cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ i))) = 1 := by
  obtain ⟨e, h₀, h₂, h⟩ := absoluteGaloisGroupProP_two_marked_of_degree_odd L
    (hmuK.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective (algebraMap K L).injective⟩) hodd
  obtain ⟨φ, hsq, hopen, hdvd, hχ⟩ :=
    exists_continuousMonoidHom_absoluteGaloisGroupExtend 2 K L σ hmuK mK e
  refine ⟨e, φ, hsq, hopen, hdvd, ?_, ?_, fun i hi₀ hi₂ hi ↦ ?_⟩
  · rw [hχ]
    exact h₀
  · rw [hχ]
    exact h₂
  · rw [hχ]
    exact h i hi₀ hi₂ hi

/-- *The even-degree marked presentation of $`G_L(2)` along a finite extension, image
$`\{\pm 1\} \times U^{(f)}`.* Let $`L/K` be a finite extension embedded in $`K^s` by {lean}`σ`,
where {lean}`K` contains a primitive square root of unity and {lean}`L` is a finite extension of
$`\mathbb{Q}_2` of even degree $`N` whose cyclotomic character has image
$`\{\pm 1\} \times U^{(f)}`, with $`f \ge 2`, and let $`m_K : G_K(2) \simeq_{t*} P` be any
presentation of $`G_K(2)`. Then for every natural exponent $`\alpha` divisible by $`2^f`, the marked
presentation $`e` of $`G_L(2)` by
$`\langle x_1, \ldots, x_{N+2} \mid x_1^{2 + \alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{N+1}, x_{N+2})\rangle`
maps to {lean}`P` by the continuous homomorphism $`\varphi` that $`e` and $`m_K` read off from
$`G_L(2) \to G_K(2)`, the image of $`\varphi` is open of index dividing $`[L : K]`, and the
cyclotomic orientation of $`G_K(2)`, read on {lean}`P` through $`m_K`, takes the value
$`-(1 + \alpha)^{-1}` on $`\varphi(x_2)`, the value $`(1 - 2^f)^{-1}` on $`\varphi(x_4)`, and the
value $`1` on the image of every other marked generator. -/
theorem absoluteGaloisGroupProP_two_marked_of_degree_even_plusMinus_finiteExtension
    (σ : L →ₐ[K] SeparableClosure K)
    (hmuK : ∃ ζ : K, IsPrimitiveRoot ζ 2) (heven : Even (Module.finrank ℚ_[2] L)) {a f : ℕ}
    (hf : 2 ≤ f) (ha : 2 ^ f ∣ a)
    (hrange : (localCyclotomicCharacter 2 L).range = unitsPlusMinus f)
    (mK : absoluteGaloisGroupProP 2 K ≃ₜ* P) :
    ∃ e : absoluteGaloisGroupProP 2 L ≃ₜ*
        presentedProP 2 (Fin (Module.finrank ℚ_[2] L + 2))
          {demushkinWordTwoEven a f (Module.finrank ℚ_[2] L + 2)
            (freeProPGen 2 (Module.finrank ℚ_[2] L + 2))},
      ∃ φ : _ →ₜ* P,
        (∀ x, φ (e x) = mK (maximalProPQuotient.map (absoluteGaloisGroupExtend K L σ)
          (continuous_absoluteGaloisGroupExtend K L σ) x)) ∧
        IsOpen (φ.toMonoidHom.range : Set P) ∧ φ.toMonoidHom.range.index ∣ Module.finrank K L ∧
        ((cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 1))) : ℤ_[2]) *
          (1 + (a : ℤ_[2])) = -1) ∧
        ((cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 3))) : ℤ_[2]) *
          (1 - 2 ^ f) = 1) ∧
        ∀ i : ℕ, i ≠ 1 → i ≠ 3 → i < Module.finrank ℚ_[2] L + 2 →
          cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ i))) = 1 := by
  obtain ⟨e, h₁, h₃, h⟩ := absoluteGaloisGroupProP_two_marked_of_degree_even_plusMinus L
    (hmuK.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective (algebraMap K L).injective⟩) heven hf ha
    hrange
  obtain ⟨φ, hsq, hopen, hdvd, hχ⟩ :=
    exists_continuousMonoidHom_absoluteGaloisGroupExtend 2 K L σ hmuK mK e
  refine ⟨e, φ, hsq, hopen, hdvd, ?_, ?_, fun i hi₁ hi₃ hi ↦ ?_⟩
  · rw [hχ]
    exact h₁
  · rw [hχ]
    exact h₃
  · rw [hχ]
    exact h i hi₁ hi₃ hi

/-- *The even-degree marked presentation of $`G_L(2)` along a finite extension, image $`U^k`.* Let
$`L/K` be a finite extension embedded in $`K^s` by {lean}`σ`, where {lean}`K` contains a primitive
square root of unity and {lean}`L` is a finite extension of $`\mathbb{Q}_2` of even degree $`N`
whose cyclotomic character has image the twisted subgroup $`U^k`, topologically generated by
$`-1 + 2^k`, with $`k \ge 2`, and let $`m_K : G_K(2) \simeq_{t*} P` be any presentation of
$`G_K(2)`. Then for every natural exponent $`\alpha` with $`v_2(\alpha) = k` and every level
$`f > k`, the marked presentation $`e` of $`G_L(2)` by
$`\langle x_1, \ldots, x_{N+2} \mid x_1^{2 + \alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{N+1}, x_{N+2})\rangle`
maps to {lean}`P` by the continuous homomorphism $`\varphi` that $`e` and $`m_K` read off from
$`G_L(2) \to G_K(2)`, the image of $`\varphi` is open of index dividing $`[L : K]`, and the
cyclotomic orientation of $`G_K(2)`, read on {lean}`P` through $`m_K`, takes the value
$`-(1 + \alpha)^{-1}` on $`\varphi(x_2)`, the value $`(1 - 2^f)^{-1}` on $`\varphi(x_4)`, and the
value $`1` on the image of every other marked generator. -/
theorem absoluteGaloisGroupProP_two_marked_of_degree_even_principal_finiteExtension
    (σ : L →ₐ[K] SeparableClosure K)
    (hmuK : ∃ ζ : K, IsPrimitiveRoot ζ 2) {a k f : ℕ}
    (hk : 2 ≤ k) (hak : 2 ^ k ∣ a) (hak' : ¬ 2 ^ (k + 1) ∣ a) (hkf : k < f) {u : ℤ_[2]ˣ}
    (hu : (u : ℤ_[2]) = -1 + 2 ^ k)
    (hrange : (localCyclotomicCharacter 2 L).range = (Subgroup.zpowers u).topologicalClosure)
    (mK : absoluteGaloisGroupProP 2 K ≃ₜ* P) :
    ∃ e : absoluteGaloisGroupProP 2 L ≃ₜ*
        presentedProP 2 (Fin (Module.finrank ℚ_[2] L + 2))
          {demushkinWordTwoEven a f (Module.finrank ℚ_[2] L + 2)
            (freeProPGen 2 (Module.finrank ℚ_[2] L + 2))},
      ∃ φ : _ →ₜ* P,
        (∀ x, φ (e x) = mK (maximalProPQuotient.map (absoluteGaloisGroupExtend K L σ)
          (continuous_absoluteGaloisGroupExtend K L σ) x)) ∧
        IsOpen (φ.toMonoidHom.range : Set P) ∧ φ.toMonoidHom.range.index ∣ Module.finrank K L ∧
        ((cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 1))) : ℤ_[2]) *
          (1 + (a : ℤ_[2])) = -1) ∧
        ((cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ 3))) : ℤ_[2]) *
          (1 - 2 ^ f) = 1) ∧
        ∀ i : ℕ, i ≠ 1 → i ≠ 3 → i < Module.finrank ℚ_[2] L + 2 →
          cyclotomicOrientation 2 K hmuK
            (mK.symm (φ (presentedProPGen 2 (Module.finrank ℚ_[2] L + 2) _ i))) = 1 := by
  obtain ⟨e, h₁, h₃, h⟩ := absoluteGaloisGroupProP_two_marked_of_degree_even_principal L
    (hmuK.elim fun _ hζ ↦ ⟨_, hζ.map_of_injective (algebraMap K L).injective⟩) hk hak hak' hkf hu
    hrange
  obtain ⟨φ, hsq, hopen, hdvd, hχ⟩ :=
    exists_continuousMonoidHom_absoluteGaloisGroupExtend 2 K L σ hmuK mK e
  refine ⟨e, φ, hsq, hopen, hdvd, ?_, ?_, fun i hi₁ hi₃ hi ↦ ?_⟩
  · rw [hχ]
    exact h₁
  · rw [hχ]
    exact h₃
  · rw [hχ]
    exact h i hi₁ hi₃ hi

end TauCeti
