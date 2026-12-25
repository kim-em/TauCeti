/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Plane
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import scripts.DocRoles

set_option doc.verso true

/-!
# The terms along a line, and Poisson's formula between them

Let $`A` split a framed hermitian space $`S'` over $`S` along $`p` and $`X` split $`T'` over $`T`
along $`q`; for $`p = q = \mathrm{Unit}` these are the splittings of $`S' = S \bot H` and
$`T' = T \bot H` off one hyperbolic plane. The space of maps $`\operatorname{Hom}(S', T')`
({name}`TauCeti.FramedHermitianSpace.hom`) is split over $`\operatorname{Hom}(S, T')` by $`A`
({name}`TauCeti.IsotropicSplitting.homSource`) and over $`\operatorname{Hom}(S', T)` by $`X`
({name}`TauCeti.IsotropicSplitting.homTarget`). For an adelic $`q \times p` matrix $`\alpha` there
are two families of maps from the space of data of $`\operatorname{Hom}(S', T')` to that of
$`\operatorname{Hom}(S, T)`:

* the *term along the line* $`\lambda_+(\alpha)`: the slice at $`k_X \alpha` of the splitting
  induced by $`A`, followed by the zero term of the splitting of $`\operatorname{Hom}(S, T')`
  induced by $`X`;
* the *dual term along the line* $`\lambda_-(\alpha)`: the translate by the map
  $`l_X \alpha \operatorname{lCoord}_A`, followed by the zero terms of the splitting induced by $`X`
  and of the splitting of $`\operatorname{Hom}(S', T)` induced by $`A`.

The maps $`k_X \xi \operatorname{kCoord}_A` and $`l_X \xi \operatorname{lCoord}_A` span
$`q \times p` hyperbolic planes in $`\operatorname{Hom}(S', T')`, and $`\operatorname{Hom}(S', T')`
splits over the orthogonal sum $`H_{q \times p} \oplus \operatorname{Hom}(S, T)` of these planes and
$`\operatorname{Hom}(S, T)` ({name}`TauCeti.IsotropicSplitting.homPlane`). Removing the planes with
$`k` the second or the first copy of $`q \times p` gives the two mixed models of
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)`, and $`\lambda_+`, $`\lambda_-` are the slices of
the zero term of {name (full := TauCeti.IsotropicSplitting.homPlane)}`homPlane` in these two models.
The theta expansion in each model then gives Poisson's formula
$`\sum_\xi \theta_0(\lambda_+(\xi) f) = \sum_\xi \theta_0(\lambda_-(\xi) f)`, the sums running over
the rational $`q \times p` matrices.

## Main definitions

* {forward}`TauCeti.IsotropicSplitting.lineTerm`,
  {forward}`TauCeti.IsotropicSplitting.dualLineTerm`: the two families of terms along the line.

## Main results

* {forward}`TauCeti.IsotropicSplitting.lineTerm_eq_slice_comp_zeroTerm`,
  {forward}`TauCeti.IsotropicSplitting.dualLineTerm_eq_slice_comp_zeroTerm`: $`\lambda_+(\alpha)`
  and $`\lambda_-(\alpha)` are the slices at $`\alpha` of the zero term of
  {name (full := TauCeti.IsotropicSplitting.homPlane)}`homPlane`, for the splitting that removes the
  planes and for the one with its frames exchanged.
* {forward}`TauCeti.IsotropicSplitting.hasSum_apply_lineTerm`,
  {forward}`TauCeti.IsotropicSplitting.hasSum_apply_dualLineTerm`: both theta sums over the rational
  $`q \times p` matrices converge to the theta value of the zero term of
  {name (full := TauCeti.IsotropicSplitting.homPlane)}`homPlane`.
* {forward}`TauCeti.IsotropicSplitting.tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm`: *Poisson's
  formula along the line*,
  $`\sum_\xi \theta_0(\lambda_+(\xi) f) = \sum_\xi \theta_0(\lambda_-(\xi) f)`.

## References

Poisson's formula along the line is an adaptation, through the mixed models of one plane space, of
the computation of the terms along an isotropic line in the tower property of theta lifts:
S. Rallis, _On the Howe duality conjecture_, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, _Irreducibility of theta lifting for unitary groups_, J. Number Theory 133
(2013), Proposition 3.1.

The formalization is ported from the source's definition of the line terms, the source's plane
splitting, the source's plane model, the source's lemma writing the line terms as a composite with
the zero term and the source's lemma on the theta sum of the line terms in
[src/Lib/SiegelWeil/Tower/LineTerms.lean][LineTerms] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). The source treats one line in each space
($`p = q = \mathrm{Unit}`), indexes the two families by a boolean, fixes the theta functionals and
takes the Haar probability measures; here the frames have any rank, the two families are separate
definitions, the forms $`\theta` are any lattice-invariant forms or theta functionals and the
measures are any right-invariant probability measures.

[LineTerms]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/SiegelWeil/Tower/LineTerms.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField LieAlgebra.Orthogonal
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)

/-! ### The terms along a line -/

section LineTerm

variable {Φ : CMType E} (W : WeilData Φ)

section Positive

variable (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The *term along the line* $`\lambda_+(\alpha)` at an adelic $`q \times p` matrix {name}`α`: the
slice at $`k_X \alpha` of the splitting of $`\operatorname{Hom}(S', T')` induced by {lean}`A`,
followed by the zero term of the splitting of $`\operatorname{Hom}(S, T')` induced by {lean}`X`. The
zero terms are those of the forms {lean}`θ`, {lean}`θ₁`, {lean}`θ₀` on the spaces of data of
$`\operatorname{Hom}(S', T')`, $`\operatorname{Hom}(S, T')`, $`\operatorname{Hom}(S, T)` and of the
measures {lean}`μ`, $`\mu'` on $`\mathbb{A}^{m' \times p} / E^{m' \times p}` and
$`\mathbb{A}^{q \times n} / E^{q \times n}`. -/
def lineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L (A.homSource T').slice W μ θ θ₁
    (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2))

/-- $`\lambda_+(\alpha)` is the slice at $`k_X \alpha` of the splitting induced by {lean}`A`,
followed by the zero term of the splitting induced by {lean}`X`. -/
theorem lineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α = (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L
      (A.homSource T').slice W μ θ θ₁
        (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2)) :=
  (rfl)

end Positive

section Negative

variable (μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The *dual term along the line* $`\lambda_-(\alpha)` at an adelic $`q \times p` matrix {name}`α`:
the translate by the map $`l_X \alpha \operatorname{lCoord}_A`, followed by the zero term of the
splitting of $`\operatorname{Hom}(S', T')` induced by {lean}`X` and the zero term of the splitting
of $`\operatorname{Hom}(S', T)` induced by {lean}`A`. The zero terms are those of the forms
{lean}`θ`, {lean}`θ₂`, {lean}`θ₀` on the spaces of data of $`\operatorname{Hom}(S', T')`,
$`\operatorname{Hom}(S', T)`, $`\operatorname{Hom}(S, T)` and of the measures {lean}`μ`, $`\mu'` on
$`\mathbb{A}^{q \times n'} / E^{q \times n'}` and $`\mathbb{A}^{m \times p} / E^{m \times p}`. -/
def dualLineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L (X.homTarget S').slice W μ θ θ₂
    (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
      α.2 * A.lCoord.map (algebraMap E _)))

/-- $`\lambda_-(\alpha)` is the slice at $`\alpha \operatorname{lCoord}_A` of the splitting induced
by {lean}`X`, that is the zero term of the translate by $`l_X \alpha \operatorname{lCoord}_A`,
followed by the zero term of the splitting induced by {lean}`A`. -/
theorem dualLineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α = (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L
      (X.homTarget S').slice W μ θ θ₂ (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
        α.2 * A.lCoord.map (algebraMap E _))) :=
  (rfl)

end Negative

end LineTerm

/-! ### The two families of terms as slices of one zero term -/

section Expansion

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  (μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  [IsProbabilityMeasure μR] [μR.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ hθ₁ hθ₀ hθP h₄ h₇ in
/-- *The terms along the line are slices of one zero term*: $`\lambda_+(\alpha)` is the zero term of
{name}`homPlane` followed by the slice at {name}`α` of the splitting of
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` that removes the planes. Here {lean}`E` contains
primitive fourth and seventh roots of unity, {lean}`θ` is invariant under the rational vectors of
$`\operatorname{Hom}(S', T')`, {lean}`θ₁`, {lean}`θ₀` and $`\theta_P` are theta functionals of
$`\operatorname{Hom}(S, T')`, $`\operatorname{Hom}(S, T)` and
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` for right-invariant probability measures, and all
zero terms are taken against right-invariant probability measures. -/
theorem lineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ μ' hθ h₄ h₇ hθ₁ hθ₀ μP μR hθP (A.homSource T')
    (X.homTarget S) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p))
    (by
      rw [comp_ι, homPlane_ι_mul_removeHyperbolic_ι, homSource_comp_homTarget_ι])
    (A.homSource_comp_homTarget_k_gram_homPlane_comp_removeHyperbolic_k_eq_zero X hc hε)
    (homPlane_coreVec_removeHyperbolic_lVec A X hc hε α)

section Dual

variable (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant] [IsProbabilityMeasure μ₂']
  [μ₂'.IsAddRightInvariant] {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)

include hθ hθ₂ hθ₀ hθP h₄ h₇ in
/-- *The dual terms along the line are slices of one zero term*: $`\lambda_-(\alpha)` is the zero
term of {name}`homPlane` followed by the slice at {name}`α` of the splitting of
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` that removes the planes with its frames exchanged.
Here {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ` is invariant under
the rational vectors of $`\operatorname{Hom}(S', T')`, {lean}`θ₂`, {lean}`θ₀` and $`\theta_P` are
theta functionals of $`\operatorname{Hom}(S', T)`, $`\operatorname{Hom}(S, T)` and
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` for right-invariant probability measures, and all
zero terms are taken against right-invariant probability measures. -/
theorem dualLineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).swap.slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ₂ μ₂' hθ h₄ h₇ hθ₂ hθ₀ μP μR hθP (X.homTarget S')
    (A.homSource T) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p)).swap
    (by
      rw [comp_ι, swap_ι, homPlane_ι_mul_removeHyperbolic_ι, homTarget_comp_homSource_ι])
    (A.homTarget_comp_homSource_k_gram_homPlane_comp_swap_removeHyperbolic_k_eq_zero X hc hε)
    (by rw [swap_lVec, homPlane_coreVec_removeHyperbolic_kVec])

end Dual

end Expansion

/-! ### Poisson's formula along the line -/

section Poisson

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
  [IsProbabilityMeasure μ₂'] [μ₂'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)

include hθ hθ₁ hθ₀ h₄ h₇ hθP in
/-- *The theta expansion of the terms along the line*:
$`\sum_\xi \theta_0(\lambda_+(\xi) f) = \theta_P(ev_P f)`, the sum running over the rational
$`q \times p` matrices $`\xi`, where $`ev_P` is the zero term of {name}`homPlane` for a theta
functional $`\theta_P` of $`H_{q \times p} \oplus \operatorname{Hom}(S, T)`. Here {lean}`E` contains
primitive fourth and seventh roots of unity, {lean}`θ` is invariant under the rational vectors of
$`\operatorname{Hom}(S', T')`, {lean}`θ₁`, {lean}`θ₀` and $`\theta_P` are theta functionals of
$`\operatorname{Hom}(S, T')`, $`\operatorname{Hom}(S, T)` and
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` for right-invariant probability measures, and all
zero terms are taken against right-invariant probability measures. -/
theorem hasSum_apply_lineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.lineTerm_eq_slice_comp_zeroTerm X hc hε W μ μ' μP μR hθ hθ₁ hθ₀ hθP h₄ h₇,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

include hθ hθ₂ hθ₀ h₄ h₇ hθP in
/-- *The theta expansion of the dual terms along the line*:
$`\sum_\xi \theta_0(\lambda_-(\xi) f) = \theta_P(ev_P f)`, the sum running over the rational
$`q \times p` matrices $`\xi`, where $`ev_P` is the zero term of {name}`homPlane` for a theta
functional $`\theta_P` of $`H_{q \times p} \oplus \operatorname{Hom}(S, T)`. Here {lean}`E` contains
primitive fourth and seventh roots of unity, {lean}`θ` is invariant under the rational vectors of
$`\operatorname{Hom}(S', T')`, {lean}`θ₂`, {lean}`θ₀` and $`\theta_P` are theta functionals of
$`\operatorname{Hom}(S', T)`, $`\operatorname{Hom}(S, T)` and
$`H_{q \times p} \oplus \operatorname{Hom}(S, T)` for right-invariant probability measures, and all
zero terms are taken against right-invariant probability measures. -/
theorem hasSum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.dualLineTerm_eq_slice_comp_zeroTerm X hc hε W μP μR hθ hθ₀ hθP h₄ h₇ μ₂ μ₂' hθ₂,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).swap.hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

omit [IsProbabilityMeasure μP] [μP.IsAddRightInvariant] in
include hθ hθ₁ hθ₂ hθ₀ h₄ h₇ in
/-- *Poisson's formula along the line*: the theta values of the terms $`\lambda_+(\xi) f` and of the
dual terms $`\lambda_-(\xi) f` along the line have the same sum over the rational $`q \times p`
matrices $`\xi`. Here {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ` is
invariant under the rational vectors of $`\operatorname{Hom}(S', T')`, {lean}`θ₁`, {lean}`θ₂` and
{lean}`θ₀` are theta functionals of $`\operatorname{Hom}(S, T')`, $`\operatorname{Hom}(S', T)` and
$`\operatorname{Hom}(S, T)` for right-invariant probability measures, and all zero terms are taken
against right-invariant probability measures. -/
theorem tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    ∑' ξ : Matrix q p E, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) =
      ∑' ξ : Matrix q p E, θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) := by
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hc' := IsCMField.coe_star_mul_self_eq_neg_one hc
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨νP, θP, _, _, hθP⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((FramedHermitianSpace.hyperbolic (q × p) hc' hε).sum (S.hom T))
  let μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
      ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μP := ⟨Measure.addHaarMeasure_self⟩
  rw [(A.hasSum_apply_lineTerm X W μ μ' hθ hθ₁ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq,
    (A.hasSum_apply_dualLineTerm X W μ₂ μ₂' hθ hθ₂ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq]

end Poisson

end IsotropicSplitting

end TauCeti
