/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.CongruenceModule.Basic
public import TauCeti.RingTheory.FittingIdeal.Cotangent
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent spaces and congruence ideals

Let $`O` be a commutative ring, $`T` a commutative $`O`-algebra and $`\delta \colon T \to O` an
augmentation (an {name}`AlgHom`) with finitely generated kernel $`I`. The zeroth Fitting ideal over
$`O` of the cotangent space $`I / I^2` lies in the congruence ideal
$`\eta_{\delta} = \delta(\operatorname{Ann}_T I)`
({forward}`AlgHom.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal`). Indeed the Fitting ideals of
$`I / I^2` are the images under $`\delta` of those of $`I`
({name}`AlgHom.fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker`), and the zeroth Fitting ideal of
$`I` annihilates $`I`.

Over a discrete valuation ring $`O` this gives *Wiles' inequality*
$`\operatorname{length}_O(O / \eta_{\delta}) \le \operatorname{length}_O(I / I^2)`
({forward}`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker`), with lengths in
{lean}`ℕ∞`. If an $`O`-algebra map $`r` from $`R` to $`T` is surjective and
$`\varepsilon = \delta \circ r`, then $`\ker \varepsilon / (\ker \varepsilon)^2` maps onto
$`I / I^2`, so its length bounds $`\operatorname{length}_O(O / \eta_{\delta})` as well
({forward}`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective`). This is
the inequality of the numerical criterion of Wiles, Lenstra, and de Smit, Rubin and Schoof. In that
criterion $`R` and $`T` are complete Noetherian local $`O`-algebras, $`T` is finite and flat over
$`O` and $`\eta_{\delta} \ne 0`, and the equality case characterizes isomorphisms $`R \cong T` of
complete intersections; that equality case is not proved here. The inequality itself needs no
hypothesis on $`R` and none on $`T` beyond the finite generation of $`\ker \delta`. When
$`\eta_{\delta} = 0` it says that the cotangent spaces have infinite length.

Finite generation of $`\ker \delta` cannot be dropped. For the monoid algebra
$`T = O[x^q : q \in \mathbb{Q}, q \ge 0]` and the augmentation $`\delta` sending each $`x^q` with
$`q > 0` to $`0`, the kernel $`I` satisfies $`I = I^2`, so $`I / I^2 = 0`, while
$`\operatorname{Ann}_T I = 0` because $`T` is a domain, so $`O / \eta_{\delta} = O` has infinite
length.

## Main results

* {forward}`AlgHom.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal`:
  $`\operatorname{Fitt}_0(I / I^2) \le \eta_{\delta}`.
* {forward}`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker`: Wiles' inequality
  $`\operatorname{length}(O / \eta_{\delta}) \le \operatorname{length}(I / I^2)` over a discrete
  valuation ring.
* {forward}`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective`: the same
  bound for the cotangent space of $`R` at $`\varepsilon = \delta \circ r`, for any surjection
  $`r` of $`O`-algebras from $`R` to $`T`.

## References

* B. de Smit, K. Rubin and R. Schoof, _Criteria for complete intersections_, in *Modular forms and
  Fermat's Last Theorem*, Springer (1997), Criterion I and §3.
* H. Lenstra, _Complete intersections and Gorenstein rings_, in *Elliptic curves, modular forms
  and Fermat's Last Theorem*, International Press (1995).
* A. Wiles, _Modular elliptic curves and Fermat's Last Theorem_, Ann. of Math. 141 (1995),
  Appendix.
-/

public section

open Module TauCeti

namespace AlgHom

variable {O T : Type*} [CommRing O] [CommRing T] [Algebra O T] (δ : T →ₐ[O] O)

/-- *The zeroth Fitting ideal of the cotangent space lies in the congruence ideal.* For an
augmentation {lean}`δ : T →ₐ[O] O` with finitely generated kernel $`I`,
$`\operatorname{Fitt}_0(I / I^2) \le \delta(\operatorname{Ann}_T I)`. -/
theorem fittingIdeal_cotangent_ker_zero_le_congruenceIdeal
    [Module.Finite T (RingHom.ker (δ : T →+* O))] :
    fittingIdeal O (RingHom.ker (δ : T →+* O)).Cotangent 0 ≤ δ.congruenceIdeal := by
  rw [δ.fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker, congruenceIdeal_def]
  exact Ideal.map_mono fittingIdeal_zero_le_annihilator

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- *Wiles' inequality.* For an augmentation {lean}`δ : T →ₐ[O] O` over a discrete valuation ring,
with finitely generated kernel $`I`, the congruence module $`O / \eta_{\delta}` has length at most
that of the cotangent space $`I / I^2`. Both lengths are in {lean}`ℕ∞`. -/
theorem length_quotient_congruenceIdeal_le_length_cotangent_ker
    [Module.Finite T (RingHom.ker (δ : T →+* O))] :
    length O (O ⧸ δ.congruenceIdeal) ≤ length O (RingHom.ker (δ : T →+* O)).Cotangent :=
  length_quotient_le_length_of_fittingIdeal_zero_le
    δ.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal

/-- *The inequality of the numerical criterion.* Let {lean}`r : R →ₐ[O] T` be a surjection of
{lean}`O`-algebras over a discrete valuation ring, with augmentations {lean}`ε : R →ₐ[O] O` and
{lean}`δ : T →ₐ[O] O` such that $`\delta \circ r = \varepsilon`, and suppose that $`\ker \delta` is
finitely generated. Then the congruence module $`O / \eta_{\delta}` of {lean}`T` has length at most
that of the cotangent space $`\ker \varepsilon / (\ker \varepsilon)^2` of {lean}`R`. -/
theorem length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective
    [Module.Finite T (RingHom.ker (δ : T →+* O))] {R : Type*} [CommRing R] [Algebra O R]
    {ε : R →ₐ[O] O}
    (r : R →ₐ[O] T) (hr : Function.Surjective r) (hε : δ.comp r = ε) :
    length O (O ⧸ δ.congruenceIdeal) ≤ length O (RingHom.ker (ε : R →+* O)).Cotangent := by
  subst hε
  refine δ.length_quotient_congruenceIdeal_le_length_cotangent_ker.trans
    (length_le_of_surjective
      (g := Ideal.mapCotangent _ _ r fun _ hx ↦ by simpa [RingHom.mem_ker] using hx) ?_)
  intro y
  obtain ⟨⟨t, ht⟩, rfl⟩ := (RingHom.ker (δ : T →+* O)).toCotangent_surjective y
  obtain ⟨x, rfl⟩ := hr t
  exact ⟨(RingHom.ker ((δ.comp r : R →ₐ[O] O) : R →+* O)).toCotangent ⟨x, ht⟩,
    Ideal.mapCotangent_toCotangent ..⟩

end AlgHom
