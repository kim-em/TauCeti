/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Ideal.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals stable under derivations

An ideal $`I` of a commutative ring $`R` is stable under a derivation $`\delta` of $`R` when
$`\delta I \subseteq I`. This file records a source of stable ideals and a consequence of stability
under derivations dual to a family of elements.

_Annihilators._ Let $`M` be an $`R`-module with an operator $`L : M \to M` obeying the Leibniz rule
$`L (s \cdot m) = \delta s \cdot m + s \cdot L m` along $`\delta`, such as the Lie derivative on
Kähler differentials, and let $`N` be a submodule with $`L N \subseteq N`. Then the annihilator of
$`M / N` is $`\delta`-stable: if $`a \cdot M \subseteq N`, then
$`\delta a \cdot m = L (a \cdot m) - a \cdot L m \in N` for every $`m`.

_Dual coordinates._ Let $`k` be a field, $`R` a $`k`-algebra, and $`x_j \in R`, $`\delta_i`
$`k`-derivations of $`R` with $`\delta_i x_j = \delta_{ij}` (Kronecker delta). Then
$`\delta_i (p(x)) = (\partial p/\partial X_i)(x)` for every polynomial $`p` over $`k`
({name}`Derivation.map_aeval_eq_aeval_pderiv`), so the preimage of a $`\delta_i`-stable ideal $`P`
under $`p \mapsto p(x)` is stable under every partial derivative. In characteristic zero such an
ideal of the polynomial ring is {lean}`(⊥ : Ideal ℕ)` or $`\top`
({name}`Ideal.derivativeIdeal_le_self_iff`); so if $`P` is proper, the images of the $`x_j` in
$`R / P` are algebraically independent over $`k`. Characteristic zero is needed: in
$`\mathbb{F}_p[x]` the ideal $`(x^p)` is stable under $`d/dx`, while $`x` is algebraic modulo it.

Together with the stability of minimal primes over a stable ideal in characteristic zero
({name (scope := "TauCeti.RingTheory.Derivation.MinimalPrime")}`Derivation.apply_mem_of_mem_minimalPrimes`),
these give the transcendence-degree bound in the differential smoothness criterion: a prime minimal
over the annihilator of the differentials modulo coordinate differentials has residue field of
transcendence degree at least the number of coordinates.

## Main results

* {forward}`Derivation.apply_mem_annihilator_quotient`: the annihilator of $`M / N` is stable under
  $`\delta` when $`N` is stable under an operator obeying the Leibniz rule along $`\delta`.
* {forward}`TauCeti.algebraicIndependent_mk_of_forall_apply_mem`: in characteristic zero, elements
  with dual derivations stay algebraically independent modulo every proper stable ideal.

## References

* E. Hamann, _A question about differential ideals_, arXiv:math/0311006, proof of Lemma 0.1: the
  computation showing that annihilators are stable.
* A. Nobile, _Notes on Nash modification_, arXiv:2404.09102, Section 2, proof of Proposition 2.3:
  the use of coordinates and dual derivations to bound the dimension of a stable prime.
-/

public section

open MvPolynomial

namespace Derivation

/-- *Annihilators of quotients by stable submodules are stable.* Let $`L : M \to M` obey the Leibniz
rule $`L (s \cdot m) = \delta s \cdot m + s \cdot L m` along a derivation {lean}`δ` of {lean}`S`,
and let {lean}`N` be a submodule with $`L N \subseteq N`. Then {lean}`δ` maps the annihilator of
$`M / N` into itself. -/
theorem apply_mem_annihilator_quotient {k S M : Type*} [CommSemiring k] [CommRing S] [Algebra k S]
    [AddCommGroup M] [Module S M] (δ : Derivation k S S) {L : M → M}
    (hL : ∀ (s : S) (m : M), L (s • m) = δ s • m + s • L m) {N : Submodule S M}
    (hN : ∀ m ∈ N, L m ∈ N) {a : S} (ha : a ∈ Module.annihilator S (M ⧸ N)) :
    δ a ∈ Module.annihilator S (M ⧸ N) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at ha ⊢
  intro m _
  rw [eq_sub_of_add_eq (hL a m).symm]
  exact N.sub_mem (hN _ (ha m trivial)) (ha _ trivial)

end Derivation

namespace TauCeti

/-- *Elements with dual derivations stay algebraically independent modulo a stable ideal*, in
characteristic zero. Let {lean}`R` be an algebra over a field {lean}`k` of characteristic zero, and
let $`x_j \in R` and {lean}`k`-derivations $`\delta_i` of {lean}`R` satisfy
$`\delta_i x_j = \delta_{ij}`. If a proper ideal {lean}`P` is stable under every $`\delta_i`, then
the images of the $`x_j` in $`R / P` are algebraically independent over {lean}`k`.
-/
theorem algebraicIndependent_mk_of_forall_apply_mem {k R ι : Type*} [Field k] [CharZero k]
    [CommRing R] [DecidableEq ι] [Algebra k R] {x : ι → R} {δ : ι → Derivation k R R}
    (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0) {P : Ideal R} (hP : P ≠ ⊤)
    (hPδ : ∀ i, ∀ a ∈ P, δ i a ∈ P) :
    AlgebraicIndependent k (Ideal.Quotient.mk P ∘ x) := by
  -- The preimage of `P` in the polynomial ring is stable under every partial derivative, hence
  -- `⊥` or `⊤`; it is not `⊤` because `P` is proper.
  let e : MvPolynomial ι k →+* R := aeval (R := k) x
  have hJ : (P.comap e).derivativeIdeal k ≤ P.comap e :=
    Ideal.derivativeIdeal_le_iff_pderiv.mpr ⟨le_rfl, fun i f hf ↦ by
      rw [Ideal.mem_comap, RingHom.coe_coe, ← (δ i).map_aeval_eq_aeval_pderiv (hδ i)]
      exact hPδ i _ hf⟩
  have hJ' : P.comap e ≠ ⊤ := Ideal.comap_ne_top _ hP
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have hp' : p ∈ P.comap e := by
    rw [Ideal.mem_comap, RingHom.coe_coe, ← Ideal.Quotient.eq_zero_iff_mem, ← hp]
    simpa [Ideal.Quotient.mkₐ_eq_mk, Function.comp_def] using
      comp_aeval_apply (f := x) (Ideal.Quotient.mkₐ k P) p
  simpa [(Ideal.derivativeIdeal_le_self_iff.mp hJ).resolve_right hJ'] using hp'

end TauCeti
