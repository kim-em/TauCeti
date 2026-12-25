/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Algebra.Group.AddChar.Reduction
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Group.OpenSubgroup.FiniteQuotient
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.Topology.Algebra.Ring.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# The tame local Gauss sum

Let $`F` be a topological ring, such as a finite product of non-archimedean local fields, with an
open subring $`O` (its integers) of measure one for an additively left-invariant Borel measure
$`\mu` (for instance a suitably normalised additive Haar measure), and a unit $`\varpi` of $`F`
lying in $`O` (a product of uniformisers). Let $`\pi`, a ring homomorphism from $`O` to $`R`, be a
surjection onto a finite ring with kernel $`\varpi O`, for instance $`O \to O / \varpi O`. A
multiplicative character $`\eta` of $`R` is primitive if for every $`a \ne 0` some unit $`1 + c a`
has $`\eta(1 + c a) \ne 1`, and an additive character $`\psi` of $`F` has conductor $`O` if $`\psi`
is trivial on $`t O` exactly when $`t \in O`.

The local Gauss sum is the Fourier transform over $`O` of $`\eta \circ \pi`. Since
$`x \mapsto \psi(t x)` has level $`\varpi` on $`O` exactly when $`\varpi t \in O`, the integral
vanishes unless $`\varpi t \in O`, and is then the average over $`R` of a shifted Gauss sum of
$`\eta` against the primitive additive character $`\pi(x) \mapsto \psi(\varpi^{-1} x)` of $`R`:

* {forward}`TauCeti.exists_setIntegral_mul_addChar_eq`: there is $`\gamma` with
  $`\|\gamma\|^2 = 1 / \#R` such that $`\int_{O} \eta(\pi(x)) \psi(t x) \, d\mu(x)` is
  $`\gamma \eta^{-1}(\pi(\varpi t))` when $`\varpi t \in O` and $`0` otherwise.
* {forward}`TauCeti.exists_setIntegral_inv_mulChar_mul_addChar_eq`: the same for a character $`\chi`
  of $`F` whose inverse on the units of $`O` is inflated from $`\eta`, with $`\pi` a local
  homomorphism: the integral over $`O` of $`\chi^{-1}(x) 1_{O^\times}(x) \psi(t x)` is
  $`\gamma \chi(\varpi t)` when $`\varpi t` is a unit of $`O` and $`0` otherwise.

The finite part is the Gauss sum of a primitive character of a finite ring,
{name}`MulChar.gaussSum_mulShift_eq_inv_mul_gaussSum`; the reduction of the integral to a finite sum
is {name}`MeasureTheory.card_smul_setIntegral_eq_measureReal_smul_sum`. The reduced additive
character is {name}`TauCeti.exists_isPrimitive_addChar_apply_eq`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, thesis (1950), §2.5.
* E. Lamprecht, _Allgemeine Theorie der Gaußschen Summen in endlichen kommutativen Ringen_,
  Math. Nachr. 9 (1953).
* K. Conrad, _Gauss and Jacobi sums on finite fields and $`\mathbb{Z}/m\mathbb{Z}`_, §4.

The statement and the route follow the source's lemma New.Exchange.exists_local_gauss_sum and, for
the $`\chi`-form {forward}`TauCeti.exists_setIntegral_inv_mulChar_mul_addChar_eq`, the source's
lemma New.TameLocalChar.invOnUnits_uniformizer_mul_add (file
[src/Lib/Weil/TameGaussSum.lean][TameGaussSum]) of the Lean formalization grh-lean of the Riemann
hypothesis for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit
[72fead1][grhlean-72fead1], Apache 2.0). Here the integrand is any function equal to
$`\eta \circ \pi` on $`O`, and $`O` need not be compact. No separate continuity hypothesis on
$`\psi` is needed: the conductor condition makes $`\psi` trivial on the open subgroup $`O`, hence
locally constant.

[TameGaussSum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/TameGaussSum.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory

namespace TauCeti

variable {F R : Type*} [CommRing F] [CommRing R] {O : Subring F} {ϖ : Fˣ} {π : O →+* R}
  [TopologicalSpace F] [IsTopologicalRing F] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F} [μ.IsAddLeftInvariant] [Fintype R]

open scoped Classical in
/-- *The tame local Gauss sum.* Let {lean}`μ` be an additively left-invariant Borel measure on
{lean}`F`, such as an additive Haar measure, and {lean}`O` an open subring of {lean}`F` with
{lean}`μ O = 1`. Let {lean}`ϖ` be a unit of {lean}`F` in {lean}`O`, and {lean}`π : O →+* R` a
surjection onto a finite ring with kernel $`\varpi O`. Let {lean}`η` be a primitive multiplicative
character of {lean}`R`, and {lean}`ψ` an additive character of {lean}`F` with conductor {lean}`O`.
Then there is $`\gamma` with $`\|\gamma\|^2 = 1 / \#R` such that for every function $`g` equal to
$`\eta \circ \pi` on {lean}`O` and every $`t`, the integral of $`g(x) \psi(t x)` over {lean}`O` is
$`\gamma \eta^{-1}(\pi(\varpi t))` when $`\varpi t \in O`, and $`0` otherwise. -/
theorem exists_setIntegral_mul_addChar_eq (hO : IsOpen (O : Set F)) (hμO : μ O = 1)
    (hϖ : (ϖ : F) ∈ O) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩}) {η : MulChar R ℂ}
    (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ∀ t : F, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧
      ∀ g : F → ℂ, (∀ x : O, g x = η (π x)) → ∀ t : F,
        ∫ x in (O : Set F), g x * ψ (t * x) ∂μ =
          if h : (ϖ : F) * t ∈ O then γ * η⁻¹ (π ⟨_, h⟩) else 0 := by
  obtain ⟨φ, hφ, hφψ⟩ := exists_isPrimitive_addChar_apply_eq hϖ hπ hker hψ
  have hshift := MulChar.gaussSum_mulShift_eq_inv_mul_gaussSum hη φ
  have hcard : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨gaussSum η φ / Fintype.card R, ?_, fun g hg t ↦ ?_⟩
  · rw [norm_div, norm_gaussSum_of_forall_mulShift hshift hφ, Complex.norm_natCast, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  split_ifs with h
  · -- on `O` the integrand is `η r φ (u r)` at `r = π x`, with `u = π (ϖ t)`
    set u := π ⟨_, h⟩ with hu
    have hfac (x : O) : g x * ψ (t * x) = η (π x) * φ (u * π x) := by
      rw [hg, hu, ← map_mul, hφψ]
      congr 2
      simp [mul_assoc]
    have hsum := card_smul_setIntegral_eq_measureReal_smul_sum (μ := μ) (H := O) hO
      (by simp [hμO]) (π := π.toAddMonoidHom) hπ (isLocallyConstant_of_ker_eq_span hO hϖ hker)
      (f := fun x ↦ g x * ψ (t * x)) (Φ := fun r ↦ η r * φ (u * r)) hfac
    have hgauss : ∑ r, η r * φ (u * r) = η⁻¹ u * gaussSum η φ := by
      rw [← hshift u]
      simp only [gaussSum, AddChar.mulShift_apply]
    rw [measureReal_def, hμO, ENNReal.toReal_one, one_smul, hgauss, nsmul_eq_mul] at hsum
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    linear_combination hsum
  · -- translating by `ϖ s` multiplies the integral by `ψ (ϖ t s)`, so it vanishes
    by_contra hne
    refine h ((hψ _).mp fun s hs ↦ ?_)
    have hϖs : (ϖ : F) * s ∈ O := O.mul_mem hϖ hs
    have htr := setIntegral_add_left_eq_self_of_mem (μ := μ) (fun x ↦ g x * ψ (t * x)) hϖs
    have hfac : ∫ x in (O : Set F), g ((ϖ : F) * s + x) * ψ (t * ((ϖ : F) * s + x)) ∂μ =
        ψ ((ϖ : F) * t * s) * ∫ x in (O : Set F), g x * ψ (t * x) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hO.measurableSet fun x hx ↦ ?_
      have hπs : π ⟨_, hϖs⟩ = 0 := (map_eq_zero_iff_inv_mul_mem hϖ hker _).mpr (by simpa using hs)
      have hgx : g ((ϖ : F) * s + x) = g x := by
        rw [hg ⟨_, O.add_mem hϖs hx⟩, hg ⟨x, hx⟩]
        congr 1
        rw [← sub_eq_zero, ← map_sub]
        convert hπs using 2
        ext
        simp
      rw [hgx, mul_add, AddChar.map_add_eq_mul, mul_left_comm t, ← mul_assoc (ϖ : F) t s]
      ring
    rw [htr] at hfac
    exact (mul_eq_right₀ hne).mp hfac.symm

open scoped Classical in
/-- *The tame local Gauss sum of a character of {lean}`F`.* In the setting of
{name}`exists_setIntegral_mul_addChar_eq`, let {lean}`π` be a local homomorphism (as it is when
{lean}`ϖ` lies in the Jacobson radical of {lean}`O`), and let {lean}`χ` be a multiplicative
character of {lean}`F` whose inverse on the units of {lean}`O` is inflated from {lean}`η`. Then
there is $`\gamma` with $`\|\gamma\|^2 = 1 / \#R` such that for every $`t`, the integral over
{lean}`O` of $`\chi^{-1}(x) \psi(t x)`, cut off to the units of {lean}`O`, is
$`\gamma \chi(\varpi t)` when $`\varpi t` is a unit of {lean}`O`, and $`0` otherwise. -/
theorem exists_setIntegral_inv_mulChar_mul_addChar_eq [IsLocalHom π] (hO : IsOpen (O : Set F))
    (hμO : μ O = 1) (hϖ : (ϖ : F) ∈ O) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩}) {η : MulChar R ℂ}
    (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    {χ : MulChar F ℂ} (hχ : ∀ x : O, IsUnit x → η (π x) = χ⁻¹ x)
    {ψ : AddChar F ℂ} (hψ : ∀ t : F, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧ ∀ t : F,
      ∫ x in (O : Set F), {x | ∃ h : x ∈ O, IsUnit (⟨x, h⟩ : O)}.indicator (⇑χ⁻¹) x *
          ψ (t * x) ∂μ =
        if ∃ h : (ϖ : F) * t ∈ O, IsUnit (⟨_, h⟩ : O) then γ * χ (ϖ * t) else 0 := by
  obtain ⟨γ, hγ, hint⟩ := exists_setIntegral_mul_addChar_eq (μ := μ) hO hμO hϖ hπ hker hη hψ
  refine ⟨γ, hγ, fun t ↦ ?_⟩
  rw [hint _ (fun x ↦ ?_) t]
  · split_ifs with h hu hu
    · rw [MulChar.inv_apply_eq_inv', hχ _ hu.2, MulChar.inv_apply_eq_inv', inv_inv]
    · rw [MulChar.map_nonunit _ (fun h' ↦ hu ⟨h, isUnit_of_map_unit π _ h'⟩), mul_zero]
    · exact absurd hu.1 h
    · rfl
  · rw [Set.indicator_apply]
    split_ifs with hx
    · rw [hχ x hx.2]
    · rw [MulChar.map_nonunit _ (fun h' ↦ hx ⟨x.property, isUnit_of_map_unit π _ h'⟩)]

end TauCeti
