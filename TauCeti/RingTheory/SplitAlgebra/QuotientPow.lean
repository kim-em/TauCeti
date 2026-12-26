/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.Ideal.ArtinRees
public import TauCeti.RingTheory.SplitAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splittings modulo powers of an ideal

Let $`R` be a noetherian ring, $`I` an ideal of $`R` contained in its Jacobson radical, and $`S` a
finite $`R`-algebra. Then $`S` is split over $`R` as soon as $`S / I^m S` is split over $`R / I^m`
for every $`m`; in fact a single level $`m`, depending on $`R`, $`I` and $`S`, suffices. For
instance, over a noetherian local ring a finite algebra is split exactly when it is split modulo
every power of the maximal ideal, that is, over all the artinian quotients of $`R`.

The maps $`\operatorname{Hom}_R(S, R) \to \operatorname{Hom}_R(S, R / I^n)` need not be surjective,
but by the Artin–Rees lemma their cokernels form a pro-zero tower
({name}`Ideal.exists_mkQ_comp_eq_factorPow_comp`): there is a shift $`k` such that every $`R`-linear
map $`S \to R / I^{n + k}`, reduced modulo $`I^n`, lifts to an $`R`-linear map $`S \to R`. Lifting a
splitting modulo $`I^{1 + k}` gives $`f : S \to R` with $`f 1 \in 1 + I`, a unit because $`I` lies
in the Jacobson radical, and $`(f 1)^{-1} f` is a splitting.

The Jacobson radical hypothesis is needed: for $`R = \mathbb{Z}` and $`I = \mathbb{Z}` every
quotient $`\mathbb{Z} / I^m` is zero, so the quotients of every algebra are split, but
$`\mathbb{Z} \to \mathbb{Z} / 2` has no retraction.

This is the step that passes from splittings modulo powers of $`p` to a splitting in André's and
Bhatt's proofs of the direct summand theorem.

## Main results

* {forward}`TauCeti.exists_splitAlgebra_of_splitAlgebra_quotient_pow`: there is a level $`m` such
  that a splitting of $`S / I^m S` over $`R / I^m` gives a splitting of $`S` over $`R`.
* {forward}`TauCeti.splitAlgebra_iff_forall_splitAlgebra_quotient_pow`: $`S` is split over $`R` if
  and only if $`S / I^m S` is split over $`R / I^m` for every $`m`.

## References

* B. Bhatt, _On the direct summand conjecture and its derived variant_, Invent. Math. 212 (2018),
  Lemma 5.3 and the proof of Theorem 5.4.
* Y. André, _La conjecture du facteur direct_, Publ. Math. IHÉS 127 (2018), §3.4.
-/

public section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
  [Module.Finite R S] {I : Ideal R}

/-- Let {lean}`S` be a finite algebra over a noetherian ring {lean}`R` and {lean}`I` an ideal of
{lean}`R` contained in its Jacobson radical. There is a level $`m` such that {lean}`S` is split over
{lean}`R` as soon as $`S / I^m S` is split over $`R / I^m`. -/
theorem exists_splitAlgebra_of_splitAlgebra_quotient_pow (hI : I ≤ Ring.jacobson R) :
    ∃ m : ℕ, SplitAlgebra (R ⧸ I ^ m) (S ⧸ (I ^ m).map (algebraMap R S)) →
      SplitAlgebra R S := by
  obtain ⟨k, hk⟩ := Ideal.exists_mkQ_comp_eq_factorPow_comp (M := S) (N := R) I
  refine ⟨1 + k, fun h ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := splitAlgebra_iff_exists_linearMap.1 h
  have hpow (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  -- Read `ρ` as an `R`-linear map `S → R ⧸ I ^ (1 + k)`; its reduction modulo `I` lifts to
  -- `f : S → R` with `f 1 ≡ 1` modulo `I`.
  let g : S →ₗ[R] R ⧸ (I ^ (1 + k) • ⊤ : Submodule R R) :=
    Submodule.factor (hpow _).ge ∘ₗ ρ.restrictScalars R ∘ₗ (Ideal.Quotient.mkₐ R _).toLinearMap
  obtain ⟨f, hf⟩ := hk 1 g
  have hone : (1 : R ⧸ I ^ (1 + k)) = Submodule.Quotient.mk 1 := by
    rw [Ideal.Quotient.mk_eq_mk, map_one]
  have hf1 : Submodule.Quotient.mk (f 1) =
      (Submodule.Quotient.mk 1 : R ⧸ (I ^ 1 • ⊤ : Submodule R R)) := by
    have := LinearMap.congr_fun hf 1
    simp only [g, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
      LinearMap.restrictScalars_apply, hρ] at this
    rw [hone] at this
    simpa using this
  refine .of_isUnit_map_one f (Ideal.isUnit_of_sub_one_mem_jacobson _ (hI ?_))
  rwa [Submodule.Quotient.eq, hpow, pow_one] at hf1

/-- Let {lean}`S` be a finite algebra over a noetherian ring {lean}`R` and {lean}`I` an ideal of
{lean}`R` contained in its Jacobson radical. Then {lean}`S` is split over {lean}`R` if and only if
$`S / I^m S` is split over $`R / I^m` for every $`m`. -/
theorem splitAlgebra_iff_forall_splitAlgebra_quotient_pow (hI : I ≤ Ring.jacobson R) :
    SplitAlgebra R S ↔ ∀ m : ℕ, SplitAlgebra (R ⧸ I ^ m) (S ⧸ (I ^ m).map (algebraMap R S)) := by
  refine ⟨fun h m ↦ h.quotient _, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_splitAlgebra_of_splitAlgebra_quotient_pow (S := S) hI
  exact hm (h m)

end TauCeti
