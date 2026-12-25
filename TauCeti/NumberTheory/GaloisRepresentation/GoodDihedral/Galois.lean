/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.GaloisRepresentation.GoodDihedral.Solvable
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.QuadraticCharacter
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-solvable image at a good-dihedral prime of a Galois representation

Let $`\rho : G_{\mathbb{Q}} \to \operatorname{GL}_2(K)` be a representation with open kernel, let
$`q` be a good-dihedral prime for $`\rho` ({name}`MonoidHom.IsGoodDihedralAt`) with respect to
inertia homomorphisms whose image at $`q` contains the inertia group $`I_Q` at a prime $`Q` of
$`\mathbb{Q}^{\mathrm{alg}}` above $`q`, and let $`\varphi` be an arithmetic Frobenius element at
$`Q` acting on the inertia at $`q` through the $`q`-th power. Suppose that every prime $`s \ne q` at
which $`\rho` ramifies satisfies {forward_lean}`(s : ℕ) ≤ max ((N : ℕ) / q ^ 2).maxPrimeFac p`,
where {forward_lean}`Nat.maxPrimeFac n` is the largest prime factor of $`n`. (For a residual
representation of characteristic $`p` and conductor $`N` with $`q^2 \mathrel{\|} N`, such a prime
divides $`N/q^2` or equals $`p`.) Then the image of $`\rho` is not solvable.

This is the Galois form of the group-theoretic statement
{name}`MonoidHom.IsGoodDihedralAt.not_isSolvable_range`, whose remaining hypothesis concerns
quadratic characters $`\varepsilon` of $`G_{\mathbb{Q}}` with $`\ker \rho \le \ker \varepsilon` that
are trivial on the inertia at $`q`. Such an $`\varepsilon` has open kernel, is unramified at $`q`,
and ramifies only at primes $`s \ne q` at which $`\rho` ramifies, for which the definition of a
good-dihedral prime gives $`q \equiv 1 (\operatorname{mod}(s))`. With
$`q \equiv 1 (\operatorname{mod}(8))`, the quadratic field cut out by $`\varepsilon` is then split
at $`q`, so $`\varepsilon \varphi = 1`
({name}`TauCeti.GaloisRep.apply_eq_one_of_isArithFrobAtIntegralPrime_of_mod_eq_one`).

## Main results

* {forward}`MonoidHom.IsGoodDihedralAt.not_isSolvable_range_of_isArithFrobAtIntegralPrime`: a Galois
  representation with a good-dihedral prime $`q`, ramified away from $`q` only at primes at most
  {forward_lean}`max ((N : ℕ) / q ^ 2).maxPrimeFac (p : ℕ)`, has non-solvable image.

## References

* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (I)_, Invent. Math. 178
  (2009), Lemma 6.3(i) and its proof.
-/

public section

open NumberField IsDedekindDomain TauCeti.GaloisRep

namespace MonoidHom.IsGoodDihedralAt

variable {K : Type*} [Field K] {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) K}
  {I : ℕ → Type*} [∀ q, Group (I q)] {ι : ∀ q, I q →* Field.absoluteGaloisGroup ℚ} {p N q : ℕ}

/-- *Non-solvable image at a good-dihedral prime of a Galois representation.* Let
{lean}`(ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) K)` have open kernel, and let {lean}`q` be
good-dihedral for {lean}`ρ`. Let
{lean}`Q` be a prime ideal of the integral closure of {lean}`𝓞 ℚ` in $`\mathbb{Q}^{\mathrm{alg}}`,
above the place {lean}`v` of {lean}`q`, whose inertia group lies in the image of {lean}`ι q`, and
{lean}`φ` an arithmetic Frobenius element at {lean}`Q` with
$`\rho(\varphi x \varphi^{-1}) = \rho(x)^q` on the inertia at {lean}`q`. If every place $`w \ne v`
at which {lean}`ρ` ramifies (some inertia group above $`w` is not in the kernel) has norm at most
{forward_lean}`max ((N : ℕ) / q ^ 2).maxPrimeFac (p : ℕ)` (the larger of {lean}`p` and the largest
prime factor of $`N / q^2`), then the image of {lean}`ρ` is not solvable.
-/
theorem not_isSolvable_range_of_isArithFrobAtIntegralPrime
    (h : ρ.IsGoodDihedralAt ι p N q) (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : Ideal.absNorm v.asIdeal = q)
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hι : inertiaGroup ℚ Q ≤ (ι q).range)
    {φ : Field.absoluteGaloisGroup ℚ} (hφ : IsArithFrobAtIntegralPrime φ Q)
    (hφι : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q)
    (hram : ∀ (w : HeightOneSpectrum (𝓞 ℚ))
      (Q' : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))), Q'.IsMaximal →
        Q'.under (𝓞 ℚ) = w.asIdeal → ¬ inertiaGroup ℚ Q' ≤ ρ.ker → w ≠ v →
          Ideal.absNorm w.asIdeal ≤ max (N / q ^ 2).maxPrimeFac p) :
    ¬ Group.IsSolvable ρ.range := by
  refine h.not_isSolvable_range hφι fun ε hker hει ↦
    apply_eq_one_of_isArithFrobAtIntegralPrime_of_mod_eq_one (Subgroup.isOpen_mono hker hρ)
      h.mod_eight_eq_one hv hQv ?_ ?_ hφ
  · -- `ε` is trivial on the inertia at `Q`, which `ι q` covers.
    rintro _ hg
    obtain ⟨x, rfl⟩ := hι hg
    exact hει x
  · -- A place other than `v` at which `ε` ramifies is one at which `ρ` ramifies.
    intro w Q' hQ' hQ'w hle hwv
    exact h.mod_eq_one_of_prime_le _ (Rat.HeightOneSpectrum.prime_absNorm_asIdeal w)
      (hram w Q' hQ' hQ'w (fun hρ' ↦ hle (hρ'.trans hker)) hwv)

end MonoidHom.IsGoodDihedralAt
