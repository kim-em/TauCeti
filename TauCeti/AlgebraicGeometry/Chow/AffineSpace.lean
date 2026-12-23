/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.PrimeElement
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Chow.Localization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Chow groups of affine spaces in codimension one

Let $`\kappa` be a field and $`R` a finitely generated $`\kappa`-algebra of Krull dimension $`n`
which is a unique factorization domain. Every Weil divisor on $`\operatorname{Spec} R` is principal
({name (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.subsingleton_classGroup_of_uniqueFactorizationMonoid)}`SchemeWeilDivisor.subsingleton_classGroup_of_uniqueFactorizationMonoid`),
so by the divisor class comparison
$`\operatorname{Cl}(\operatorname{Spec} R) \simeq \operatorname{CH}_{n-1}(\operatorname{Spec} R)`
({name (full := TauCeti.AlgebraicGeometry.Chow.classGroupEquivChowGroup)}`Chow.classGroupEquivChowGroup`)
the Chow group of codimension-one cycles vanishes:

* {forward (full := TauCeti.AlgebraicGeometry.Chow.subsingleton_chowGroup_of_uniqueFactorizationMonoid)}`Chow.subsingleton_chowGroup_of_uniqueFactorizationMonoid`:
  $`\operatorname{CH}_{n-1}(\operatorname{Spec} R) = 0`.

The polynomial rings $`\kappa[X_1, \ldots, X_n]` are such algebras, which gives the following
computations on affine space $`\mathbb{A}^n_{\kappa} = \operatorname{Spec} \kappa[X_1, \ldots, X_n]`
and the affine line $`\mathbb{A}^1_{\kappa} = \operatorname{Spec} \kappa[X]`.

* {forward (full := TauCeti.AlgebraicGeometry.Chow.subsingleton_chowGroup_affineSpace)}`Chow.subsingleton_chowGroup_affineSpace`:
  $`\operatorname{CH}_n(\mathbb{A}^{n+1}_{\kappa}) = 0`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.div_X_affineLine)}`Chow.div_X_affineLine`: the
  principal cycle of the coordinate $`t` on $`\mathbb{A}^1_{\kappa}` is the cycle of the origin,
  $`[0] = \operatorname{div}(t)`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.subsingleton_chowGroup_zero_affineLine)}`Chow.subsingleton_chowGroup_zero_affineLine`:
  $`\operatorname{CH}_0(\mathbb{A}^1_{\kappa}) = 0`; every closed point $`x` of
  $`\mathbb{A}^1_{\kappa}` is the zero locus of a prime polynomial $`p`, and
  $`[x] = \operatorname{div}(p)`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.subsingleton_chowGroup_zero_multiplicativeGroup)}`Chow.subsingleton_chowGroup_zero_multiplicativeGroup`:
  on the open complement $`\mathbb{G}_m = \operatorname{Spec} \kappa[X][X^{-1}]` of the origin,
  $`\operatorname{CH}_0(\mathbb{G}_m) = 0`, as the image of
  $`\operatorname{CH}_0(\mathbb{A}^1_{\kappa})` under the surjective restriction
  $`\operatorname{CH}_0(\mathbb{A}^1_{\kappa}) \to \operatorname{CH}_0(\mathbb{G}_m) \to 0` of the
  localization sequence
  ({name (full := TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict_surjective)}`Chow.ChowGroup.restrict_surjective`).

These are the computations on $`\mathbb{A}^1` and $`\mathbb{G}_m` that accompany the localization
sequence of Fulton, _Intersection Theory_, Proposition 1.8.
-/

public section

open AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ]

/-- *The Chow group of codimension-one cycles of a unique factorization domain vanishes.* For a
finitely generated algebra {lean}`R` of Krull dimension {lean}`n` over a field {lean}`κ` which is a
unique factorization domain, $`\operatorname{CH}_{n-1}(\operatorname{Spec} R) = 0`: every Weil
divisor on $`\operatorname{Spec} R` is principal. -/
theorem subsingleton_chowGroup_of_uniqueFactorizationMonoid {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Algebra κ R] [Algebra.FiniteType κ R] [UniqueFactorizationMonoid R]
    {n : ℕ}
    (hn : ringKrullDim R = n) :
    Subsingleton (ChowGroup (Spec (.of R)) (n - 1)) := by
  let _ : (Spec (.of R)).Over (Spec (.of κ)) := ⟨Spec.algebraMap κ R⟩
  have : LocallyOfFiniteType (Spec (.of R) ↘ Spec (.of κ)) :=
    LocallyOfFiniteType.Spec_algebraMap
  have hdim : topologicalKrullDim (Spec (.of R)) = n :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := R)).trans hn
  exact (classGroupEquivChowGroup κ hdim).symm.subsingleton

/-- The Chow group $`\operatorname{CH}_n(\mathbb{A}^{n+1}_{\kappa})` of codimension-one cycles on
affine space vanishes. -/
theorem subsingleton_chowGroup_affineSpace (n : ℕ) :
    Subsingleton (ChowGroup (Spec (.of (MvPolynomial (Fin (n + 1)) κ))) n) := by
  have := subsingleton_chowGroup_of_uniqueFactorizationMonoid κ
    (R := MvPolynomial (Fin (n + 1)) κ) (n := n + 1) (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      simp)
  simpa using this

/-- On the affine line $`\mathbb{A}^1_{\kappa} = \operatorname{Spec} \kappa[X]`, the principal cycle
of the coordinate {lean}`t` is the cycle of the origin $`x = (t)`: $`[0] = \operatorname{div}(t)`.
The coordinate is given as the image in the function field of the germ of {name}`X` in the local
ring at the origin. -/
theorem div_X_affineLine [DecidableEq (Spec (.of κ[X]))] {x : Spec (.of κ[X])}
    (hx : x.asIdeal = Ideal.span {X}) {t : (Spec (.of κ[X])).functionFieldˣ}
    (ht : (t : (Spec (.of κ[X])).functionField) =
      algebraMap ((Spec (.of κ[X])).presheaf.stalk x) _ (StructureSheaf.toStalk κ[X] x X)) :
    AlgebraicCycle.div t = Function.locallyFinsuppWithin.single x 1 :=
  AlgebraicCycle.div_eq_single_of_prime prime_X hx
    (ht.trans (StructureSheaf.algebraMap_functionField_toStalk x X))

/-- The Chow group $`\operatorname{CH}_0(\mathbb{A}^1_{\kappa})` of zero-cycles on the affine line
vanishes: every closed point is the zero locus of a prime polynomial $`p`, and its cycle is
$`\operatorname{div}(p)`. -/
theorem subsingleton_chowGroup_zero_affineLine :
    Subsingleton (ChowGroup (Spec (.of κ[X])) 0) := by
  have := subsingleton_chowGroup_of_uniqueFactorizationMonoid κ (R := κ[X]) (n := 1) (by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    norm_num)
  simpa using this

/-- The Chow group $`\operatorname{CH}_0(\mathbb{G}_m)` of zero-cycles on
$`\mathbb{G}_m = \operatorname{Spec} \kappa[X][X^{-1}]` vanishes: the restriction
$`\operatorname{CH}_0(\mathbb{A}^1_{\kappa}) \to \operatorname{CH}_0(\mathbb{G}_m) \to 0` along the
open immersion of the complement of the origin is surjective, and
$`\operatorname{CH}_0(\mathbb{A}^1_{\kappa}) = 0`. -/
theorem subsingleton_chowGroup_zero_multiplicativeGroup :
    Subsingleton (ChowGroup (Spec (.of (Localization.Away (X : κ[X])))) 0) := by
  let _ : (Spec (.of κ[X])).Over (Spec (.of κ)) := ⟨Spec.algebraMap κ κ[X]⟩
  have : LocallyOfFiniteType (Spec (.of κ[X]) ↘ Spec (.of κ)) :=
    LocallyOfFiniteType.Spec_algebraMap
  -- the open immersion `𝔾_m ⟶ 𝔸¹_κ` of the complement of the origin
  let j := Spec.map (CommRingCat.ofHom (algebraMap κ[X] (Localization.Away (X : κ[X]))))
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (X : κ[X])
  have := subsingleton_chowGroup_zero_affineLine κ
  exact (ChowGroup.restrict_surjective κ j (n := 0)).subsingleton

end TauCeti.AlgebraicGeometry.Chow
