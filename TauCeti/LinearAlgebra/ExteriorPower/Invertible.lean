/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RingTheory.PicardGroup.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The top exterior power of a finite projective module is invertible

Let $`M` be a finite flat module over a commutative ring $`R`. Exterior powers commute with base
change ({name}`exteriorPower.baseChangeEquiv`), so at a prime $`\mathfrak{p}` the rank of
$`\bigwedge_R^n M` is the binomial coefficient $`\binom{\operatorname{rank}_{\mathfrak{p}} M}{n}`.
If $`M` is moreover projective, so is every $`\bigwedge_R^n M`
({name}`exteriorPower.instProjective`), so $`\bigwedge_R^n M` vanishes when $`n` exceeds the rank of
$`M` at every prime.

If $`M` is finite projective of constant rank $`d`, its top exterior power {forward_lean}`⋀[R]^d M`,
the determinant of $`M`, is therefore an invertible module. This is the determinant used for norms
of invertible modules along finite projective algebras.

## Main results

* {forward}`exteriorPower.rankAtStalk_eq_choose`: the rank of {forward_lean}`⋀[R]^n M` at a prime.
* {forward}`exteriorPower.subsingleton_of_rankAtStalk_lt`: the exterior powers of a finite
  projective module above its rank at every prime vanish;
  {forward}`exteriorPower.subsingleton_of_finrank_lt` is the case of a domain.
* {forward}`exteriorPower.invertible_of_rankAtStalk_eq`: the top exterior power of a finite
  projective module of constant rank is invertible.
* {forward}`exteriorPower.invertible_of_invertible_of_rankAtStalk_eq`: the same holds for an
  invertible module over a finite projective algebra of constant rank.

## References

* O. Goldman, _Determinants in projective modules_, Nagoya Math. J. 18 (1961), 27–36.
-/

public section

open Module TensorProduct

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The rank of the {lean}`n`th exterior power of a finite flat module at a prime $`\mathfrak{p}` is
the binomial coefficient $`\binom{\operatorname{rank}_{\mathfrak{p}} M}{n}`. -/
theorem rankAtStalk_eq_choose [Module.Finite R M] [Module.Flat R M] (n : ℕ)
    (p : PrimeSpectrum R) :
    rankAtStalk (⋀[R]^n M) p = (rankAtStalk M p).choose n := by
  let A := Localization.AtPrime p.asIdeal
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  rw [rankAtStalk_eq_finrank_tensorProduct, rankAtStalk_eq_finrank_tensorProduct,
    (baseChangeEquiv R M A n).finrank_eq, finrank_eq]

/-- The exterior powers of a finite projective module vanish in degrees above its rank at every
prime. -/
theorem subsingleton_of_rankAtStalk_lt [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hn : ∀ p, rankAtStalk (R := R) M p < n) : Subsingleton (⋀[R]^n M) :=
  rankAtStalk_eq_zero_iff_subsingleton.mp <| funext fun p ↦ by
    rw [rankAtStalk_eq_choose, Nat.choose_eq_zero_of_lt (hn p), Pi.zero_apply]

/-- Over a domain, the exterior powers of a finite projective module above its rank vanish. -/
theorem subsingleton_of_finrank_lt [IsDomain R] [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (hn : finrank R M < n) : Subsingleton (⋀[R]^n M) :=
  subsingleton_of_rankAtStalk_lt fun p ↦ by
    rwa [rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank]

/-- The top exterior power {lean}`⋀[R]^d M` of a finite projective module {lean}`M` of constant rank
{lean}`d` is an invertible module. -/
theorem invertible_of_rankAtStalk_eq [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := R) M p = d) : Module.Invertible R (⋀[R]^d M) :=
  .of_rankAtStalk_eq_one fun p ↦ by rw [rankAtStalk_eq_choose, hd, Nat.choose_self]

/-- Let {lean}`S` be a finite projective {lean}`R`-algebra of constant rank {lean}`d`. The top
exterior power {lean}`⋀[R]^d M` of an invertible {lean}`S`-module {lean}`M`, viewed as an
{lean}`R`-module, is an invertible {lean}`R`-module. -/
theorem invertible_of_invertible_of_rankAtStalk_eq {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Projective R S] [Module S M] [IsScalarTower R S M]
    [Module.Invertible S M] {d : ℕ} (hd : ∀ p, rankAtStalk (R := R) S p = d) :
    Module.Invertible R (⋀[R]^d M) :=
  have : Module.Finite R M := .trans S M
  have : Module.Projective R M := .trans R S M
  invertible_of_rankAtStalk_eq fun p ↦ by
    rw [Module.Invertible.rankAtStalk_eq_rankAtStalk_algebra (S := S), hd]

end exteriorPower
