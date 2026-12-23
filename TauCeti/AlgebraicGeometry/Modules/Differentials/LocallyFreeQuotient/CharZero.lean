/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Basic
public import TauCeti.Topology.PureDimension
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Kaehler.DifferentialCriterion
import TauCeti.RingTheory.Support.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential smoothness criterion in characteristic zero

Let $`k` be a field of characteristic zero and $`X` a reduced scheme, locally of finite type and
pure of dimension $`d` over $`k`. Then $`X` is smooth over $`k` if and only if its sheaf of
differentials $`\Omega_{X/k}` admits a locally free quotient of rank $`d`. With the triviality
criterion for the Nash blowup, this is Nobile's theorem that the Nash blowup of $`X` is an
isomorphism exactly when $`X` is smooth.

The forward implication holds over every field: a smooth $`X` pure of dimension $`d` is smooth of
relative dimension $`d`, and the identity of $`\Omega_{X/k}` is a quotient as required.

For the backward implication it suffices, over the perfect field $`k`, that the local ring
$`R = \mathcal{O}_{X,x}` at every closed point $`x` is regular. The given quotient has a stalk at
$`x`, a surjection $`q \colon \Omega_{R/k} \to R^d`, and the local algebra of Nobile's proof
({name}`TauCeti.KaehlerDifferential.isRegularLocalRing_of_surjective_of_charZero`) makes $`R`
regular once four inputs are known:

* the kernel of $`q` vanishes at the minimal primes of $`R`
  ({forward}`TauCeti.AlgebraicGeometry.notMem_support_ker_of_mem_minimalPrimes_stalk`). A minimal
  prime of $`R` is the prime of a generization $`\eta` of $`x` with no proper generization, the
  generic point of an irreducible component. As $`X` is reduced and $`k` perfect, the smooth locus
  is dense, so it contains $`\eta` (only this density is used), and
  $`\Omega_{\mathcal{O}_{X,\eta}/k}` is free of rank $`d`. Since $`\mathcal{O}_{X,\eta}` is the
  localization of $`R` at that prime, $`q` localizes to a surjection between free modules of rank
  $`d`, which is injective;
* a prime of $`R` whose residue field has transcendence degree at least $`d` is minimal, and
  $`\dim R = d`, both from the pure dimension of $`X`;
* the residue field $`\kappa(x)` is formally étale over $`k`: it is algebraic over $`k` because $`x`
  is closed, hence separable as $`k` is perfect.

Reducedness is needed: $`\operatorname{Spec} \mathbb{Q}[\varepsilon]/(\varepsilon^2)` is pure of
dimension $`0` with the zero quotient of rank $`0`, but is not smooth. Characteristic zero is
needed: over $`\mathbb{F}_2` the cusp $`y^2 = x^3` has a locally free quotient of rank one of its
differentials but is not smooth.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.notMem_support_ker_of_mem_minimalPrimes_stalk`: on a scheme
  pure of dimension $`d` over a field with dense smooth locus, a surjection
  $`\Omega_{\mathcal{O}_{X,x}/k} \to \mathcal{O}_{X,x}^d` has kernel vanishing at every minimal
  prime of $`\mathcal{O}_{X,x}`.
* {forward}`TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.smooth_of_charZero`: in
  characteristic zero, a reduced scheme pure of dimension $`d` whose differentials have a locally
  free quotient of rank $`d` is smooth.
* {forward}`TauCeti.AlgebraicGeometry.smooth_iff_hasLocallyFreeQuotientOfDifferentials_of_charZero`:
  the differential smoothness criterion in characteristic zero.

## References

* A. Nobile, _Notes on Nash modification_, arXiv:2404.09102, Section 2, Proposition 2.3.
* A. Nobile, _Some properties of the Nash blowing-up_, Pacific J. Math. 60 (1975), Theorem 2.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- *A free quotient of the differentials is an isomorphism at the minimal primes.* Let {lean}`X` be
a scheme, locally of finite type and pure of dimension {lean}`d` over a field {lean}`k`, whose
smooth locus is dense (for instance {lean}`X` reduced and {lean}`k` perfect), and let
$`q \colon \Omega_{\mathcal{O}_{X,x}/k} \to \mathcal{O}_{X,x}^d` be surjective. Then the kernel of
{lean}`q` vanishes at every minimal prime of $`\mathcal{O}_{X,x}`. -/
theorem notMem_support_ker_of_mem_minimalPrimes_stalk (h : IsPureDimensional d X)
    (hsm : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) {x : X}
    {q : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x] (Fin d → X.presheaf.stalk x)}
    (hq : Function.Surjective q) {p : PrimeSpectrum (X.presheaf.stalk x)}
    (hp : p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)) :
    p ∉ Module.support (X.presheaf.stalk x) (LinearMap.ker q) := by
  obtain ⟨P, hP⟩ := p
  obtain ⟨η, -, hηsm, hηx, rfl⟩ :=
    exists_genericPoint_specializes_of_mem_minimalPrimes_stalk h hsm P hp
  obtain ⟨e⟩ := nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hηsm
  -- The stalk at `η` is the localization of the stalk at `x` at the prime `P`.
  let := (X.presheaf.stalkSpecializes hηx).hom.toAlgebra
  have := Scheme.isLocalization_stalkSpecializes hηx
  have : IsScalarTower k (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    .of_algebraMap_eq fun c ↦ (Scheme.stalkSpecializes_algebraMap k hηx c).symm
  exact Module.notMem_support_ker_of_isLocalizedModule (X.presheaf.stalk η)
    (KaehlerDifferential.map k k (X.presheaf.stalk x) (X.presheaf.stalk η))
    (.pi fun i ↦ Algebra.linearMap (X.presheaf.stalk x) (X.presheaf.stalk η) ∘ₗ .proj i) hq e

/-- *A free quotient of the differentials forces smoothness* in characteristic zero. Let {lean}`X`
be a reduced scheme, locally of finite type and pure of dimension {lean}`d` over a field {lean}`k`
of characteristic zero. If $`\Omega_{X/k}` admits a locally free quotient of rank {lean}`d`, then
{lean}`X` is smooth over {lean}`k`. -/
theorem HasLocallyFreeQuotientOfDifferentials.smooth_of_charZero [CharZero k] [IsReduced X]
    (h : IsPureDimensional d X) (hq : HasLocallyFreeQuotientOfDifferentials k X d) :
    Smooth (X ↘ Spec (.of k)) := by
  refine (X ↘ Spec (.of k)).smooth_iff_isRegularLocalRing_closedPoints.mpr fun x hx ↦ ?_
  obtain ⟨q, hsurj⟩ := hq.exists_surjective_stalk x
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing k (X.presheaf.stalk x)
  -- `κ(x)` is algebraic over `k` as `x` is closed, hence formally étale as `k` is perfect. Here
  -- `X.residueField x` is by definition the bundled `ResidueField (X.presheaf.stalk x)`, and its
  -- `k`-algebra structure is the one through the stalk, so the two types agree by unfolding.
  have : Algebra.IsAlgebraic k (ResidueField (X.presheaf.stalk x)) :=
    isAlgebraic_residueField_of_isClosed k hx
  have : Algebra.FormallyEtale k (ResidueField (X.presheaf.stalk x)) := .of_isSeparable k _
  refine KaehlerDifferential.isRegularLocalRing_of_surjective_of_charZero q hsurj
    (fun p hp ↦ notMem_support_ker_of_mem_minimalPrimes_stalk h
      (X ↘ Spec (.of k)).dense_smoothLocus_of_perfectField hsurj hp)
    (fun P _ hP ↦ mem_minimalPrimes_stalk_of_le_trdeg k h x P (by simpa using hP)) ?_
  rw [ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed k h hx, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable (k X d) in
/-- *The differential smoothness criterion in characteristic zero.* A reduced scheme {lean}`X`,
locally of finite type and pure of dimension {lean}`d` over a field {lean}`k` of characteristic
zero, is smooth over {lean}`k` if and only if $`\Omega_{X/k}` admits a locally free quotient of rank
{lean}`d`. With the triviality criterion for the Nash blowup, this is Nobile's theorem that the Nash
blowup of {lean}`X` is an isomorphism exactly when {lean}`X` is smooth. -/
theorem smooth_iff_hasLocallyFreeQuotientOfDifferentials_of_charZero [CharZero k] [IsReduced X]
    (h : IsPureDimensional d X) :
    Smooth (X ↘ Spec (.of k)) ↔ HasLocallyFreeQuotientOfDifferentials k X d :=
  ⟨fun _ ↦ hasLocallyFreeQuotientOfDifferentials_of_smooth k X d h,
    fun hq ↦ hq.smooth_of_charZero h⟩

end TauCeti.AlgebraicGeometry
