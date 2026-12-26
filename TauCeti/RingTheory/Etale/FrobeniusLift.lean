/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.Etale.Basic

import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.DeltaRing.RankOne
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.Unramified.AdicCompletion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius of the completion of an étale algebra

Let $`p` be a prime and $`A` a ring with a Frobenius lift $`\psi`: a ring endomorphism with
$`\psi a \equiv a^p` modulo $`p` for every $`a`, such as the identity of $`\mathbb{Z}`. Let $`R` be
a formally étale $`A`-algebra and $`\hat{R}` its $`p`-adic completion. Then $`\psi` extends to
exactly one Frobenius lift of $`\hat{R}`, the _completed étale Frobenius_
({forward}`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`).

The completion is necessary. For $`A = \mathbb{Z}[t]`, $`\psi t = t^p` and $`R = A[1 / (1 - t)]`,
the extension sends $`1 / (1 - t)` to $`1 / (1 - t^p)`, which lies in $`\hat{R}` but not in $`R`.
The map $`x \mapsto x^p` itself is not the Frobenius: it is additive only modulo $`p`.

Formal smoothness of $`R` suffices for the existence of an extension
({forward}`TauCeti.DeltaRing.IsFrobeniusLift.exists_adicCompletion`), but not for its uniqueness: on
$`\mathbb{Z}[t]`, both $`t \mapsto t^p` and $`t \mapsto t^p + p` define Frobenius lifts extending
the identity of $`\mathbb{Z}`.

The completed étale Frobenius is natural: a ring homomorphism from $`\hat{R}` to a $`p`-adically
separated ring with a Frobenius lift intertwines the two Frobenius maps as soon as it does so on
$`A` ({forward}`TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius`).

## Main definitions

* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`: the Frobenius lift of the
  $`p`-adic completion of a formally étale $`A`-algebra which extends a given Frobenius lift of
  $`A`.

## Main results

* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.exists_adicCompletion`: a Frobenius lift of $`A`
  extends to a Frobenius lift of the $`p`-adic completion of a formally smooth $`A`-algebra.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.semiconj_of_formallyUnramified`: naturality of
  Frobenius lifts on formally unramified algebras.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.isFrobeniusLift_completedEtaleFrobenius`,
  {forward}`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap`,
  {forward}`TauCeti.DeltaRing.IsFrobeniusLift.eq_completedEtaleFrobenius`: the completed étale
  Frobenius is the unique Frobenius lift extending the one of $`A`.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius`,
  {forward}`TauCeti.DeltaRing.IsFrobeniusLift.semiconj_completedEtaleFrobenius_of_semiconj`:
  naturality, for maps to a ring with a Frobenius lift and for maps of pairs $`(A, R) \to (A', R')`.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.eq_completedEtaleFrobenius_pow`: the $`n`-th iterate
  is the unique endomorphism which extends $`\psi^n` and lifts the $`p^n`-th power map.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap_of_isFrobeniusLift`:
  if $`R` itself has a Frobenius lift extending that of $`A`, the completed étale Frobenius extends
  it.
* {forward}`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius_algebraMap_of_pow_eq_one`: it
  sends a root of unity $`\zeta` of $`R` of order prime to $`p` to $`\zeta^p`.

## References

* F. Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782, §2.7.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, _The Habiro ring of a number field_,
  arXiv:2412.04241, §5.2, for $`A = \mathbb{Z}`.
* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Lemma 2.18, for the corresponding statement on $`\delta`-structures.
-/

public section

open Function Ideal

namespace TauCeti.DeltaRing

variable {p : ℕ} {A R S : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing S] {ψ : A →+* A}

namespace IsFrobeniusLift

/-- A Frobenius lift {lean}`ψ` of {lean}`A` extends to a Frobenius lift of the {lean}`p`-adic
completion of every formally smooth {lean}`A`-algebra {lean}`R`. -/
theorem exists_adicCompletion [hp : Fact p.Prime] [Algebra.FormallySmooth A R]
    (hψ : IsFrobeniusLift p ψ) :
    ∃ φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R,
      φ.comp (algebraMap A _) = (algebraMap A _).comp ψ ∧ IsFrobeniusLift p φ := by
  set T := AdicCompletion (span {(p : R)}) R
  have hp0 : (p : T ⧸ span {(p : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  -- On `A`, the `p`-th power map modulo `p` is the reduction of `ψ`.
  have hψT (a : A) : Ideal.Quotient.mk (span {(p : T)}) (algebraMap A T a) ^ p =
      Ideal.Quotient.mk _ (algebraMap A T (ψ a)) := by
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, mem_span_singleton]
    simpa using map_dvd (algebraMap A T) (hψ.dvd_sub_pow a)
  -- Lift the `p`-th power map `R → R̂ ⧸ p`.
  obtain ⟨φ, hφA, hφ⟩ := Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift
    (J := span {(p : R)}) (s := (algebraMap A T).comp ψ)
    (g := (powRingHom _ p hp0).comp ((Ideal.Quotient.mk (span {(p : T)})).comp (algebraMap R T)))
    (RingHom.ext fun a ↦ by
      simpa only [RingHom.comp_apply, powRingHom_apply, ← IsScalarTower.algebraMap_apply]
        using hψT a)
    (by simp [hp0])
  refine ⟨φ, hφA, isFrobeniusLift_adicCompletion_iff.mpr fun x ↦ ?_⟩
  have hx := hφ x
  simp only [RingHom.comp_apply, powRingHom_apply, ← map_pow] at hx
  exact mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)

/-- *Naturality of Frobenius lifts on formally unramified algebras.* Let {lean}`τ` be a Frobenius
lift of a formally unramified {lean}`A`-algebra {lean}`R` and {lean}`σ` a Frobenius lift of a
{lean}`p`-adically separated ring {lean}`S`. A ring homomorphism {lean}`g : R →+* S` with
$`g \circ \tau = \sigma \circ g` on {lean}`A` satisfies $`g \circ \tau = \sigma \circ g`. -/
theorem semiconj_of_formallyUnramified [Algebra.FormallyUnramified A R]
    [IsHausdorff (span {(p : S)}) S] {τ : R →+* R} (hτ : IsFrobeniusLift p τ) {σ : S →+* S}
    (hσ : IsFrobeniusLift p σ) {g : R →+* S}
    (hg : ∀ a : A, g (τ (algebraMap A R a)) = σ (g (algebraMap A R a))) : Semiconj g τ σ := by
  have key : g.comp τ = σ.comp g :=
    Algebra.FormallyUnramified.ringHom_ext (K := span {(p : S)}) (RingHom.ext hg) fun x ↦
      Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (hτ.natCast_dvd_map_sub_map hσ g x))
  exact fun x ↦ congr($key x)

variable [hp : Fact p.Prime] [Algebra.FormallyEtale A R] (hψ : IsFrobeniusLift p ψ)

variable (R) in
/-- The *completed étale Frobenius*: the unique Frobenius lift of the {lean}`p`-adic completion of a
formally étale {lean}`A`-algebra {lean}`R` which extends the Frobenius lift {lean}`ψ` of {lean}`A`.
-/
noncomputable def completedEtaleFrobenius :
    AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R :=
  (hψ.exists_adicCompletion (R := R)).choose

variable (R) in
/-- The completed étale Frobenius is a Frobenius lift. -/
theorem isFrobeniusLift_completedEtaleFrobenius :
    IsFrobeniusLift p (hψ.completedEtaleFrobenius R) :=
  (hψ.exists_adicCompletion (R := R)).choose_spec.2

variable (R) in
/-- The completed étale Frobenius extends the Frobenius lift {lean}`ψ` of {lean}`A`. -/
theorem completedEtaleFrobenius_comp_algebraMap :
    (hψ.completedEtaleFrobenius R).comp (algebraMap A _) = (algebraMap A _).comp ψ :=
  (hψ.exists_adicCompletion (R := R)).choose_spec.1

/-- The completed étale Frobenius extends the Frobenius lift {lean}`ψ` of {lean}`A`, on elements. -/
@[simp]
theorem completedEtaleFrobenius_algebraMap (a : A) :
    hψ.completedEtaleFrobenius R (algebraMap A _ a) = algebraMap A _ (ψ a) :=
  congr($(hψ.completedEtaleFrobenius_comp_algebraMap R) a)

/-- The completed étale Frobenius is {lean}`ψ`-semilinear. -/
theorem completedEtaleFrobenius_smul (a : A) (x : AdicCompletion (span {(p : R)}) R) :
    hψ.completedEtaleFrobenius R (a • x) = ψ a • hψ.completedEtaleFrobenius R x := by
  simp only [Algebra.smul_def, map_mul, completedEtaleFrobenius_algebraMap]

/-- *Naturality of the completed étale Frobenius.* Let {lean}`σ` be a Frobenius lift of a
{lean}`p`-adically separated ring {lean}`S`. If the restriction to {lean}`A` of a ring homomorphism
{lean}`g` from the {lean}`p`-adic completion of {lean}`R` to {lean}`S` intertwines {lean}`ψ` with
{lean}`σ`, then {lean}`g` intertwines the completed étale Frobenius with {lean}`σ`. -/
theorem semiconj_completedEtaleFrobenius [IsHausdorff (span {(p : S)}) S] {σ : S →+* S}
    (hσ : IsFrobeniusLift p σ) {g : AdicCompletion (span {(p : R)}) R →+* S}
    (hg : Semiconj (g.comp (algebraMap A _)) ψ σ) :
    Semiconj g (hψ.completedEtaleFrobenius R) σ := by
  have key : g.comp (hψ.completedEtaleFrobenius R) = σ.comp g :=
    Algebra.FormallyUnramified.adicCompletion_ringHom_ext (R := A) (K := span {(p : S)})
      (Submodule.fg_span_singleton _) (by simp) (RingHom.ext fun a ↦ by simpa using hg a) fun x ↦
        Ideal.Quotient.eq.mpr <| mem_span_singleton.mpr <|
          (hψ.isFrobeniusLift_completedEtaleFrobenius R).natCast_dvd_map_sub_map hσ g _
  exact fun x ↦ congr($key x)

/-- *Naturality of the completed étale Frobenius in pairs.* Let {lean}`f : A →+* A'` intertwine the
Frobenius lifts {lean}`ψ` and {lean}`ψ'`, and let {lean}`R'` be a formally étale {lean}`A'`-algebra.
Every ring homomorphism {lean}`g` between the {lean}`p`-adic completions of {lean}`R` and {lean}`R'`
which restricts to {lean}`f` intertwines their completed étale Frobenius maps. This applies to the
map induced by a ring homomorphism {lean}`R →+* R'` which restricts to {lean}`f`. -/
theorem semiconj_completedEtaleFrobenius_of_semiconj {A' R' : Type*} [CommRing A'] [CommRing R']
    [Algebra A' R'] [Algebra.FormallyEtale A' R'] {ψ' : A' →+* A'} (hψ' : IsFrobeniusLift p ψ')
    {f : A →+* A'} (hf : Semiconj f ψ ψ')
    {g : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R')}) R'}
    (hg : g.comp (algebraMap A _) = (algebraMap A' _).comp f) :
    Semiconj g (hψ.completedEtaleFrobenius R) (hψ'.completedEtaleFrobenius R') := by
  refine hψ.semiconj_completedEtaleFrobenius (hψ'.isFrobeniusLift_completedEtaleFrobenius R') ?_
  rw [hg]
  intro a
  simp [hf a]

/-- *Uniqueness of the completed étale Frobenius.* Every Frobenius lift of the {lean}`p`-adic
completion of {lean}`R` which extends {lean}`ψ` is the completed étale Frobenius. -/
theorem eq_completedEtaleFrobenius
    {φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R}
    (hφA : φ.comp (algebraMap A _) = (algebraMap A _).comp ψ) (hφ : IsFrobeniusLift p φ) :
    φ = hψ.completedEtaleFrobenius R :=
  RingHom.ext fun x ↦ (hψ.semiconj_completedEtaleFrobenius hφ (g := RingHom.id _)
    (fun a ↦ congr($hφA a).symm) x).symm

/-- The iterates of the completed étale Frobenius extend the iterates of {lean}`ψ`. -/
@[simp]
theorem completedEtaleFrobenius_iterate_algebraMap (n : ℕ) (a : A) :
    (hψ.completedEtaleFrobenius R)^[n] (algebraMap A _ a) = algebraMap A _ (ψ^[n] a) := by
  have h : Semiconj (algebraMap A (AdicCompletion (span {(p : R)}) R)) ψ
      (hψ.completedEtaleFrobenius R) := fun a ↦ (hψ.completedEtaleFrobenius_algebraMap a).symm
  exact (h.iterate_right n a).symm

/-- *Uniqueness of the iterates of the completed étale Frobenius.* A ring endomorphism of the
{lean}`p`-adic completion of {lean}`R` which extends $`\psi^n` and lifts the $`p^n`-th power map
modulo {lean}`p` on {lean}`R` is the {lean}`n`-th iterate of the completed étale Frobenius. -/
theorem eq_completedEtaleFrobenius_pow (n : ℕ)
    {χ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R}
    (hχA : χ.comp (algebraMap A _) = (algebraMap A _).comp (ψ ^ n))
    (hχ : ∀ x : R, (p : AdicCompletion (span {(p : R)}) R) ∣
      χ (algebraMap R _ x) - algebraMap R _ x ^ p ^ n) :
    χ = hψ.completedEtaleFrobenius R ^ n := by
  refine Algebra.FormallyUnramified.adicCompletion_ringHom_ext (R := A)
    (K := span {(p : AdicCompletion (span {(p : R)}) R)}) (Submodule.fg_span_singleton _) (by simp)
    (RingHom.ext fun a ↦ ?_) fun x ↦ ?_
  · simpa using congr($hχA a)
  · rw [(hψ.isFrobeniusLift_completedEtaleFrobenius R).mk_pow_apply, ← map_pow, Ideal.Quotient.eq,
      mem_span_singleton]
    exact hχ x

/-- If {lean}`R` has a Frobenius lift {lean}`σ` extending {lean}`ψ`, then the completed étale
Frobenius extends {lean}`σ`. For $`R = A` this is {name}`completedEtaleFrobenius_algebraMap`. -/
theorem completedEtaleFrobenius_algebraMap_of_isFrobeniusLift {σ : R →+* R}
    (hσ : IsFrobeniusLift p σ) (hσA : σ.comp (algebraMap A R) = (algebraMap A R).comp ψ) (x : R) :
    hψ.completedEtaleFrobenius R (algebraMap R _ x) = algebraMap R _ (σ x) := by
  refine (hσ.semiconj_of_formallyUnramified (A := A)
    (hψ.isFrobeniusLift_completedEtaleFrobenius R) (g := algebraMap R _) (fun a ↦ ?_) x).symm
  rw [← IsScalarTower.algebraMap_apply, completedEtaleFrobenius_algebraMap,
    IsScalarTower.algebraMap_apply A R]
  exact congr(algebraMap R _ ($hσA a))

/-- The completed étale Frobenius sends a root of unity {lean}`ζ` of {lean}`R` of order prime to
{lean}`p` to $`\zeta^p`. -/
theorem completedEtaleFrobenius_algebraMap_of_pow_eq_one {n : ℕ} (hn : n.Coprime p) {ζ : R}
    (hζ : ζ ^ n = 1) :
    hψ.completedEtaleFrobenius R (algebraMap R _ ζ) = algebraMap R _ (ζ ^ p) := by
  rw [map_pow]
  exact (hψ.isFrobeniusLift_completedEtaleFrobenius R).apply_eq_pow_of_pow_eq_one hn
    (by rw [← map_pow, hζ, map_one])

end IsFrobeniusLift

end TauCeti.DeltaRing
