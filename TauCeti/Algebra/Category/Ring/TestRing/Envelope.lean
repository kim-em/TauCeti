/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.RingTheory.TestRing.SolutionClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Functorial test-ring envelopes for small families of commutative rings

Given a family {forward_lean}`R : J → CommRingCat.{u}` of commutative rings indexed by
{forward_lean}`J : Type u`, this file constructs an explicit functor
{forward_lean}`TauCeti.TestRingCat.envelopeFunctor R` from {forward_lean}`CommRingCat.{u}` to
{forward_lean (ns := TauCeti.TestRingCat.EnvelopeQuotient)}`TestRingCat.{u}` together with a natural
transformation {forward_lean}`TauCeti.TestRingCat.envelopeUnit R` from
{forward_lean (ns := CategoryTheory)}`𝟭 CommRingCat.{u}` to
$`\operatorname{envelopeFunctor}(R) \ggg \iota_{\operatorname{isTestRing}}` such that every ring
homomorphism from any $`R(o)` to a test ring $`A` (in an arbitrary universe $`v`) factors through
{forward_lean (ns := TauCeti.TestRingCat.EnvelopeQuotient)}`(envelopeUnit R).app (R o)`.

The construction combines {name}`TauCeti.TestRing.exists_isSolutionClosed` with stability of test
rings under products ({name}`TauCeti.IsTestRing.pi`): every homomorphism $`\varphi : R(o) \to A` to
a test ring extends to a ring homomorphism
$`g : \operatorname{MvPolynomial}(\operatorname{SolutionName}(R(o)), R(o)) \to A` whose quotient by
{name}`RingHom.ker` of $`g` is a $`u`-small test ring embedding into $`A`. Taking the product over
all homomorphisms from $`S` into this $`u`-small family of test-ring quotients yields
{forward_lean (ns := TauCeti.TestRingCat.EnvelopeQuotient)}`envelopeFunctor R`.

## Main definitions and results

* {forward}`TauCeti.TestRingCat.EnvelopeQuotient`,
  {forward (full := TauCeti.TestRingCat.EnvelopeIndex)}`EnvelopeIndex`: the $`u`-small family of
  test-ring quotients of $`\operatorname{MvPolynomial}(\operatorname{SolutionName}(R(o)), R(o))` and
  pairs $`(q, f)` with $`f` a ring homomorphism from $`S` to
  {forward}`TauCeti.TestRingCat.EnvelopeQuotient.Ring` of $`q`.
* {forward}`TauCeti.TestRingCat.envelopeFunctor`: the functor
  $`\operatorname{CommRingCat}_u \to \operatorname{TestRingCat}_u` sending $`S` to the product of
  {forward_lean (ns := TauCeti.TestRingCat)}`(x : EnvelopeIndex R S).fst.Ring` over
  {forward_lean (ns := TauCeti.TestRingCat)}`x : EnvelopeIndex R S`.
* {forward}`TauCeti.TestRingCat.envelopeUnit`: the natural transformation
  $`\mathbb{1}_{\operatorname{CommRingCat}_u} \longrightarrow \operatorname{envelopeFunctor}(R) \ggg \iota_{\operatorname{isTestRing}}`.
* {forward}`TauCeti.TestRingCat.exists_ringHom_comp_envelopeUnit`: every ring homomorphism
  $`\varphi : R(o) \to A` into a test ring {forward_lean}`A : Type v` (in any universe $`v`) factors
  through {forward_lean (ns := TauCeti.TestRingCat.EnvelopeQuotient)}`(envelopeUnit R).app (R o)`.
* {forward}`TauCeti.TestRingCat.exists_ringHom_comp_envelopeUnit_of_comp`: any homomorphism
  $`S \to A` into a test ring factoring through some $`R(o)` also factors through
  {forward_lean (ns := TauCeti.TestRingCat.EnvelopeQuotient)}`(envelopeUnit R).app S`.
* {forward}`TauCeti.TestRingCat.exists_hom_comp_envelopeUnit`,
  {forward}`TauCeti.TestRingCat.exists_natTrans_testRing_and_factors`: categorical forms in
  {forward_lean}`TauCeti.TestRingCat.{u}`.

## References

* grh-lean, https://github.com/lsernau/grh-lean (commit cf8d57980d503952316f62ee86a46790e7d60e8c,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/Cohomology/Etale/FilteredLimits.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/Cohomology/Etale/FilteredLimits.lean)
  (declaration the source's envelope factorization theorem
  New.Variety.Envelope.exists\_natTrans\_isTest\_and\_factors). Exposed here as an explicit functor
  into {forward_lean}`TauCeti.TestRingCat.{u}` in arbitrary universe $`u`, with factorization proved
  for target test rings in any universe $`v`.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti.TestRingCat

variable {J : Type u}

/-- The $`u`-small family of quotients of
$`\operatorname{MvPolynomial}(\operatorname{SolutionName}(R(o)), R(o))` ($`o : J`) that are test
rings. -/
abbrev EnvelopeQuotient (R : J → CommRingCat.{u}) : Type u :=
  {q : Σ o : J, Ideal (MvPolynomial (TestRing.SolutionName (R o)) (R o)) //
    IsTestRing (MvPolynomial (TestRing.SolutionName (R q.fst)) (R q.fst) ⧸ q.snd)}

/-- The underlying quotient ring of an element of {lean}`EnvelopeQuotient R`. -/
abbrev EnvelopeQuotient.Ring {R : J → CommRingCat.{u}} (q : EnvelopeQuotient R) : Type u :=
  MvPolynomial (TestRing.SolutionName (R q.val.fst)) (R q.val.fst) ⧸ q.val.snd

instance {R : J → CommRingCat.{u}} (q : EnvelopeQuotient R) : IsTestRing q.Ring :=
  q.property

/-- Index type for the test-ring envelope of {lean}`S` relative to the family {lean}`R`: all pairs
consisting of a quotient {forward_lean}`q : EnvelopeQuotient R` and a ring homomorphism from $`S` to
{name (full := TauCeti.TestRingCat.EnvelopeQuotient.Ring)}`EnvelopeQuotient.Ring` of $`q`. -/
abbrev EnvelopeIndex (R : J → CommRingCat.{u}) (S : CommRingCat.{u}) : Type u :=
  Σ q : EnvelopeQuotient R, S →+* q.Ring

/-- The functorial test-ring envelope {lean}`CommRingCat.{u} ⥤ TestRingCat.{u}` associated to a
family {lean}`R : J → CommRingCat.{u}`, sending a commutative ring $`S` to the product of
{forward_lean}`(q : EnvelopeQuotient R).Ring` over all homomorphisms from $`S` to
{name (full := TauCeti.TestRingCat.EnvelopeQuotient.Ring)}`EnvelopeQuotient.Ring` of $`q` with
{forward_lean}`q : EnvelopeQuotient R`. -/
@[expose] noncomputable def envelopeFunctor (R : J → CommRingCat.{u}) :
    CommRingCat.{u} ⥤ TestRingCat.{u} where
  obj S := ⟨CommRingCat.of ((x : EnvelopeIndex R S) → x.fst.Ring),
    (CommRingCat.isTestRing_iff _).mpr <|
      IsTestRing.pi (R := fun x : EnvelopeIndex R S ↦ x.fst.Ring)⟩
  map f := ObjectProperty.homMk <|
    CommRingCat.ofHom <| RingHom.pi fun x ↦
      Pi.evalRingHom (fun y : EnvelopeIndex R _ ↦ y.fst.Ring) ⟨x.fst, x.snd.comp f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of {lean}`(envelopeFunctor R).map f` at a coordinate {lean}`x : EnvelopeIndex R T`.
-/
@[simp]
theorem envelopeFunctor_map_apply (R : J → CommRingCat.{u}) {S T : CommRingCat.{u}}
    (f : S ⟶ T) (u : ((envelopeFunctor R).obj S).obj) (x : EnvelopeIndex R T) :
    ((envelopeFunctor R).map f).hom u x = u ⟨x.fst, x.snd.comp f.hom⟩ :=
  rfl

/-- The canonical natural transformation from the identity functor on {lean}`CommRingCat.{u}` to the
test-ring envelope {lean}`envelopeFunctor R`, evaluating each coordinate homomorphism. -/
noncomputable def envelopeUnit (R : J → CommRingCat.{u}) :
    𝟭 CommRingCat.{u} ⟶ envelopeFunctor R ⋙ CommRingCat.isTestRing.ι where
  app S := CommRingCat.ofHom <| RingHom.pi fun x : EnvelopeIndex R S ↦ x.snd
  naturality _ _ _ := rfl

/-- Evaluation of {lean}`(envelopeUnit R).app S` at a coordinate {lean}`x : EnvelopeIndex R S`. -/
@[simp]
theorem envelopeUnit_app_apply (R : J → CommRingCat.{u}) (S : CommRingCat.{u}) (s : S)
    (x : EnvelopeIndex R S) :
    dsimp% only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj]
      (envelopeUnit R).app S s x = x.snd s :=
  (rfl)

/-- Every ring homomorphism {lean}`φ : R o →+* A` from a member of the family {lean}`R` to a test
ring {lean}`A` (in an arbitrary universe $`v`) factors through {lean}`(envelopeUnit R).app (R o)`.
-/
theorem exists_ringHom_comp_envelopeUnit (R : J → CommRingCat.{u}) (o : J)
    {A : Type v} [CommRing A] [IsTestRing A] (φ : R o →+* A) :
    ∃ ψ : ((envelopeFunctor R).obj (R o)).obj →+* A,
      ψ.comp ((envelopeUnit R).app (R o)).hom = φ := by
  obtain ⟨g, hg_comp, hg_closed⟩ := TestRing.exists_isSolutionClosed φ
  let q : EnvelopeQuotient R := ⟨⟨o, RingHom.ker g⟩, hg_closed.isTestRing⟩
  let f : R o →+* q.Ring := (Ideal.Quotient.mk (RingHom.ker g)).comp MvPolynomial.C
  refine ⟨g.kerLift.comp (Pi.evalRingHom (fun x : EnvelopeIndex R (R o) ↦ x.fst.Ring) ⟨q, f⟩), ?_⟩
  ext r
  calc
    (g.kerLift.comp (Pi.evalRingHom (fun x : EnvelopeIndex R (R o) ↦ x.fst.Ring) ⟨q, f⟩)).comp
        ((envelopeUnit R).app (R o)).hom r
      = g.kerLift ((envelopeUnit R).app (R o) r ⟨q, f⟩) := rfl
    _ = g.kerLift (f r) := congrArg g.kerLift (envelopeUnit_app_apply R (R o) r ⟨q, f⟩)
    _ = g (MvPolynomial.C r) := RingHom.kerLift_mk g (MvPolynomial.C r)
    _ = φ r := RingHom.congr_fun hg_comp r

/-- If a ring homomorphism {lean}`φ : S →+* A` into a test ring {lean}`A` factors through some
member {lean}`R o` of the family {lean}`R`, then {lean}`φ` also factors through
{lean}`(envelopeUnit R).app S`. -/
theorem exists_ringHom_comp_envelopeUnit_of_comp (R : J → CommRingCat.{u}) {S : CommRingCat.{u}}
    (o : J) {A : Type v} [CommRing A] [IsTestRing A] (f : S ⟶ R o) (φ : R o →+* A) :
    ∃ ψ : ((envelopeFunctor R).obj S).obj →+* A,
      ψ.comp ((envelopeUnit R).app S).hom = φ.comp f.hom := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_envelopeUnit R o φ
  refine ⟨ψ.comp ((envelopeFunctor R).map f).hom.hom, ?_⟩
  have hnat : ((envelopeFunctor R).map f).hom.hom.comp ((envelopeUnit R).app S).hom =
      ((envelopeUnit R).app (R o)).hom.comp f.hom :=
    congrArg CommRingCat.Hom.hom ((envelopeUnit R).naturality f).symm
  rw [RingHom.comp_assoc, hnat, ← RingHom.comp_assoc, hψ]

/-- Every morphism {lean}`φ : R o ⟶ A.obj` in {lean}`CommRingCat.{u}` to a test ring
{lean}`A : TestRingCat.{u}` factors through {lean}`(envelopeUnit R).app (R o)`. -/
theorem exists_hom_comp_envelopeUnit (R : J → CommRingCat.{u}) (o : J)
    (A : TestRingCat.{u}) (φ : R o ⟶ A.obj) :
    ∃ ψ : (envelopeFunctor R).obj (R o) ⟶ A,
      (envelopeUnit R).app (R o) ≫ ψ.hom = φ := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_envelopeUnit R o φ.hom
  exact ⟨ObjectProperty.homMk (CommRingCat.ofHom ψ), CommRingCat.hom_ext hψ⟩

/-- For any family {lean}`R : J → CommRingCat.{u}` of commutative rings, there exist a functor
{forward_lean}`E : CommRingCat.{u} ⥤ TestRingCat.{u}` and a natural transformation
{forward_lean}`θ : 𝟭 CommRingCat.{u} ⟶ E ⋙ CommRingCat.isTestRing.ι` through which every morphism
from any $`R(o)` to a test ring factors. -/
theorem exists_natTrans_testRing_and_factors (R : J → CommRingCat.{u}) :
    ∃ (E : CommRingCat.{u} ⥤ TestRingCat.{u})
      (θ : 𝟭 CommRingCat.{u} ⟶ E ⋙ CommRingCat.isTestRing.ι),
      ∀ (o : J) (A : TestRingCat.{u}) (φ : R o ⟶ A.obj),
        ∃ ψ : E.obj (R o) ⟶ A, θ.app (R o) ≫ ψ.hom = φ :=
  ⟨envelopeFunctor R, envelopeUnit R, exists_hom_comp_envelopeUnit R⟩

end TauCeti.TestRingCat
