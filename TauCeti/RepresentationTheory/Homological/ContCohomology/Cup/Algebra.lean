/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.Topology.Algebra.MulAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplication pairing of a discrete $`G`-algebra

When a monoid $`G` acts on a discrete $`R`-algebra $`A` by $`R`-algebra endomorphisms
({name}`MulSemiringAction` of $`G` on $`A` and $`\operatorname{SMulCommClass}(G, R, A)`), algebra
multiplication {name}`LinearMap.mul` over $`R` on $`A` is jointly continuous and $`G`-equivariant,
hence defines a coefficient pairing {name}`TauCeti.TopPairing` on {name}`TauCeti.ofDiscreteModule`
applied to $`R`, $`G`, $`A` ({forward}`TauCeti.ofDiscreteModuleMulPairing`) and, when $`R` is
discrete and the $`G`-action is continuous, on {name}`TauCeti.SmoothDiscreteTopRep.of` applied to
$`R`, $`G`, $`A` ({forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing`).

No commutativity of $`A` is needed for the pairing itself; when $`A` is commutative, the pairing is
symmetric ({forward}`TauCeti.ofDiscreteModuleMulPairing_flip`,
{forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing_flip`). Over $`R = \mathbb{Z}`, both pairings
agree ({forward}`TauCeti.ofDiscreteModuleMulPairing_int`,
{forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing_int`) with
{name}`TauCeti.ofDiscreteModulePairing` at {name}`AddMonoidHom.mul`.

## Main definitions

* {forward}`TauCeti.ofDiscreteModuleMulPairing`: algebra multiplication on a discrete $`G`-algebra
  $`A` as a {name}`TauCeti.TopPairing` on $`\operatorname{ofDiscreteModule}(R, G, A)`.
* {forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing`: the same pairing on the underlying object of
  {name (full := TauCeti.SmoothDiscreteTopRep.of)}`SmoothDiscreteTopRep.of` applied to $`R`, $`G`,
  $`A` over a discrete commutative ring $`R`.

## Main results

* {forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing_eq_ofDiscreteModuleMulPairing`:
  {forward (full := TauCeti.SmoothDiscreteTopRep.ofMulPairing)}`SmoothDiscreteTopRep.ofMulPairing`
  agrees with {forward (full := TauCeti.ofDiscreteModuleMulPairing)}`ofDiscreteModuleMulPairing`
  under any ambient {name}`ContinuousSMul` (of $`R` on $`A`) instance.
* {forward}`TauCeti.ofDiscreteModuleMulPairing_flip`,
  {forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing_flip`: symmetry of the multiplication pairing
  when $`A` is commutative.
* {forward}`TauCeti.ofDiscreteModuleMulPairing_int`,
  {forward}`TauCeti.SmoothDiscreteTopRep.ofMulPairing_int`: comparison over $`\mathbb{Z}` with
  {name}`TauCeti.ofDiscreteModulePairing` at {name}`AddMonoidHom.mul`.
-/

public section

universe u v w

namespace TauCeti

section GeneralRing

variable (R : Type u) [CommRing R] [TopologicalSpace R]
  (G : Type v) [Monoid G]
  (A : Type w) [Ring A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul R A]

/-- Algebra multiplication on a discrete {lean}`G`-algebra {lean}`A` as a {name}`TauCeti.TopPairing`
on {lean}`ofDiscreteModule R G A`. For $`R = \mathbb{Z}`, continuity of scalar multiplication holds
automatically for every discrete {lean}`G`-ring {lean}`A`. -/
def ofDiscreteModuleMulPairing :
    TopPairing (ofDiscreteModule R G A) (ofDiscreteModule R G A) (ofDiscreteModule R G A) where
  bil := LinearMap.mul R A
  cont := continuous_of_discreteTopology
  equivariant g (x y : A) := (smul_mul' g x y).symm

/-- The bilinear map underlying {name}`ofDiscreteModuleMulPairing` is {lean}`LinearMap.mul R A`. -/
@[simp]
theorem ofDiscreteModuleMulPairing_bil :
    (ofDiscreteModuleMulPairing R G A).bil = LinearMap.mul R A :=
  (rfl)

/-- Evaluating {name}`ofDiscreteModuleMulPairing` multiplies elements in {lean}`A`.

This is not a simp lemma: {name}`ofDiscreteModuleMulPairing_bil` already simplifies its left-hand
side. -/
theorem ofDiscreteModuleMulPairing_bil_apply (x y : A) :
    (ofDiscreteModuleMulPairing R G A).bil x y = x * y :=
  (rfl)

end GeneralRing

/-- When {lean}`A` is commutative, {name}`ofDiscreteModuleMulPairing` is invariant under
{name}`TopPairing.flip`. -/
@[simp]
theorem ofDiscreteModuleMulPairing_flip
    (R : Type u) [CommRing R] [TopologicalSpace R]
    (G : Type v) [Monoid G]
    (A : Type w) [CommRing A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
    [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul R A] :
    (ofDiscreteModuleMulPairing R G A).flip = ofDiscreteModuleMulPairing R G A := by
  apply TopPairing.ext
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [TopPairing.flip_bil]
  -- `(ofDiscreteModuleMulPairing R G A).bil` evaluates `LinearMap.mul R A` on `A`.
  exact mul_comm y x

/-- Over $`\mathbb{Z}`, {name}`ofDiscreteModuleMulPairing` agrees with
{name}`ofDiscreteModulePairing` at {name}`AddMonoidHom.mul`. -/
theorem ofDiscreteModuleMulPairing_int
    (G : Type v) [Monoid G]
    (A : Type w) [Ring A] [TopologicalSpace A] [DiscreteTopology A] [MulSemiringAction G A] :
    ofDiscreteModuleMulPairing ℤ G A =
      ofDiscreteModulePairing AddMonoidHom.mul (fun g a b ↦ (smul_mul' g a b).symm) := by
  apply TopPairing.ext
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  -- Both `LinearMap.mul ℤ A x y` and `AddMonoidHom.mul x y` evaluate to `x * y` on `A`.
  exact (ofDiscreteModulePairing_bil_apply (AddMonoidHom.mul (R := A)) _ x y).symm

namespace SmoothDiscreteTopRep

section DiscreteRing

variable (R : Type u) [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  (G : Type v) [Monoid G] [TopologicalSpace G]
  (A : Type w) [Ring A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul G A]

/-- Algebra multiplication on a discrete {lean}`G`-algebra {lean}`A` over a discrete commutative
ring {lean}`R`, as a {name}`TauCeti.TopPairing` on {lean}`(SmoothDiscreteTopRep.of R G A).obj`.
Continuity of scalar multiplication by {lean}`R` holds automatically via
{name}`TauCeti.continuousSMul_of_discreteTopology`; when a {lean}`ContinuousSMul R A` instance is in
scope, this agrees with {lean}`ofDiscreteModuleMulPairing R G A`
({forward}`SmoothDiscreteTopRep.ofMulPairing_eq_ofDiscreteModuleMulPairing`). -/
def ofMulPairing :
    TopPairing (SmoothDiscreteTopRep.of R G A).obj (SmoothDiscreteTopRep.of R G A).obj
      (SmoothDiscreteTopRep.of R G A).obj :=
  ofDiscreteModuleMulPairing R G A

/-- {name}`SmoothDiscreteTopRep.ofMulPairing` agrees with {name}`ofDiscreteModuleMulPairing` for any
ambient {lean}`ContinuousSMul R A` instance. -/
theorem ofMulPairing_eq_ofDiscreteModuleMulPairing [ContinuousSMul R A] :
    ofMulPairing R G A = ofDiscreteModuleMulPairing R G A :=
  (rfl)

/-- The bilinear map underlying {name}`SmoothDiscreteTopRep.ofMulPairing` is
{lean}`LinearMap.mul R A`. -/
@[simp]
theorem ofMulPairing_bil :
    (ofMulPairing R G A).bil = LinearMap.mul R A :=
  (rfl)

/-- Evaluating {name}`SmoothDiscreteTopRep.ofMulPairing` multiplies elements in {lean}`A`.

This is not a simp lemma: {name}`ofMulPairing_bil` already simplifies its left-hand side. -/
theorem ofMulPairing_bil_apply (x y : A) :
    (ofMulPairing R G A).bil x y = x * y :=
  (rfl)

end DiscreteRing

/-- When {lean}`A` is commutative, {name}`SmoothDiscreteTopRep.ofMulPairing` is invariant under
{name}`TopPairing.flip`. -/
@[simp]
theorem ofMulPairing_flip
    (R : Type u) [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (G : Type v) [Monoid G] [TopologicalSpace G]
    (A : Type w) [CommRing A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
    [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul G A] :
    (ofMulPairing R G A).flip = ofMulPairing R G A :=
  ofDiscreteModuleMulPairing_flip R G A

/-- Over $`\mathbb{Z}`, {name}`SmoothDiscreteTopRep.ofMulPairing` agrees with
{name}`ofDiscreteModulePairing` at {name}`AddMonoidHom.mul`. -/
theorem ofMulPairing_int
    (G : Type v) [Monoid G] [TopologicalSpace G]
    (A : Type w) [Ring A] [TopologicalSpace A] [DiscreteTopology A]
    [MulSemiringAction G A] [ContinuousSMul G A] :
    ofMulPairing ℤ G A =
      ofDiscreteModulePairing AddMonoidHom.mul (fun g a b ↦ (smul_mul' g a b).symm) :=
  (ofMulPairing_eq_ofDiscreteModuleMulPairing ℤ G A).trans (ofDiscreteModuleMulPairing_int G A)

end SmoothDiscreteTopRep

end TauCeti
