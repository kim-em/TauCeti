/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import TauCeti.Algebra.Homology.ShortComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Künneth sequence of a twisted complex over a principal ideal domain

Let $`m` be a twisting cocycle on a finite set $`P` graded by $`\operatorname{ind}`, with values in
a differential graded algebra $`A` over a commutative ring $`R`, and let $`(\mathcal{M}, dM)` be a
differential graded right module over $`A` on which every entry of $`m` acts by a scalar,
$`\alpha \cdot m x y = c x y \cdot \alpha` for a matrix $`c` over $`R`. Then the twisted complex
$`\mathcal{M} \otimes \langle P\rangle` is the tensor product $`\mathcal{C} \otimes \mathcal{K}_c`
of the underlying cochain complex $`\mathcal{C}` of the coefficients with the complex
$`\mathcal{K}_c` of free $`R`-modules on $`P` whose differential has the matrix $`c`
({name}`TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso`). Over a semisimple ring, for
instance a field, the Künneth map is then an isomorphism
({name}`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`).

This file treats a principal ideal domain $`R`, such as $`\mathbb{Z}`, where torsion in the homology
of the coefficients and of $`\mathcal{K}_c` creates homology of the twisted complex that the cross
products do not reach. The cycles of the free complex $`\mathcal{K}_c` and the quotients of its
terms by them are free, so the Künneth sequence of cochain complexes
({name}`CochainComplex.homologyKunnethShortComplex_shortExact`) applies to
$`\mathcal{C} \otimes \mathcal{K}_c`. Transported along
{name (full := TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso)}`twistedCochainComplexMatrixTensorIso`,
it gives the *Künneth sequence of the twisted complex*

$`0 \to \bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_c) \to H^n(\mathcal{M} \otimes \langle P\rangle) \to \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{M}), H^q(\mathcal{K}_c)) \to 0`

({forward}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`), with no
hypothesis on the coefficients. It splits when the cycles of the coefficient complex split off its
terms ({forward}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplexSplitting`), for instance
when its terms are free, as for chains with integer coefficients. In the homological degrees
$`H_k = H^{-k}` the last term is
$`\bigoplus_{a + b = k - 1} \operatorname{Tor}_1(H_a(\mathcal{M}), H_b(\mathcal{K}_c))`.

The main case is the image $`\varepsilon \circ m` of a twisting cocycle under the trivial action of
an augmentation $`\varepsilon : A \to R`, whose entries act by the scalars $`\varepsilon(m x y)` on
every module, with the augmented complex of $`m`
({name}`TauCeti.TwistingCocycle.augmentedCochainComplex`) for $`\mathcal{K}_c`. For the
Barraud–Cornea cocycle of a Morse function and the DG local system of a trivial fibration, this is
the Künneth theorem for DG Morse homology over $`\mathbb{Z}`.

## Main definitions

In the namespace {name}`TauCeti.TwistingCocycle`:

* {forward (full := TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex)}`twistedHomologyKunnethShortComplex`:
  the Künneth short complex of the twisted complex.
* {forward (full := TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplexSplitting)}`twistedHomologyKunnethShortComplexSplitting`:
  its splitting when the cycles of the coefficients split off their terms.

## Main results

* {forward}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`: *the Künneth
  sequence of a twisted complex* over a principal ideal domain.

## References

* C. Weibel, _An Introduction to Homological Algebra_, Theorem 3.6.3, the Künneth formula.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
-/

public section

noncomputable section

open CategoryTheory MulOpposite HomologicalComplex

namespace TauCeti

universe u uA

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} {M : Type u}
  [CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM) (m : TwistingCocycle 𝒜 d P ind)
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒞" => gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- The Künneth short complex of the twisted complex of a cocycle acting by scalars,

$`\bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_c) \to H^n(\mathcal{M} \otimes \langle P\rangle) \to \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{M}), H^q(\mathcal{K}_c))`.

It is the Künneth short complex of the cochain complexes $`\mathcal{C}` and $`\mathcal{K}_c` with
its middle term replaced along the isomorphism induced in homology by
{name}`twistedCochainComplexMatrixTensorIso` ({name}`CategoryTheory.ShortComplex.transportX₂`). Its
first map is the Künneth map {name}`HomologicalComplex.homologyKunneth`, assembled from the cross
products, followed by the map in homology of {name}`twistedCochainComplexMatrixTensorIso`, and its
second map is the map in homology of the inverse of {name}`twistedCochainComplexMatrixTensorIso`,
followed by the map to $`\operatorname{Tor}_1` of the Künneth sequence of cochain complexes
({name}`CochainComplex.homologyToTor`). The simp lemmas
{name}`CategoryTheory.ShortComplex.transportX₂_f` and
{name}`CategoryTheory.ShortComplex.transportX₂_g` compute both maps. -/
abbrev twistedHomologyKunnethShortComplex (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α)
    (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  (CochainComplex.homologyKunnethShortComplex 𝒞 𝒦 n).transportX₂
    (homologyMapIso (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc) n)

/-- *The Künneth theorem for a twisted complex of a cocycle acting by scalars.* If every entry of
the twisting cocycle {name}`m` acts on the coefficients {lean}`(ℳ, dM)` by a scalar,
$`\alpha \cdot m x y = c x y \cdot \alpha`, and the ground ring {lean}`R` is a principal ideal
domain, such as $`\mathbb{Z}`, then the sequence

$`0 \to \bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_c) \to H^n(\mathcal{M} \otimes \langle P\rangle) \to \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{M}), H^q(\mathcal{K}_c)) \to 0`

is exact, where $`\mathcal{K}_c` is the complex of free modules on {lean}`P` whose differential has
the matrix {lean}`c`. No hypothesis is imposed on the coefficients: the cycles of $`\mathcal{K}_c`
and the quotients of its terms by them are free
({name}`HomologicalComplex.free_cycles_of_isPrincipalIdealRing`,
{name}`HomologicalComplex.free_cokernel_iCycles_of_isPrincipalIdealRing`), which is what the Künneth
sequence of cochain complexes ({name}`CochainComplex.homologyKunnethShortComplex_shortExact`) needs.
-/
theorem twistedHomologyKunnethShortComplex_shortExact
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    (twistedHomologyKunnethShortComplex hM m c hc hcc hmc n).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.transportX₂Iso _ _)
    (CochainComplex.homologyKunnethShortComplex_shortExact 𝒞 𝒦 n)

/-- *The Künneth sequence of the twisted complex splits* when, in addition, the cycles of the
coefficient complex split off its terms, for instance when its terms are projective over a
principal ideal domain. The splitting is transported from that of the Künneth sequence of cochain
complexes ({name}`CochainComplex.homologyKunnethShortComplexSplitting`), which is built from chosen
splittings of the cycles and is not natural. -/
def twistedHomologyKunnethShortComplexSplitting [∀ p, IsSplitMono ((𝒞).iCycles p)]
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    (twistedHomologyKunnethShortComplex hM m c hc hcc hmc n).Splitting :=
  (CochainComplex.homologyKunnethShortComplexSplitting 𝒞 𝒦 n).ofIso
    (ShortComplex.transportX₂Iso _ _)

end TwistingCocycle

end TauCeti
