/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Bockstein.Tor
public import TauCeti.LowDimTopology.Plumbing.Differential
import TauCeti.Algebra.Polynomial.Map.ZMod
import TauCeti.LinearAlgebra.Finsupp.MapRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducing the integral lattice complex modulo two

The oriented lattice complex of a plumbing graph with linearly ordered vertices
({name}`TauCeti.PlumbingGraph.signedLatticeDifferential`) over $`\mathbb{Z}[U]` reduces modulo two
to the characteristic-two lattice complex over $`\mathbb{F}_2[U]`
({name}`TauCeti.PlumbingGraph.latticeDifferential`): reducing every coefficient modulo two is a
chain map ({forward}`TauCeti.PlumbingGraph.mapRange_linearMap_comp_signedLatticeDifferential`). This
file computes what this reduction does to homology. The reduction of chains is onto, its kernel is
the set of even chains, and $`2` acts injectively on the integral chains, so there is a short exact
sequence of complexes

$`0 \to C(\mathbb{Z}[U]) --2-\to C(\mathbb{Z}[U]) -\to C(\mathbb{F}_2[U]) \to 0`,

and the Bockstein triangle of {module}`TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic` applies.
Writing $`H_{\mathbb{Z}}` for the homology of the oriented complex over $`\mathbb{Z}[U]` and
$`H_{\mathbb{F}_2}` for the characteristic-two lattice homology, the reduction on homology
({forward}`TauCeti.PlumbingGraph.latticeHomologyReduction`) and the Bockstein map
({forward}`TauCeti.PlumbingGraph.latticeBockstein`) form an exact sequence

$`H_{\mathbb{Z}} \xrightarrow{2} H_{\mathbb{Z}} \to H_{\mathbb{F}_2} \xrightarrow{\beta} H_{\mathbb{Z}} \xrightarrow{2} H_{\mathbb{Z}}`

({forward}`TauCeti.PlumbingGraph.exact_two_smul_latticeHomologyReduction`,
{forward}`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeBockstein` and
{forward}`TauCeti.PlumbingGraph.exact_latticeBockstein_two_smul`). Equivalently there is a universal
coefficient sequence

$`0 \to H_{\mathbb{Z}} / 2 H_{\mathbb{Z}} \to H_{\mathbb{F}_2} \to \operatorname{Tor}_1^{\mathbb{Z}[U]}(H_{\mathbb{Z}}, \mathbb{Z}[U] / (2)) \to 0`,

whose last map is {forward}`TauCeti.PlumbingGraph.latticeTorOneMap`
({forward}`TauCeti.PlumbingGraph.latticeTorOneMap_surjective` and
{forward}`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeTorOneMap`), with
$`\mathbb{Z}[U] / (2) = \mathbb{F}_2[U]`. So the characteristic-two lattice homology is the
reduction of the integral lattice homology only up to $`\operatorname{Tor}`: every class of
$`H_{\mathbb{F}_2}` is a reduction exactly when $`H_{\mathbb{Z}}` has no $`2`-torsion
({forward}`TauCeti.PlumbingGraph.latticeBockstein_eq_zero_iff`). The homology of the reduced chains
is not in general the reduction of the integral homology.

The homology modules here are the concrete quotients $`\ker \partial / im \partial`
({name}`LinearMap.homology`). The lattice short complexes are the short complexes of their
differentials
({name (scope := "TauCeti.LowDimTopology.Plumbing.Signed.Homology")}`TauCeti.PlumbingGraph.signedLatticeShortComplex_eq_shortComplex`
and
{name (scope := "TauCeti.LowDimTopology.Plumbing.Homology")}`TauCeti.PlumbingGraph.latticeShortComplex_eq_shortComplex`),
so {name}`LinearMap.homologyIso` identifies these quotients with
{name (scope := "TauCeti.LowDimTopology.Plumbing.Signed.Homology")}`TauCeti.PlumbingGraph.signedLatticeHomology`
and
{name (scope := "TauCeti.LowDimTopology.Plumbing.Homology")}`TauCeti.PlumbingGraph.latticeHomology`.

## Main definitions

* {forward}`TauCeti.PlumbingGraph.latticeHomologyReduction`: the reduction modulo two on homology.
* {forward}`TauCeti.PlumbingGraph.latticeBockstein`: the Bockstein map from the characteristic-two
  lattice homology to the integral one.
* {forward}`TauCeti.PlumbingGraph.latticeTorOneMap`: the map from the characteristic-two lattice
  homology onto $`\operatorname{Tor}_1` of the integral one against $`\mathbb{Z}[U] / (2)`.

## Main results

* {forward}`TauCeti.PlumbingGraph.mapRange_linearMap_comp_signedLatticeDifferential`: reducing the
  coefficients modulo two is a chain map.
* {forward}`TauCeti.PlumbingGraph.latticeBockstein_homologyπ`: the Bockstein map on classes.
* {forward}`TauCeti.PlumbingGraph.exact_two_smul_latticeHomologyReduction`,
  {forward}`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeBockstein` and
  {forward}`TauCeti.PlumbingGraph.exact_latticeBockstein_two_smul`: the Bockstein triangle.
* {forward}`TauCeti.PlumbingGraph.latticeBockstein_eq_zero_iff`: every characteristic-two class is
  the reduction of an integral one exactly when the integral lattice homology has no $`2`-torsion.
* {forward}`TauCeti.PlumbingGraph.latticeTorOneMap_surjective` and
  {forward}`TauCeti.PlumbingGraph.exact_latticeHomologyReduction_latticeTorOneMap`: the
  $`\operatorname{Tor}_1` term of the universal coefficient sequence.

## References

* A. Némethi, _Lattice cohomology of normal surface singularities_, Publ. Res. Inst. Math. Sci.
  *44* (2008), [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3 (the oriented
  lattice complex over $`\mathbb{Z}[U]`).
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V]

/-! ### Reducing integral chains modulo two -/

/-- Reducing the coefficients modulo two is a chain map from the oriented lattice complex over
$`\mathbb{Z}[U]` to the characteristic-two lattice complex. -/
theorem mapRange_linearMap_comp_signedLatticeDifferential (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap ∘ₛₗ
        P.signedLatticeDifferential ℤ k =
      P.latticeDifferential k ∘ₛₗ
        Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap :=
  LinearMap.ext fun c ↦ by simp [← signedLatticeDifferential_zmod_two]

/-! ### The Bockstein triangle -/

variable (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- The *reduction modulo two on homology*: the map from the homology of the oriented lattice
complex over $`\mathbb{Z}[U]` to the characteristic-two lattice homology induced by reducing the
coefficients of cycles modulo two. -/
noncomputable def latticeHomologyReduction :
    (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →ₛₗ[
      mapRingHom (Int.castRingHom (ZMod 2))]
      (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) :=
  LinearMap.homologyMap
    (Finsupp.mapRange.linearMap (mapRingHom (Int.castRingHom (ZMod 2))).toSemilinearMap)
    (P.signedLatticeDifferential_comp_self ℤ k) (P.latticeDifferential_comp_self k)
    (P.mapRange_linearMap_comp_signedLatticeDifferential k)

/-- The reduction modulo two on homology sends the class of an integral cycle to the class of its
reduction. -/
theorem latticeHomologyReduction_homologyπ {a : PlumbingCube V →₀ ℤ[X]}
    (ha : a ∈ LinearMap.ker (P.signedLatticeDifferential ℤ k))
    (ha' : a.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _) ∈
      LinearMap.ker (P.latticeDifferential k)) :
    P.latticeHomologyReduction k ((P.signedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩) =
      (P.latticeDifferential k).homologyπ _
        ⟨a.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _), ha'⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ ha

/-- The *Bockstein map* from the characteristic-two lattice homology to the homology of the oriented
lattice complex over $`\mathbb{Z}[U]`: the class of the reduction of an integral chain $`b` with
$`\partial b = 2 a` goes to the class of $`a` ({forward}`latticeBockstein_homologyπ`). It is the
connecting map of the short exact sequence of complexes
$`0 \to C(\mathbb{Z}[U]) --2-\to C(\mathbb{Z}[U]) -\to C(\mathbb{F}_2[U]) \to 0`. -/
noncomputable def latticeBockstein :
    (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) →+
      (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) :=
  LinearMap.bockstein (P.signedLatticeDifferential_comp_self ℤ k)
    (P.latticeDifferential_comp_self k) (IsSMulRegular.of_ne_zero two_ne_zero)
    (Finsupp.mapRange_surjective _ (map_zero _) (map_surjective _ ZMod.intCast_surjective))
    (Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton (ker_mapRingHom_intCastRingHom_zmod 2))
    (P.mapRange_linearMap_comp_signedLatticeDifferential k)

/-- *The Bockstein map on classes.* If the integral chains {lean}`a` and {lean}`b` satisfy
$`\partial b = 2 a`, the Bockstein of the class of the reduction of {lean}`b` is the class of
{lean}`a`. -/
theorem latticeBockstein_homologyπ {a b : PlumbingCube V →₀ ℤ[X]}
    (hab : P.signedLatticeDifferential ℤ k b = (2 : ℤ[X]) • a)
    (hb : b.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _) ∈
      LinearMap.ker (P.latticeDifferential k))
    (ha : a ∈ LinearMap.ker (P.signedLatticeDifferential ℤ k)) :
    P.latticeBockstein k ((P.latticeDifferential k).homologyπ _
        ⟨b.mapRange (Polynomial.map (Int.castRingHom (ZMod 2))) (Polynomial.map_zero _), hb⟩) =
      (P.signedLatticeDifferential ℤ k).homologyπ _ ⟨a, ha⟩ :=
  LinearMap.bockstein_homologyπ _ _ _ _ _ _ hab hb ha

/-- *The Bockstein map is semilinear in the reverse direction*: scaling a characteristic-two
class by the reduction of $`s \in \mathbb{Z}[U]` scales its Bockstein by {lean}`s`. -/
theorem latticeBockstein_smul (s : ℤ[X])
    (x : (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k)) :
    P.latticeBockstein k (mapRingHom (Int.castRingHom (ZMod 2)) s • x) =
      s • P.latticeBockstein k x :=
  LinearMap.bockstein_smul _ _ _ _ _ _ s x

/-- *Exactness at the integral homology.* An integral class reduces to zero modulo two exactly
when it is twice an integral class. -/
theorem exact_two_smul_latticeHomologyReduction :
    Function.Exact
      ((2 : ℤ[X]) • · :
        (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
      (P.latticeHomologyReduction k) :=
  LinearMap.exact_smul_homologyMap _ _ (IsSMulRegular.of_ne_zero two_ne_zero)
    (Finsupp.mapRange_surjective _ (map_zero _) (map_surjective _ ZMod.intCast_surjective))
    (Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton (ker_mapRingHom_intCastRingHom_zmod 2)) _

/-- *Exactness at the characteristic-two homology.* A characteristic-two class is the reduction
of an integral class exactly when its Bockstein vanishes. -/
theorem exact_latticeHomologyReduction_latticeBockstein :
    Function.Exact (P.latticeHomologyReduction k) (P.latticeBockstein k) :=
  LinearMap.exact_homologyMap_bockstein _ _ _ _ _ _

/-- *Exactness at the target of the Bockstein map.* The Bocksteins of the characteristic-two
classes are exactly the integral classes killed by $`2`. -/
theorem exact_latticeBockstein_two_smul :
    Function.Exact (P.latticeBockstein k)
      ((2 : ℤ[X]) • · :
        (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k) →
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k)) :=
  LinearMap.exact_bockstein_smul _ _ _ _ _ _

/-- *Reducing modulo two commutes with lattice homology exactly without $`2`-torsion.* The
Bockstein map vanishes, so that every characteristic-two class is the reduction of an integral
class, exactly when $`2` acts injectively on the integral lattice homology. -/
theorem latticeBockstein_eq_zero_iff :
    P.latticeBockstein k = 0 ↔
      IsSMulRegular
        ((P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
        (2 : ℤ[X]) :=
  LinearMap.bockstein_eq_zero_iff _ _ _ _ _ _

/-- *The reduction modulo two on homology is onto exactly without $`2`-torsion.* -/
theorem latticeHomologyReduction_surjective_iff :
    Function.Surjective (P.latticeHomologyReduction k) ↔
      IsSMulRegular
        ((P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k))
        (2 : ℤ[X]) :=
  LinearMap.homologyMap_surjective_iff_isSMulRegular _ _ (IsSMulRegular.of_ne_zero two_ne_zero)
    (Finsupp.mapRange_surjective _ (map_zero _) (map_surjective _ ZMod.intCast_surjective))
    (Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton (ker_mapRingHom_intCastRingHom_zmod 2)) _

end PlumbingGraph

/-! ### The $`\operatorname{Tor}` term

Mathlib's $`\operatorname{Tor}` is defined for modules in the universe of the ring, so this section
takes the vertices, on which the integral lattice homology is built as a $`\mathbb{Z}[U]`-module, in
{lean}`Type`. -/

namespace PlumbingGraph

open CategoryTheory

variable {V : Type} [LinearOrder V] [Fintype V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- *The derived reduction modulo two.* The map from the characteristic-two lattice homology to
$`\operatorname{Tor}_1^{\mathbb{Z}[U]}(H_{\mathbb{Z}}, \mathbb{Z}[U] / (2))`, where
$`H_{\mathbb{Z}}` is the homology of the oriented lattice complex over $`\mathbb{Z}[U]` and
$`\mathbb{Z}[U] / (2) = \mathbb{F}_2[U]`: the Bockstein map {name}`latticeBockstein`, whose values
are the $`2`-torsion of $`H_{\mathbb{Z}}`, followed by the identification of that torsion with
$`\operatorname{Tor}_1` ({name}`ModuleCat.torOneQuotientSpanSingletonIso`). It is
{name}`LinearMap.bocksteinTorOneMap` for this reduction. It is onto
({forward}`latticeTorOneMap_surjective`), and its kernel is the image of $`H_{\mathbb{Z}}`
({forward}`exact_latticeHomologyReduction_latticeTorOneMap`). -/
noncomputable def latticeTorOneMap :
    (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k) →+
      ((Tor (ModuleCat.{0} ℤ[X]) 1).obj
        (ModuleCat.of ℤ[X]
          ((P.signedLatticeDifferential ℤ k).homology
            (P.signedLatticeDifferential_comp_self ℤ k)))).obj
        (ModuleCat.of ℤ[X] (ℤ[X] ⧸ Ideal.span {(2 : ℤ[X])})) :=
  LinearMap.bocksteinTorOneMap (P.signedLatticeDifferential_comp_self ℤ k)
    (P.latticeDifferential_comp_self k) (IsSMulRegular.of_ne_zero two_ne_zero)
    (IsSMulRegular.of_ne_zero two_ne_zero)
    (Finsupp.mapRange_surjective _ (map_zero _) (map_surjective _ ZMod.intCast_surjective))
    (Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton (ker_mapRingHom_intCastRingHom_zmod 2))
    (P.mapRange_linearMap_comp_signedLatticeDifferential k)

/-- The identification of $`\operatorname{Tor}_1` with the $`2`-torsion of the integral lattice
homology ({name}`ModuleCat.torOneQuotientSpanSingletonIso`) sends the $`\operatorname{Tor}_1` class
of a characteristic-two class to its Bockstein. -/
@[simp]
theorem coe_torOneQuotientSpanSingletonIso_latticeTorOneMap
    (x : (P.latticeDifferential k).homology (P.latticeDifferential_comp_self k)) :
    ((ModuleCat.torOneQuotientSpanSingletonIso (IsSMulRegular.of_ne_zero two_ne_zero)
        (ModuleCat.of ℤ[X]
          ((P.signedLatticeDifferential ℤ k).homology
            (P.signedLatticeDifferential_comp_self ℤ k)))).toLinearEquiv
        (P.latticeTorOneMap k x) :
          (P.signedLatticeDifferential ℤ k).homology (P.signedLatticeDifferential_comp_self ℤ k)) =
      P.latticeBockstein k x :=
  LinearMap.coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap _ _ _ _ _ _ _ x

/-- The map from the characteristic-two lattice homology to
$`\operatorname{Tor}_1^{\mathbb{Z}[U]}(H_{\mathbb{Z}}, \mathbb{Z}[U] / (2))` is onto. -/
theorem latticeTorOneMap_surjective : Function.Surjective (P.latticeTorOneMap k) :=
  LinearMap.bocksteinTorOneMap_surjective _ _ _ _ _ _ _

/-- *Exactness at the characteristic-two homology, through $`\operatorname{Tor}_1`.* A
characteristic-two class is the reduction of an integral class exactly when its
$`\operatorname{Tor}_1` class vanishes. -/
theorem exact_latticeHomologyReduction_latticeTorOneMap :
    Function.Exact (P.latticeHomologyReduction k) (P.latticeTorOneMap k) :=
  LinearMap.exact_homologyMap_bocksteinTorOneMap _ _ _ _ _ _ _

end PlumbingGraph

end TauCeti
