/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Commensurable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely many cusps for the congruence level $`K_0(I)` and the component groups
$`\Gamma_0(\mathfrak{n}, \mathfrak{a})`

Let $`A` be a Dedekind domain with fraction field $`K` and finite class group, and let $`I` be an
ideal of $`A` with finite quotient. The congruence subgroup $`K_0(I)` has finite index in
$`\operatorname{GL}_2(A)`, so its image in $`\operatorname{GL}_2(K)` has finitely many orbits on the
projective line $`\mathbb{P}^1(K)`, because the image of every finite-index subgroup of
$`\operatorname{GL}_2(A)` does
({name}`Projectivization.finite_orbitRel_quotient_map_of_finiteIndex`). For the ring of integers of
an imaginary quadratic field these orbits are the cusps of the Bianchi congruence subgroup
$`\Gamma_0(\mathfrak{n})`.

When every nonzero ideal of $`A` has finite index, each component group
$`\Gamma_0(\mathfrak{n}, \mathfrak{a}) \le \operatorname{GL}_2(K)` with $`\mathfrak{n} \ne 0` and
$`\mathfrak{a} \ne 0` is commensurable with the image of $`\operatorname{GL}_2(A)`
({name}`TauCeti.Gamma0Component.commensurable_range_map`), so it too has finitely many orbits on
$`\mathbb{P}^1(K)`: these are its cusps.

## Main results

* {forward}`TauCeti.GL2K0.finite_orbitRel_quotient_map`: the congruence subgroup $`K_0(I)` of an
  ideal of finite norm has finitely many orbits on $`\mathbb{P}^1(K)`.
* {forward}`TauCeti.Gamma0Component.finite_orbitRel_quotient`: a component group
  $`\Gamma_0(\mathfrak{n}, \mathfrak{a})` with nonzero level and nonzero component has finitely many
  orbits on $`\mathbb{P}^1(K)`.
-/

public section

open Matrix MulAction Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors

namespace TauCeti

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsDedekindDomain A]

/-- For an ideal {lean}`I` of finite norm in a Dedekind domain {lean}`A` with finite class group,
the image of the congruence subgroup $`K_0(I) \le \operatorname{GL}_2(A)` in
$`\operatorname{GL}_2(K)` has finitely many orbits on $`\mathbb{P}^1(K)`. -/
theorem GL2K0.finite_orbitRel_quotient_map [Finite (ClassGroup A)] (I : Ideal A)
    [Finite (A ⧸ I)] :
    Finite (orbitRel.Quotient ((GL2K0 I).map (GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_map_of_finiteIndex

/-- *Finitely many cusps for the component groups*: if every nonzero ideal of the Dedekind domain
{lean}`A` has finite index and its class group is finite, then for a nonzero level {lean}`𝔫` and a
nonzero fractional ideal {lean}`𝔞` the component group
$`\Gamma_0(\mathfrak{n}, \mathfrak{a}) \le \operatorname{GL}_2(K)` has finitely many orbits on
$`\mathbb{P}^1(K)`. -/
theorem Gamma0Component.finite_orbitRel_quotient [Ring.HasFiniteQuotients A]
    [Finite (ClassGroup A)] {𝔫 : Ideal A} (h𝔫 : 𝔫 ≠ ⊥) {𝔞 : FractionalIdeal A⁰ K} (h𝔞 : 𝔞 ≠ 0) :
    Finite (orbitRel.Quotient (Gamma0Component 𝔫 𝔞) (ℙ K (Fin 2 → K))) :=
  finite_orbitRel_quotient_of_relIndex_range_map_ne_zero
    (Gamma0Component.commensurable_range_map h𝔫 h𝔞).1.relIndex_ne_zero

end TauCeti
