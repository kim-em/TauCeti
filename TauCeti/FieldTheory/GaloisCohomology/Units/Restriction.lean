/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction with multiplicative coefficients along a field extension

Let $`L/K` be an extension of fields and $`\sigma \colon L \to K^s`, a $`K`-algebra homomorphism, a
$`K`-embedding into a separable closure. The coefficient modules $`(K^s)^x` of $`G_K` and $`(L^s)^x`
of $`G_L` are identified by the isomorphism of separable closures
{name}`TauCeti.separableClosureRingEquiv` applied to $`K`, $`L` and $`\sigma`, and this
identification is equivariant along
$`G_L \simeq_{t*} \operatorname{Gal}(K^s/\sigma(L)) \le G_K` (an isomorphism of topological groups
followed by an inclusion) ({name}`TauCeti.unitsCoeffMap_smul`). The two together form a compatible
pair, and this file names the map it induces,

```
res : Hⁿ(G_K, (Kˢ)ˣ) → Hⁿ(G_L, (Lˢ)ˣ),
```

as {forward}`TauCeti.galoisResUnits`.
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Restriction")}`TauCeti.galoisRes` is
restriction with trivial $`\mathbb{F}_2` coefficients; here the source and target coefficient
modules are different and are matched by {name}`TauCeti.unitsCoeffMap`, so this is a separate map.
In degree two it is restriction of Brauer classes, read cohomologically. No finiteness of $`L/K` is
needed: the subgroup $`\operatorname{Gal}(K^s/\sigma(L))` is used as a subgroup, not as an open
subgroup.

## Main definitions

* {forward}`TauCeti.galoisResUnits`: restriction $`H^n(G_K, (K^s)^x) \to H^n(G_L, (L^s)^x)` along
  $`\sigma`.

## Main results

* {forward}`TauCeti.galoisResUnits_def`: the defining compatible pair, along the composite
  $`G_L \simeq \operatorname{Gal}(K^s/\sigma(L)) \le G_K`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter I, §5,
  for restriction through the subgroup associated to an extension.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory

universe u

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- *Restriction with multiplicative coefficients along $`L/K`*, relative to the embedding
$`\sigma \colon L \to K^s`, a $`K`-algebra homomorphism,: the map
$`H^n(G_K, (K^s)^x) \to H^n(G_L, (L^s)^x)` induced by the composite
$`G_L \simeq \operatorname{Gal}(K^s/\sigma(L)) \le G_K` together with the identification
{name}`TauCeti.unitsCoeffMap` of the two coefficient modules, equivariant by
{name}`TauCeti.unitsCoeffMap_smul`. -/
def galoisResUnits (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (UnitsCoeff L)) :=
  _root_.ContinuousCohomology.resMap
    ((ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
      (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom)
    (ofDiscreteModulePair _ (unitsCoeffMap K L σ).toIntLinearMap (unitsCoeffMap_smul K L σ)) n

/-- The defining compatible pair of {name}`TauCeti.galoisResUnits`. -/
theorem galoisResUnits_def (n : ℕ) :
    galoisResUnits K L σ n =
      _root_.ContinuousCohomology.resMap
        ((ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
          (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom)
        (ofDiscreteModulePair _ (unitsCoeffMap K L σ).toIntLinearMap
          (unitsCoeffMap_smul K L σ)) n :=
  (rfl)

end TauCeti
