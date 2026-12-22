/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical
public import TauCeti.Algebra.Cluster.Seed.Normalized
public import TauCeti.Algebra.Cluster.Seed.Specialization.Classical
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient transport of coordinates of normalized binomial seeds

Let $`P` be a coefficient semifield and $`sP` a normalized binomial seed over the group ring
$`\mathbb{Z}[P]` with initial data $`(B, y)`; by
{name (full := TauCeti.Seed.clusterAlgebra_le_chartAlgebra_of_commRing)}`Seed.clusterAlgebra_le_chartAlgebra_of_commRing`,
{name (full := TauCeti.Seed.clusterAlgebra)}`Seed.clusterAlgebra` of $`sP` over $`S` lies in
{name (full := TauCeti.Seed.chartAlgebra)}`Seed.chartAlgebra` of $`sP` over $`S`. For a ring
homomorphism $`\psi` from $`\mathbb{Z}[P]` to $`C'` realizing a coefficient-semifield homomorphism
$`\sigma` through a monoid homomorphism $`\varphi'` from $`Q'` to the units $`C'^{\times}`, and a
seed $`sG` with normalized binomial state $`(B, \sigma \circ y)`, whenever a mutation word $`w`
exists from both $`sP` and $`sG`,
{name (full := TauCeti.Seed.specializeClusterAlgebraAmbient)}`Seed.specializeClusterAlgebraAmbient`
sends each coordinate of $`sP` reached along $`w` to the corresponding coordinate of $`sG` reached
along $`w`
({forward (full := TauCeti.Seed.IsMutationWord.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials)}`Seed.IsMutationWord.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials`).

## References

* S. Fomin and A. Zelevinsky, _Cluster algebras IV: Coefficients_, Compos. Math. 143 (2007),
  Definition 12.1 and Proposition 12.2.
-/

public section

namespace TauCeti.Seed

open CoefficientSemifield

section Transport

variable {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [Semiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring C'] [Semiring G] [Algebra C' G]
  (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
  (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))

include hψ in
/-- *Coefficient transport of coordinates.* Let {lean}`sP` over $`\mathbb{Z}[P]` have normalized
binomial state $`(B, y)`, let $`\psi` from $`\mathbb{Z}[P]` to $`C'` send each $`p : P` to
$`\varphi'(\sigma(p))`, and let {lean}`sG` be a seed for the realization {lean}`φ'` with normalized
binomial state $`(B, \sigma \circ y)`. Along matching mutation words,
{name}`specializeClusterAlgebraAmbient` sends each coordinate of {lean}`sP` to the corresponding
coordinate of {lean}`sG`. -/
theorem IsMutationWord.specializeClusterAlgebraAmbient_coordinate_ofNormalizedBinomials
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    specializeClusterAlgebraAmbient ψ sP sG S
        (sP.clusterAlgebra_le_chartAlgebra_of_commRing S)
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  have hscalar : ψ.toMonoidWithZeroHom.comp
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits).toScalar =
      (CoefficientSystem.ofCoefficientSemifield φ').toScalar.comp
        σ.withZeroMap.toMonoidWithZeroHom := by
    refine WithZero.monoidWithZeroHom_ext (MonoidHom.ext fun p ↦ ?_)
    simpa [CoefficientSystem.ofSemifield_toScalar] using hψ p
  refine hwP.specializeClusterAlgebraAmbient_coordinate ψ σ.withZeroMap.toMonoidWithZeroHom
    hscalar (fun hw₁ hw₂ ↦ ?_) S (sP.clusterAlgebra_le_chartAlgebra_of_commRing S) hwG j
  rw [hw₁.state_eq_ofNormalizedBinomials_principal hstateP,
    hw₂.state_eq_ofNormalizedBinomials_map σ hstateG, ExchangeData.map_ofNormalizedBinomials]

end Transport

end TauCeti.Seed
