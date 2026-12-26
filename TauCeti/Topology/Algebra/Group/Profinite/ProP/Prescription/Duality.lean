/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The prescription property from Tate's duality map

Let $`G` be a topological group, $`\chi : G \to \mathbb{Z}_p^\times`
a continuous character and $`I(\chi)/p^i` its
twisted coefficients. Tate's duality map in degree two with coefficients $`I(\chi)/p^n`,
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, \operatorname{Hom}(M, I(\chi)/p^n)), H^2(G, I(\chi)/p^n))`,
is the adjoint of the evaluation pairing ({name}`TauCeti.ContCohomology.dualityMap2`). Its
injectivity on the twist $`M = I(\chi)/p^i` itself, for $`i + j = n`, forces multiplication by
$`p^j` to be injective on $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^n)`: a class killed by the
multiplication pairs to zero with every invariant endomorphism of $`I(\chi)/p^n` restricted along
it, and every invariant homomorphism $`I(\chi)/p^i \to I(\chi)/p^n` is such a restriction
({name}`TauCeti.ZModTwist.surjective_explicitCoeff0_precomp_mulPow`). Injectivity of multiplication
by $`p` on $`H^2` between consecutive levels is Labute's cohomological form of the prescription
property ({name}`TauCeti.hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow`), so a
character whose duality maps $`\alpha_2` are injective between consecutive levels has the
prescription property.

This is the mechanism by which a duality theorem identifies the canonical character of a Demushkin
group, which is the unique character with the prescription property: a duality with values in
$`H^2(G, I(\chi)/p^n)` that is perfect, or merely injective in degree two, on the twists of $`\chi`
can only hold for the canonical character.

## Main results

* {forward}`TauCeti.ZModTwist.injective_explicitCoeff2_mulPow_of_injective_dualityMap2`: if
  $`\alpha_2` with values in $`H^2(G, I(\chi)/p^n)` is injective on $`I(\chi)/p^i`, $`i + j = n`,
  then multiplication by $`p^j` is injective on $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^n)`.
* {forward}`TauCeti.hasPrescriptionProperty_of_forall_injective_dualityMap2`: *a character whose
  duality maps $`\alpha_2` are injective between consecutive levels has the prescription property.*

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2,
  Proposition 6.
* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (χ : G →ₜ* ℤ_[p]ˣ)

namespace ZModTwist

/-- *Injectivity of $`\alpha_2` on a twist gives injectivity of the multiplication on $`H^2`.* If
Tate's duality map
$`\alpha_2 : H^2(G, I(\chi)/p^i) \to \operatorname{Hom}(H^0(G, \operatorname{Hom}(I(\chi)/p^i, I(\chi)/p^n)), H^2(G, I(\chi)/p^n))`
is injective, $`i + j = n`, then multiplication by $`p^j` is injective on
$`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^n)`. -/
theorem injective_explicitCoeff2_mulPow_of_injective_dualityMap2 {i j n : ℕ} (h : i + j = n)
    (hα : Function.Injective (dualityMap2 G (ZModTwist χ i) (ZModTwist χ n))) :
    Function.Injective
      (explicitCoeff2 G (ZModTwist χ i) (mulPow χ h) continuous_of_discreteTopology) :=
  explicitCoeff2_injective_of_dualityMap2_injective (mulPow χ h) hα
    (surjective_explicitCoeff0_precomp_mulPow χ h)

end ZModTwist

/-- *A character whose duality maps $`\alpha_2` are injective between consecutive levels has the
prescription property*: if, for every {lean}`i`, Tate's duality map with values in
$`H^2(G, I(\chi)/p^{i+1})` is injective on $`I(\chi)/p^i`, then every reduction
$`H^1(G, I(\chi)/p^i) \to H^1(G, I(\chi)/p)` is surjective. -/
theorem hasPrescriptionProperty_of_forall_injective_dualityMap2
    (h : ∀ i : ℕ, Function.Injective (dualityMap2 G (ZModTwist χ i) (ZModTwist χ (i + 1)))) :
    HasPrescriptionProperty χ :=
  (hasPrescriptionProperty_iff_forall_injective_explicitCoeff2_mulPow χ).2 fun i n hn ↦ by
    subst hn
    exact ZModTwist.injective_explicitCoeff2_mulPow_of_injective_dualityMap2 χ rfl (h i)

end TauCeti
