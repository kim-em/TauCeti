/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Structure
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ProcyclicProdCoordinate
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa algebra of the CM ray group

Let $`K` be an imaginary quadratic field, $`p` a prime ($`p = 2` and $`p = 3` included),
$`\mathfrak{f}` a modulus of $`K`, and $`G = \operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` the
CM ray group, with finite torsion subgroup $`\Delta`. For a commutative $`\mathbb{Z}_p`-algebra $`O`
that is finite and free as a $`\mathbb{Z}_p`-module, such as the ring of integers of a finite
extension of $`\mathbb{Q}_p`, this file presents the Iwasawa algebra $`R_O = O[[G]]`
({name}`TauCeti.completedGroupAlgebra` applied to $`O` and $`G`) as the power-series ring
$`O[\Delta][[S, T]]` in two variables over the finite group ring $`O[\Delta]`.

A complement $`\Gamma \cong \mathbb{Z}_p^2` of $`\Delta` in $`G`
({name (full := TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex)}`exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`)
gives an isomorphism of topological groups from $`G` to
$`\Delta \times (\mathbb{Z}_p \times \mathbb{Z}_p)`, and the coordinate
{name}`TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinateProd` of
$`O[[\Delta \times (\mathbb{Z}_p \times \mathbb{Z}_p)]]`, transported along it, sends each element
$`\delta` of the group ring to $`\delta` and the two variables to $`\gamma_0 - 1` and
$`\gamma_1 - 1` for elements $`\gamma_0, \gamma_1` of $`G`
({forward}`TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`).
In the construction these are the images of $`1` in the two $`\mathbb{Z}_p` factors, but the theorem
records only that they are elements of $`G`. The isomorphism depends on the choice of $`\Gamma`.
Through it, $`R_O` is a domain exactly when $`\Delta` is trivial, for every domain $`O` of this kind
({forward}`TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`:
  an isomorphism of $`O`-algebras from $`O[\Delta][[S, T]]` to
  $`O[[\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)]]`, by an isomorphism that is the identity
  on $`\Delta` and sends the variables to $`\gamma_i - 1` for elements $`\gamma_i` of the Galois
  group.
* {forward}`TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`:
  $`O[[\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)]]` is a domain exactly when $`\Delta` is
  trivial.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, _p-adic Hodge theory and values of zeta functions of modular forms_, Astérisque 295
  (2004), §15.1.
* J. Johnson-Leung and G. Kings, *On the equivariant main conjecture for imaginary quadratic
  fields*, J. reine angew. Math. 653 (2011), §4.1.
-/

public section

open IntermediateField NumberField TauCeti.GlobalNumberFields TauCeti.completedGroupAlgebra
open scoped NumberField IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {p : ℕ} [hp : Fact p.Prime]
  {𝔣 : Modulus K} (O : Type*) [CommRing O] [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O]
  [Module.Finite ℤ_[p] O]

/-- *The Iwasawa algebra of the CM ray group is $`O[\Delta][[S, T]]`.* For an imaginary quadratic
field {lean}`K`, a prime {lean}`p` and a modulus {lean}`𝔣`, let $`\Delta` be the torsion subgroup of
$`G = \operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)`, and {lean}`O` a commutative
$`\mathbb{Z}_p`-algebra that is finite and free as a $`\mathbb{Z}_p`-module. There is an isomorphism
of $`O`-algebras from $`O[\Delta][[X_0, X_1]]` to $`O[[G]]` that sends each element $`\delta` of the
group ring $`O[\Delta]` to $`\delta`, and each variable $`X_i` to $`\gamma_i - 1` for an element
$`\gamma_i` of $`G`. -/
theorem exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField
    (hK : Module.finrank ℚ K = 2) :
    ∃ (Φ : MvPowerSeries (Fin 2) (MonoidAlgebra O (CommGroup.torsion Gal(rayTowerField p 𝔣/K)))
        ≃ₐ[O] completedGroupAlgebra O Gal(rayTowerField p 𝔣/K))
      (γ : Fin 2 → Gal(rayTowerField p 𝔣/K)),
      (∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K),
        Φ (MvPowerSeries.C (MonoidAlgebra.single δ 1)) = of O Gal(rayTowerField p 𝔣/K) δ) ∧
      ∀ i, Φ (MvPowerSeries.X i) = of O Gal(rayTowerField p 𝔣/K) (γ i) - 1 := by
  obtain ⟨g, hg⟩ :=
    exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex (p := p) (𝔣 := 𝔣) hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  have := discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  let Ψ := prodPowerSeriesCoordinateProd O (CommGroup.torsion Gal(rayTowerField p 𝔣/K))
    (isProP_multiplicative_padicInt p) (isProP_multiplicative_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p) (topologicallyGenerates_ofAdd_one_padicInt p)
  refine ⟨Ψ.trans (domCongr O g.symm),
    fun i ↦ g.symm (1, prodGenerator (Multiplicative.ofAdd (1 : ℤ_[p]))
      (Multiplicative.ofAdd (1 : ℤ_[p])) i),
    fun δ ↦ ?_, fun i ↦ ?_⟩
  · rw [AlgEquiv.trans_apply, prodPowerSeriesCoordinateProd_C_single_one, domCongr_of,
      g.symm_apply_eq.mpr (hg δ).symm]
  · rw [AlgEquiv.trans_apply, prodPowerSeriesCoordinateProd_X, map_sub, domCongr_of,
      map_one (domCongr O g.symm)]

/-- *The Iwasawa algebra of the CM ray group is a domain exactly when $`\Delta` is trivial.* For an
imaginary quadratic field {lean}`K`, a prime {lean}`p`, a modulus {lean}`𝔣` and a domain {lean}`O`
that is a finite free $`\mathbb{Z}_p`-algebra,
$`O[[\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)]]` is a domain exactly when the torsion
subgroup $`\Delta` of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is trivial. -/
theorem isDomain_completedGroupAlgebra_rayTowerField_iff [IsDomain O]
    (hK : Module.finrank ℚ K = 2) :
    IsDomain (completedGroupAlgebra O Gal(rayTowerField p 𝔣/K)) ↔
      Subsingleton (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  obtain ⟨g, -⟩ :=
    exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex (p := p) (𝔣 := 𝔣) hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  have := discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  rw [(domCongr O g).toMulEquiv.isDomain_iff]
  exact isDomain_prod_iff_subsingleton O _ (isProP_multiplicative_padicInt p)
    (isProP_multiplicative_padicInt p) (topologicallyGenerates_ofAdd_one_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p)

end TauCeti.ClassFieldTheory
