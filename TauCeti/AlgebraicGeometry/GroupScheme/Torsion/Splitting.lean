/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.GroupTheory.ExponentPrime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting finite étale $`\mathcal{l}`-torsion over a field

Let $`G` be a commutative group scheme over a field $`K` which is finite étale of rank
$`\mathcal{l}^r` over $`\operatorname{Spec} K` and killed by a prime $`\mathcal{l}`. After a finite
Galois extension $`L / K` whose degree divides $`(\mathcal{l}^r)!`, the group of points of $`G` with
values in $`L`, the morphisms $`\operatorname{Spec} L \longrightarrow G` over
$`\operatorname{Spec} K`, is isomorphic to $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. No hypothesis on
the characteristic of $`K` or on the perfectness of $`K` is needed: étaleness of $`G` is what makes
its points rational over a finite separable extension.

More generally, for any field extension $`K_1 / K`, the same holds over a finite Galois extension
$`L / K_1` of degree dividing $`(\mathcal{l}^r)!`. This is the form used to combine the splitting of
$`G` with a previously chosen extension $`K_1`, for instance one over which a curve acquires a
rational point: the degrees multiply in the tower $`K \subseteq K_1 \subseteq L`.

The extension is the one splitting the base change $`G_{K_1}`, again finite étale of rank
$`\mathcal{l}^r`, as a finite étale scheme over $`K_1`
({name}`AlgebraicGeometry.Scheme.Hom.exists_natCard_hom_eq_finrank_of_isFinite_of_etale`), over
which $`G_{K_1}` has exactly $`\mathcal{l}^r` points; by the pullback adjunction these are the
points of $`G` with values in $`L`. A commutative group killed by $`\mathcal{l}` with
$`\mathcal{l}^r` elements is $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`
({name}`TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow`).

The main application is to the $`\mathcal{l}`-torsion $`A[\mathcal{l}]` of a commutative group
scheme $`A`: when $`A[\mathcal{l}]` is finite étale of rank $`\mathcal{l}^r`, the
$`\mathcal{l}`-torsion of the group of $`L`-points of $`A` is
$`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. For the Jacobian of a curve of genus $`g`, with
$`\mathcal{l}` invertible in $`K`, the rank is $`\mathcal{l}^{2g}`, which gives the factor
$`(\mathcal{l}^{2g})!` of the degree bound in the semistable reduction theorem.

## Main results

* {forward}`TauCeti.GroupScheme.exists_nonempty_mulEquiv_points_of_zpow_eq_one`: a finite étale
  commutative group scheme of rank $`\mathcal{l}^r` killed by $`\mathcal{l}` has group of
  $`L`-points $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r` over a finite Galois extension $`L / K` of
  degree dividing $`(\mathcal{l}^r)!`.
* {forward}`TauCeti.GroupScheme.exists_nonempty_mulEquiv_ker_zpowGroupHom`: if the
  $`\mathcal{l}`-torsion of a commutative group scheme is finite étale of rank $`\mathcal{l}^r`,
  then over such an extension the $`\mathcal{l}`-torsion of the group of $`L`-points is
  $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`.
* {forward}`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_points_of_zpow_eq_one`
  and {forward}`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  the same over a finite Galois extension $`L / K_1` of degree dividing $`(\mathcal{l}^r)!`, for any
  extension $`K_1 / K`.

## References

* The Stacks Project, [Tag 0CDN](https://stacks.math.columbia.edu/tag/0CDN), for the degree bound
  in the semistable reduction theorem.
* D. Mumford, _Abelian Varieties_, §4, for the $`\mathcal{l}`-torsion of an abelian variety.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace TauCeti.GroupScheme

universe u

variable {K : Type u} [Field K]

/-- *Finite étale {lean}`ℓ`-torsion becomes $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r` over a Galois
extension of a given extension.* Let {lean}`G` be a commutative group scheme over a field {lean}`K`,
finite étale of rank $`\mathcal{l}^r` over $`\operatorname{Spec} K` and killed by the prime
{lean}`ℓ`, and let {lean}`K₁` be any field extension of {lean}`K`. There is a finite Galois
extension $`L / K_1` of degree dividing $`(\mathcal{l}^r)!` such that the group of points of
{lean}`G` with values in $`L` is isomorphic to {lean}`Fin r → ZMod ℓ`. -/
theorem exists_isScalarTower_and_nonempty_mulEquiv_points_of_zpow_eq_one
    (G : CommGrp (Over (Spec (.of K)))) [IsFinite G.X.hom] [Etale G.X.hom] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hG : 𝟙 G.X ^ (ℓ : ℤ) = 1) {r : ℕ} (s : Spec (.of K)) (hr : G.X.hom.finrank s = ℓ ^ r)
    (K₁ : Type u) [Field K₁] [Algebra K K₁] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra K L) (_ : IsScalarTower K K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      Module.finrank K₁ L ∣ (ℓ ^ r).factorial ∧
        Nonempty ((Over.mk (Spec.algebraMap K L) ⟶ G.X) ≃* Multiplicative (Fin r → ZMod ℓ)) := by
  -- Split the base change `G_{K₁}`, which is finite étale over `Spec K₁` of the same rank.
  let g := Spec.algebraMap K K₁
  have hr₁ : (pullback.snd G.X.hom g).finrank default = ℓ ^ r := by
    rw [Scheme.Hom.finrank_pullback_snd, Subsingleton.elim (g default) s, hr]
  obtain ⟨L, _, _, _, _, hdeg, hcard⟩ :=
    (pullback.snd G.X.hom g).exists_natCard_hom_eq_finrank_of_isFinite_of_etale default
  let : Algebra K L := ((algebraMap K₁ L).comp (algebraMap K K₁)).toAlgebra
  have : IsScalarTower K K₁ L := .of_algebraMap_eq' rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hr₁ ▸ hdeg, ?_⟩
  -- The points of `G_{K₁}` over `K₁` with values in `L` are the points of `G` with values in `L`,
  -- through the pullback adjunction.
  have hL : Spec.algebraMap K L = Spec.algebraMap K₁ L ≫ g :=
    (Spec.algebraMap_comp_algebraMap K K₁ L).symm
  have hcard' : Nat.card (Over.mk (Spec.algebraMap K L) ⟶ G.X) = ℓ ^ r := by
    rw [← hr₁, ← hcard, hL]
    exact Nat.card_congr ((Over.mapPullbackAdj g).homEquiv (Over.mk (Spec.algebraMap K₁ L)) G.X)
  -- A commutative group killed by `ℓ` with `ℓ ^ r` elements is `(ℤ/ℓℤ) ^ r`.
  refine nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hℓ
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun x ↦ ?_) hcard'
  rw [← zpow_natCast, ← Category.comp_id x, ← GrpObj.comp_zpow, hG, MonObj.comp_one]

/-- *Finite étale {lean}`ℓ`-torsion becomes $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r` over a Galois
extension of degree dividing $`(\mathcal{l}^r)!`.* Let {lean}`G` be a commutative group scheme over
a field {lean}`K`, finite étale of rank $`\mathcal{l}^r` over $`\operatorname{Spec} K` and killed by
the prime {lean}`ℓ`. There is a finite Galois extension $`L / K` of degree dividing
$`(\mathcal{l}^r)!` such that the group of points of {lean}`G` with values in $`L` is isomorphic to
{lean}`Fin r → ZMod ℓ`. -/
theorem exists_nonempty_mulEquiv_points_of_zpow_eq_one (G : CommGrp (Over (Spec (.of K))))
    [IsFinite G.X.hom] [Etale G.X.hom] {ℓ : ℕ} (hℓ : ℓ.Prime) (hG : 𝟙 G.X ^ (ℓ : ℤ) = 1) {r : ℕ}
    (s : Spec (.of K)) (hr : G.X.hom.finrank s = ℓ ^ r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L) (_ : IsGalois K L),
      Module.finrank K L ∣ (ℓ ^ r).factorial ∧
        Nonempty ((Over.mk (Spec.algebraMap K L) ⟶ G.X) ≃* Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨L, _, i₁, i₂, h, _, _, hdeg, e⟩ :=
    exists_isScalarTower_and_nonempty_mulEquiv_points_of_zpow_eq_one G hℓ hG s hr K
  -- For `K₁ = K` the two algebra structures of `L` over `K` agree.
  obtain rfl : i₂ = i₁ :=
    Algebra.algebra_ext _ _ (@IsScalarTower.algebraMap_apply _ _ _ _ _ _ _ i₁ i₂ h)
  exact ⟨L, inferInstance, i₂, inferInstance, inferInstance, hdeg, e⟩

/-- *Finite étale {lean}`ℓ`-torsion points become $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r` over a
Galois extension of a given extension.* Let {lean}`A` be a commutative group scheme over a field
{lean}`K` whose {lean}`ℓ`-torsion $`A[\mathcal{l}]`, for a prime {lean}`ℓ`, is finite étale of rank
$`\mathcal{l}^r` over $`\operatorname{Spec} K`, and let {lean}`K₁` be any field extension of
{lean}`K`. There is a finite Galois extension $`L / K_1` of degree dividing $`(\mathcal{l}^r)!` such
that the {lean}`ℓ`-torsion of the group of points of {lean}`A` with values in $`L` is isomorphic to
{lean}`Fin r → ZMod ℓ`. -/
theorem exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom
    (A : CommGrp (Over (Spec (.of K)))) {ℓ : ℕ} (hℓ : ℓ.Prime) [IsFinite (torsion A ℓ).X.hom]
    [Etale (torsion A ℓ).X.hom] {r : ℕ} (s : Spec (.of K))
    (hr : (torsion A ℓ).X.hom.finrank s = ℓ ^ r) (K₁ : Type u) [Field K₁] [Algebra K K₁] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra K L) (_ : IsScalarTower K K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      Module.finrank K₁ L ∣ (ℓ ^ r).factorial ∧
        Nonempty ((zpowGroupHom (ℓ : ℤ) :
          (Over.mk (Spec.algebraMap K L) ⟶ A.X) →* (Over.mk (Spec.algebraMap K L) ⟶ A.X)).ker ≃*
            Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨L, _, _, _, _, _, _, hdeg, ⟨e⟩⟩ :=
    exists_isScalarTower_and_nonempty_mulEquiv_points_of_zpow_eq_one
      (torsionCommGrp A ℓ) hℓ (torsion_zpow_eq_one _) s hr K₁
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdeg, ⟨(torsionPointsMulEquiv A ℓ _).symm.trans e⟩⟩

/-- *Finite étale {lean}`ℓ`-torsion points become $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r` over a
Galois extension of degree dividing $`(\mathcal{l}^r)!`.* Let {lean}`A` be a commutative group
scheme over a field {lean}`K` whose {lean}`ℓ`-torsion $`A[\mathcal{l}]`, for a prime {lean}`ℓ`, is
finite étale of rank $`\mathcal{l}^r` over $`\operatorname{Spec} K`. There is a finite Galois
extension $`L / K` of degree dividing $`(\mathcal{l}^r)!` such that the {lean}`ℓ`-torsion of the
group of points of {lean}`A` with values in $`L` is isomorphic to {lean}`Fin r → ZMod ℓ`. -/
theorem exists_nonempty_mulEquiv_ker_zpowGroupHom (A : CommGrp (Over (Spec (.of K)))) {ℓ : ℕ}
    (hℓ : ℓ.Prime) [IsFinite (torsion A ℓ).X.hom] [Etale (torsion A ℓ).X.hom] {r : ℕ}
    (s : Spec (.of K)) (hr : (torsion A ℓ).X.hom.finrank s = ℓ ^ r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L) (_ : IsGalois K L),
      Module.finrank K L ∣ (ℓ ^ r).factorial ∧
        Nonempty ((zpowGroupHom (ℓ : ℤ) :
          (Over.mk (Spec.algebraMap K L) ⟶ A.X) →* (Over.mk (Spec.algebraMap K L) ⟶ A.X)).ker ≃*
            Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨L, _, _, _, _, hdeg, ⟨e⟩⟩ := exists_nonempty_mulEquiv_points_of_zpow_eq_one
    (torsionCommGrp A ℓ) hℓ (torsion_zpow_eq_one _) s hr
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    ⟨(torsionPointsMulEquiv A ℓ _).symm.trans e⟩⟩

end TauCeti.GroupScheme
