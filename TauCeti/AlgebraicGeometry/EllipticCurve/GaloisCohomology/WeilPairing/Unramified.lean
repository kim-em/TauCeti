/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Unramified
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified local Tate duality for elliptic torsion and isogeny kernels

Let $`K` be a finite extension of $`\mathbb{Q}_p` ($`\operatorname{FinitePadicExtension}(K, p)`).
Transporting Milne's unramified local duality theorem
({name}`TauCeti.ClassFieldTheory.unramifiedH1_eq_ker_compl₂_dualityMap1`) along the Galois module
isomorphisms given by the Weil pairing ({name}`WeierstrassCurve.torsionCoeffWeilDual_bijective`) and
the isogeny Weil pairing ({name}`TauCeti.Isogeny.kerCoeffWeilDual_bijective`) yields exact
unramified duality for elliptic curves and isogenies when $`p \nmid m` (respectively
$`p \nmid \deg \varphi`): $`H^1_{\mathrm{ur}}(G_K, E[m])` is its own exact annihilator under
{name}`WeierstrassCurve.localTateWeilPairing` of $`W`, and $`H^1_{\mathrm{ur}}(G_K, E_1[\varphi])`
and $`H^1_{\mathrm{ur}}(G_K, E_2[\hat{\varphi}])` are exact mutual annihilators under the local Tate
kernel Weil pairing of $`\varphi`. (Over any nonarchimedean local field, the general
isotropy/orthogonality statements live in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality`.)

Over a number field, combined with
{name}`TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`, this identifies the local
conditions of $`\operatorname{Sel}_{\varphi}` and $`\operatorname{Sel}_{\hat{\varphi}}` at finite
places away from $`\deg \varphi` where the base-changed equations of both curves are integral over
$`\mathcal{O}[K_v]` with elliptic integral models (unit discriminant) with a pair of exact mutual
annihilators in $`H^1(G_{K_v}, E_1[\varphi]) \times H^1(G_{K_v}, E_2[\hat{\varphi}])`, as required
by the Poitou–Tate / Greenberg–Wiles comparison of Selmer groups in Cassels' theorem.

## Main results

* {forward}`WeierstrassCurve.unramifiedTorsionCohomology_eq_ker_compl₂_localTateWeilPairing` and
  {forward (full := WeierstrassCurve.mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero)}`mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero`:
  $`H^1_{\mathrm{ur}}(G_K, E[m])` is its own exact annihilator over a finite extension of
  $`\mathbb{Q}_p` when $`p \nmid m`.
* {forward}`TauCeti.Isogeny.unramifiedKerCohomology_eq_ker_compl₂_localTateKerWeilPairing`,
  {forward (full := TauCeti.Isogeny.unramifiedKerCohomology_dual_eq_ker_flip_compl₂_localTateKerWeilPairing)}`unramifiedKerCohomology_dual_eq_ker_flip_compl₂_localTateKerWeilPairing`,
  {forward (full := TauCeti.Isogeny.mem_unramifiedKerCohomology_iff_forall_localTateKerWeilPairing_eq_zero)}`mem_unramifiedKerCohomology_iff_forall_localTateKerWeilPairing_eq_zero`,
  and
  {forward (full := TauCeti.Isogeny.mem_unramifiedKerCohomology_dual_iff_forall_localTateKerWeilPairing_eq_zero)}`mem_unramifiedKerCohomology_dual_iff_forall_localTateKerWeilPairing_eq_zero`:
  exact mutual annihilation of $`H^1_{\mathrm{ur}}(G_K, E_1[\varphi])` and
  $`H^1_{\mathrm{ur}}(G_K, E_2[\hat{\varphi}])` over a finite extension of $`\mathbb{Q}_p` when
  $`p \nmid \deg \varphi`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Theorem 2.6 and Proposition 3.8.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
-/

public noncomputable section

/-! ### Unramified self-duality for $`E[m]` -/

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

section Padic

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ}

/-- *Pointwise unramified self-duality for $`E[m]`.* Over a finite extension {lean}`K` of
$`\mathbb{Q}_p` with $`p \nmid m`, a class in $`H^1(G_K, E[m])` is unramified if and only if its
local Tate pairing with every unramified class in $`H^1(G_K, E[m])` vanishes. -/
theorem mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero
    (hpm : ¬ p ∣ m) (a : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    a ∈ W.unramifiedTorsionCohomology m ↔
      ∀ b ∈ W.unramifiedTorsionCohomology m,
        W.localTateWeilPairing m (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpm) a b =
          0 := by
  have hm : IsUnit (m : K) := FinitePadicExtension.isUnit_natCast_of_not_dvd p hpm
  have : NeZero m := hm.neZero_natCast
  have hM (P : W.TorsionCoeff m) : m • P = 0 := AddSubgroup.torsionBy.nsmul P
  have hpM := AddGroup.not_dvd_natCard_of_nsmul_eq_zero (Fact.out : p.Prime) hpm hM
  simp only [unramifiedTorsionCohomology_eq_unramifiedH1]
  exact mem_unramifiedH1_iff_forall_pairing_eq_zero p hpM hM
    (W.torsionCoeffWeilDual m hm) (W.torsionCoeffWeilDual_bijective m hm)
    (explicitH2MuEquivZMod K hm).toAddMonoidHom
    (explicitH2MuEquivZMod K hm).injective
    (W.localTateWeilPairing m hm)
    (W.localTateWeilPairing_eq_dualityMap1 m hm) a

/-- *$`H^1_{\mathrm{ur}}(G_K, E[m])` is its own exact annihilator under
{name}`localTateWeilPairing`* over a finite extension {lean}`K` of $`\mathbb{Q}_p` when
$`p \nmid m`. -/
theorem unramifiedTorsionCohomology_eq_ker_compl₂_localTateWeilPairing (hpm : ¬ p ∣ m) :
    W.unramifiedTorsionCohomology m =
      ((W.localTateWeilPairing m
          (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpm)
        ).compl₂ (W.unramifiedTorsionCohomology m).subtype).ker := by
  ext a
  rw [AddMonoidHom.mem_ker_compl₂_subtype_iff]
  exact W.mem_unramifiedTorsionCohomology_iff_forall_localTateWeilPairing_eq_zero p hpm a

end Padic

end WeierstrassCurve

/-! ### Unramified mutual duality for $`E_1[\varphi]` and $`E_2[\hat{\varphi}]` -/

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology TauCeti.ClassFieldTheory Hom

section Padic

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *Pointwise unramified duality for $`E_1[\varphi]`.* Over a finite extension {lean}`K` of
$`\mathbb{Q}_p` with $`p \nmid \deg \varphi`, a class in $`H^1(G_K, E_1[\varphi])` is unramified if
and only if its local Tate pairing with every unramified class in $`H^1(G_K, E_2[\hat{\varphi}])`
vanishes. -/
theorem mem_unramifiedKerCohomology_iff_forall_localTateKerWeilPairing_eq_zero
    (hpn : ¬ p ∣ φ.degree) (a : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    a ∈ φ.unramifiedKerCohomology ↔
      ∀ b ∈ φ.dual.unramifiedKerCohomology,
        φ.localTateKerWeilPairing (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn) a b =
          0 := by
  have hn : IsUnit (φ.degree : K) := FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn
  have : NeZero φ.degree := hn.neZero_natCast
  have hM := φ.degree_nsmul_kerCoeff_eq_zero
  have hpM := AddGroup.not_dvd_natCard_of_nsmul_eq_zero (Fact.out : p.Prime) hpn hM
  simp only [unramifiedKerCohomology_eq_unramifiedH1]
  exact mem_unramifiedH1_iff_forall_pairing_eq_zero p hpM hM
    (φ.kerCoeffWeilDual hn) (φ.kerCoeffWeilDual_bijective hn)
    (explicitH2MuEquivZMod K hn).toAddMonoidHom
    (explicitH2MuEquivZMod K hn).injective
    (φ.localTateKerWeilPairing hn)
    (φ.localTateKerWeilPairing_eq_dualityMap1 hn) a

/-- *$`H^1_{\mathrm{ur}}(G_K, E_1[\varphi])` is the exact left annihilator of
$`H^1_{\mathrm{ur}}(G_K, E_2[\hat{\varphi}])`* under {name}`localTateKerWeilPairing` over a finite
extension {lean}`K` of $`\mathbb{Q}_p` when $`p \nmid \deg \varphi`. -/
theorem unramifiedKerCohomology_eq_ker_compl₂_localTateKerWeilPairing (hpn : ¬ p ∣ φ.degree) :
    φ.unramifiedKerCohomology =
      ((φ.localTateKerWeilPairing
          (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn)
        ).compl₂ φ.dual.unramifiedKerCohomology.subtype).ker := by
  ext a
  rw [AddMonoidHom.mem_ker_compl₂_subtype_iff]
  exact φ.mem_unramifiedKerCohomology_iff_forall_localTateKerWeilPairing_eq_zero p hpn a

/-- *Pointwise unramified duality for $`E_2[\hat{\varphi}]`.* Over a finite extension {lean}`K` of
$`\mathbb{Q}_p` with $`p \nmid \deg \varphi`, a class in $`H^1(G_K, E_2[\hat{\varphi}])` is
unramified if and only if every unramified class in $`H^1(G_K, E_1[\varphi])` pairs to zero with it
under {name}`localTateKerWeilPairing`. -/
theorem mem_unramifiedKerCohomology_dual_iff_forall_localTateKerWeilPairing_eq_zero
    (hpn : ¬ p ∣ φ.degree) (b : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    b ∈ φ.dual.unramifiedKerCohomology ↔
      ∀ a ∈ φ.unramifiedKerCohomology,
        φ.localTateKerWeilPairing (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn) a b =
          0 := by
  have hn : IsUnit (φ.degree : K) := FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn
  have : NeZero φ.degree := hn.neZero_natCast
  have hM := φ.degree_nsmul_kerCoeff_eq_zero
  have hpM := AddGroup.not_dvd_natCard_of_nsmul_eq_zero (Fact.out : p.Prime) hpn hM
  simp only [unramifiedKerCohomology_eq_unramifiedH1]
  exact mem_unramifiedH1_right_iff_forall_pairing_eq_zero p hpM hM
    (φ.kerCoeffWeilDual hn) (φ.kerCoeffWeilDual_bijective hn)
    (explicitH2MuEquivZMod K hn).toAddMonoidHom
    (explicitH2MuEquivZMod K hn).injective
    (φ.localTateKerWeilPairing hn)
    (φ.localTateKerWeilPairing_eq_dualityMap1 hn) b

/-- *$`H^1_{\mathrm{ur}}(G_K, E_2[\hat{\varphi}])` is the exact right annihilator of
$`H^1_{\mathrm{ur}}(G_K, E_1[\varphi])`* under {name}`localTateKerWeilPairing` over a finite
extension {lean}`K` of $`\mathbb{Q}_p` when $`p \nmid \deg \varphi`. -/
theorem unramifiedKerCohomology_dual_eq_ker_flip_compl₂_localTateKerWeilPairing
    (hpn : ¬ p ∣ φ.degree) :
    φ.dual.unramifiedKerCohomology =
      ((φ.localTateKerWeilPairing
          (FinitePadicExtension.isUnit_natCast_of_not_dvd p hpn)
        ).flip.compl₂ φ.unramifiedKerCohomology.subtype).ker := by
  ext b
  rw [AddMonoidHom.mem_ker_compl₂_subtype_iff]
  simp_rw [AddMonoidHom.flip_apply]
  exact φ.mem_unramifiedKerCohomology_dual_iff_forall_localTateKerWeilPairing_eq_zero p hpn b

end Padic

end TauCeti.Isogeny
