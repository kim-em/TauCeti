/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.Algebra.Group.Units.Basic
public import TauCeti.RingTheory.DeltaRing.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The monoid Frobenius of a $`\delta_{\log}` log ring

Let $`(A, \alpha \colon M \to A, \delta_{\log})` be a $`\delta_{\log}`-ring over a commutative
monoid $`M`. The Frobenius lift $`\varphi(x) = x^p + p \cdot \delta(x)` of $`A` satisfies
$`\varphi(\alpha(m)) = \alpha(m)^p \cdot (1 + p \cdot \delta_{\log}(m))`. If $`p` lies in the
Jacobson radical of $`A`, the correction factor $`1 + p \cdot \delta_{\log}(m)` is a unit of $`A`.
If moreover $`(A, M)` is a log ring, so that $`\alpha` identifies the units of $`M` with the units
of $`A`, the correction factor has a unique preimage among the units of $`M`, and

$$`\varphi_M(m) = m^p \cdot \alpha^{-1}(1 + p \cdot \delta_{\log}(m))`

is a monoid endomorphism of $`M` lifting $`\varphi` along $`\alpha` (Koshikawa, Remark 2.3): the
pair $`(\varphi, \varphi_M)` is an endomorphism of the log ring $`(A, M)`. Of the log-ring condition
only the bijectivity of the map $`M^\times \to A^\times` induced by $`\alpha` on units is used; in a
log ring $`\alpha^{-1}(A^x) = M^x`, so this is the condition that $`\alpha^{-1}(A^x) \to A^x` is an
isomorphism.

When $`\delta_{\log} = 0` the monoid Frobenius is the $`p`-th power map, and for a rank-one
$`\delta_{\log}`-structure the $`p`-th power map lifts $`\varphi` along $`\alpha` for every prelog
structure, with no log-ring or Jacobson radical hypothesis. On the units of $`M` the monoid
Frobenius is the Frobenius of $`A`, transported along $`M^\times \simeq_{*} A^\times`, and morphisms
of $`\delta_{\log}`-rings commute with the monoid Frobenius.

## Main definitions

* {forward}`TauCeti.DeltaLogStructure.monoidFrobenius`: the monoid Frobenius
  $`\varphi_M(m) = m^p \cdot \alpha^{-1}(1 + p \cdot \delta_{\log}(m))` of a $`\delta_{\log}` log
  ring with $`p` in the Jacobson radical.

## Main statements

* {forward}`TauCeti.DeltaLogStructure.apply_monoidFrobenius`:
  $`\alpha(\varphi_M(m)) = \varphi(\alpha(m))`.
* {forward}`TauCeti.DeltaLogStructure.IsRankOne.monoidFrobenius_eq`: if $`\delta_{\log} = 0` then
  $`\varphi_M m = m^p`.
* {forward}`TauCeti.DeltaLogStructure.IsRankOne.comp_powMonoidHom`: for a rank-one structure the
  $`p`-th power map of $`M` lifts $`\varphi` along any prelog structure.
* {forward}`TauCeti.DeltaLogStructure.units_map_monoidFrobenius`: on
  $`M^\times \simeq_{*} A^\times`, $`\varphi_M` is the restriction of $`\varphi`.
* {forward}`TauCeti.DeltaLogStructure.Hom.monoidHom_monoidFrobenius`: morphisms of
  $`\delta_{\log}`-rings commute with the monoid Frobenius.

## References

* T. Koshikawa, _Logarithmic prismatic cohomology I_, §2, Remark 2.3.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing

variable {p : ℕ} {A M : Type*} [CommRing A] [DeltaRing p A]

/-- If {lean}`p` lies in the Jacobson radical of {lean}`A`, the correction factor
$`1 + p \cdot \delta_{\log}(m)` is a unit. -/
theorem isUnit_correction [Monoid M] {α : M →* A} (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (m : M) : IsUnit (D.correction m) := by
  rw [correction_apply, add_comm]
  exact Ring.mem_jacobson_iff.mp hp _

section MonoidFrobenius

variable [CommMonoid M] {α : M →* A}

/-- The monoid Frobenius $`\varphi_M(m) = m^p \cdot \alpha^{-1}(1 + p \cdot \delta_{\log}(m))` of a
$`\delta_{\log}`-ring (Koshikawa, Remark 2.3), for {lean}`p` in the Jacobson radical of {lean}`A`
and a prelog structure {lean}`α` identifying the units of {lean}`M` with those of {lean}`A` (as in a
log ring). Here $`\alpha^{-1}` is the inverse of {lean}`Units.map α : Mˣ ≃* Aˣ`, applied to the unit
$`1 + p \cdot \delta_{\log}(m)` ({name}`isUnit_correction`).

It is characterized by {forward}`monoidFrobenius_apply_eq_pow_mul`, and it lifts the Frobenius of
{lean}`A` along {lean}`α` ({forward}`apply_monoidFrobenius`). -/
noncomputable def monoidFrobenius (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A)
    (hα : Function.Bijective (Units.map α)) : M →* M :=
  powMonoidHom p * (Units.coeHom M).comp
    ((MulEquiv.ofBijective (Units.map α) hα).symm.toMonoidHom.comp
      (IsUnit.liftRight D.correction (D.isUnit_correction hp)))

/-- The monoid Frobenius sends {lean}`m` to $`m^p \cdot u` for the unit {lean}`u` of {lean}`M` with
$`\alpha(u) = 1 + p \cdot \delta_{\log}(m)`; since {lean}`Units.map α` is bijective there is exactly
one such unit. -/
theorem monoidFrobenius_apply_eq_pow_mul (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) {m : M} {u : Mˣ}
    (hu : α u = D.correction m) : D.monoidFrobenius hp hα m = m ^ p * u := by
  have h : IsUnit.liftRight D.correction (D.isUnit_correction hp) m =
      MulEquiv.ofBijective (Units.map α) hα u :=
    Units.ext (by simp [IsUnit.coe_liftRight, hu])
  simp only [monoidFrobenius, MonoidHom.mul_apply, powMonoidHom_apply, MonoidHom.comp_apply, h,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply,
    Units.coeHom_apply]

/-- For a $`\delta_{\log}` log ring with {lean}`p` in the Jacobson radical, some unit of {lean}`M`
maps to the correction factor $`1 + p \cdot \delta_{\log}(m)`. -/
private theorem exists_units_apply_eq_correction (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) (m : M) :
    ∃ u : Mˣ, α u = D.correction m := by
  obtain ⟨u, hu⟩ := hα.2 (D.isUnit_correction hp m).unit
  exact ⟨u, by simpa using congrArg Units.val hu⟩

/-- The monoid Frobenius lifts the Frobenius of {lean}`A` along {lean}`α`:
$`\alpha(\varphi_M(m)) = \varphi(\alpha(m))`, so that $`(\varphi, \varphi_M)` is an endomorphism of
the log ring $`(A, M)` (Koshikawa, Remark 2.3).
-/
@[simp]
theorem apply_monoidFrobenius [Fact p.Prime] (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) (m : M) :
    α (D.monoidFrobenius hp hα m) = frobenius p A (α m) := by
  obtain ⟨u, hu⟩ := D.exists_units_apply_eq_correction hp hα m
  rw [D.monoidFrobenius_apply_eq_pow_mul hp hα hu, map_mul, map_pow, hu, D.frobenius_apply]

/-- The monoid Frobenius intertwines the prelog structure with the Frobenius of {lean}`A`. -/
theorem comp_monoidFrobenius [Fact p.Prime] (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) :
    α.comp (D.monoidFrobenius hp hα) = (frobenius p A : A →* A).comp α :=
  MonoidHom.ext (D.apply_monoidFrobenius hp hα)

/-- On the units of {lean}`M` the monoid Frobenius is the Frobenius of {lean}`A`, transported along
the isomorphism {lean}`Units.map α : Mˣ ≃* Aˣ`. -/
theorem units_map_monoidFrobenius [Fact p.Prime] (D : DeltaLogStructure p α)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) (u : Mˣ) :
    Units.map (D.monoidFrobenius hp hα) u = (MulEquiv.ofBijective (Units.map α) hα).symm
      (Units.map (frobenius p A : A →* A) (Units.map α u)) := by
  rw [MulEquiv.eq_symm_apply]
  ext
  simp [D.apply_monoidFrobenius hp hα]

/-- If $`\delta_{\log} = 0`, the monoid Frobenius is the {lean}`p`-th power map of {lean}`M`. -/
theorem IsRankOne.monoidFrobenius_eq {D : DeltaLogStructure p α} (hD : D.IsRankOne)
    (hp : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α)) :
    D.monoidFrobenius hp hα = powMonoidHom p :=
  MonoidHom.ext fun m => by
    rw [D.monoidFrobenius_apply_eq_pow_mul hp hα (u := 1)
      (by simp [(D.isRankOne_iff.mp hD m)]), Units.val_one, mul_one, powMonoidHom_apply]

/-- For a rank-one $`\delta_{\log}`-structure the {lean}`p`-th power map of {lean}`M` lifts the
Frobenius of {lean}`A` along {lean}`α`: $`\alpha(m^p) = \varphi(\alpha(m))`. Unlike
{name}`monoidFrobenius`, this lift needs neither the log-ring condition nor {lean}`p` in the
Jacobson radical. -/
theorem IsRankOne.comp_powMonoidHom [Fact p.Prime] {D : DeltaLogStructure p α}
    (hD : D.IsRankOne) : α.comp (powMonoidHom p) = (frobenius p A : A →* A).comp α :=
  MonoidHom.ext fun m => by simp [hD.frobenius_apply]

/-- The trivial log structure $`A^x \to A`: the monoid Frobenius of the units of a $`\delta`-ring is
the Frobenius of {lean}`A` restricted to the units. The bijectivity hypothesis holds by
{name}`Units.map_coeHom_bijective`. -/
@[simp]
theorem monoidFrobenius_units [Fact p.Prime] (hp : (p : A) ∈ Ring.jacobson A)
    (hα : Function.Bijective (Units.map (Units.coeHom A))) (u : Aˣ) :
    (units p A).monoidFrobenius hp hα u = Units.map (frobenius p A : A →* A) u :=
  Units.ext (by
    simpa only [Units.coeHom_apply, Units.coe_map, MonoidHom.coe_ofClass] using
      (units p A).apply_monoidFrobenius hp hα u)

variable {B N : Type*} [CommRing B] [DeltaRing p B] [CommMonoid N] {β : N →* B}

/-- A morphism of $`\delta_{\log}`-rings commutes with the monoid Frobenius:
$`f(\varphi_M(m)) = \varphi_N(f(m))`. -/
theorem Hom.monoidHom_monoidFrobenius {D : DeltaLogStructure p α} {E : DeltaLogStructure p β}
    (f : Hom D E) (hpA : (p : A) ∈ Ring.jacobson A) (hα : Function.Bijective (Units.map α))
    (hpB : (p : B) ∈ Ring.jacobson B) (hβ : Function.Bijective (Units.map β)) (m : M) :
    f.monoidHom (D.monoidFrobenius hpA hα m) = E.monoidFrobenius hpB hβ (f.monoidHom m) := by
  obtain ⟨u, hu⟩ := D.exists_units_apply_eq_correction hpA hα m
  rw [D.monoidFrobenius_apply_eq_pow_mul hpA hα hu,
    E.monoidFrobenius_apply_eq_pow_mul hpB hβ (u := Units.map f.monoidHom u)
      (by simp [f.apply_monoidHom, hu, f.correction_monoidHom]),
    map_mul, map_pow, Units.coe_map]

end MonoidFrobenius

end DeltaLogStructure

end TauCeti
