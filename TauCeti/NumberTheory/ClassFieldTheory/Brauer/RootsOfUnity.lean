/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The local invariant on roots-of-unity cohomology

For a nonarchimedean local field $`F` and an exponent $`n` invertible in $`F`, the Kummer
coefficient map identifies $`H^2(F, \mu_n)` with the $`n`-torsion of the Brauer group. The local
invariant $`\operatorname{invMap}(F)`, normalized by arithmetic Frobenius, therefore identifies it
with the $`n`-torsion of $`\mathbb{Q}/\mathbb{Z}`. The class of invariant $`1/n` determines the
normalized equivalence
$`\operatorname{h2MuEquivZMod}(F, hn) : H^2(F, \mu_n) \simeq_{+} \operatorname{ZMod}(n)`.

The normalization is characterized by
{forward (full := TauCeti.ClassFieldTheory.toRatAddCircle_h2MuEquivZMod)}`toRatAddCircle_h2MuEquivZMod`:
a class whose image in the Brauer group has invariant $`k/n` maps to $`k`. In particular, the
inverse image of $`1` has Brauer invariant $`1/n`. This is the degree-two identification used after
taking the cup product of two Kummer classes in the cohomological local symbol.

Only invertibility in the field is required, not in its valuation ring. Thus in characteristic zero
the construction works for every nonzero $`n`, including exponents divisible by the residue
characteristic
({forward (full := TauCeti.ClassFieldTheory.h2MuEquivZMod_mixed)}`h2MuEquivZMod_mixed`).

An isomorphism of coefficient objects $`e : \mu_n \cong T` transports the invariant to
$`\operatorname{h2EquivZModOfMuNRepIso}(F, hn, e) : H^2(F, T) \simeq_{+} \operatorname{ZMod}(n)`.
When $`F` contains a primitive $`n`th root of unity $`\zeta`, the root identifies the trivial
coefficients $`\mathbb{Z}/n` with $`\mu_n`, and
$`\operatorname{h2FpEquivZMod}(h\zeta) : H^2(F, \mathbb{Z}/n) \simeq_{+} \operatorname{ZMod}(n)` is
the transported invariant. In particular $`H^2(F, \mathbb{Z}/n)` then has exactly $`n` elements.

## Main definitions

* {forward (full := TauCeti.ClassFieldTheory.h2MuEquivZMod)}`h2MuEquivZMod`: the normalized
  identification $`H^2(F, \mu_n) \simeq_{+} \operatorname{ZMod}(n)`.
* {forward (full := TauCeti.ClassFieldTheory.explicitH2MuEquivZMod)}`explicitH2MuEquivZMod`: the
  normalized identification $`H^2(G_F, \mu_n) \simeq_{+} \operatorname{ZMod}(n)` on explicit
  degree-two cohomology classes
  ($`\operatorname{H2}(\operatorname{AbsoluteGaloisGroup}(F), \operatorname{KummerCoeff}(F, n))`).
* {forward (full := TauCeti.ClassFieldTheory.h2EquivZModOfMuNRepIso)}`h2EquivZModOfMuNRepIso`: its
  transport $`H^2(F, T) \simeq_{+} \operatorname{ZMod}(n)` along a coefficient isomorphism
  $`\mu_n \cong T`.
* {forward (full := TauCeti.ClassFieldTheory.h2FpEquivZMod)}`h2FpEquivZMod`: the normalized
  identification $`H^2(F, \mathbb{Z}/n) \simeq_{+} \operatorname{ZMod}(n)` with trivial
  coefficients, given a primitive $`n`th root of unity in $`F`.

## Main results

* {forward (full := TauCeti.ClassFieldTheory.range_invMap_comp_h2MuToBr)}`range_invMap_comp_h2MuToBr`:
  the Kummer classes have precisely the $`n`-torsion invariants.
* {forward (full := TauCeti.ClassFieldTheory.toRatAddCircle_h2MuEquivZMod)}`toRatAddCircle_h2MuEquivZMod`,
  {forward (full := TauCeti.ClassFieldTheory.toRatAddCircle_explicitH2MuEquivZMod)}`toRatAddCircle_explicitH2MuEquivZMod`:
  the forward identifications respect the Brauer invariant.
* {forward (full := TauCeti.ClassFieldTheory.invMap_h2MuToBr_h2MuEquivZMod_symm)}`invMap_h2MuToBr_h2MuEquivZMod_symm`:
  the inverse has the prescribed Brauer invariant.
* {forward (full := TauCeti.ClassFieldTheory.h2MuEquivZMod_eq_iff)}`h2MuEquivZMod_eq_iff`: the
  invariant characterizes each residue.
* {forward (full := TauCeti.ClassFieldTheory.h2MuEquivZMod_mixed)}`h2MuEquivZMod_mixed`: the
  identification exists for every nonzero exponent in characteristic zero.
* {forward (full := TauCeti.ClassFieldTheory.toRatAddCircle_h2FpEquivZMod)}`toRatAddCircle_h2FpEquivZMod`,
  {forward (full := TauCeti.ClassFieldTheory.h2FpEquivZMod_eq_iff)}`h2FpEquivZMod_eq_iff`: the
  normalization with trivial coefficients.
* {forward (full := TauCeti.ClassFieldTheory.natCard_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot)}`natCard_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot`:
  $`H^2(F, \mathbb{Z}/n)` has $`n` elements.
* {forward (full := TauCeti.ClassFieldTheory.finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot)}`finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot`:
  $`H^2(F, \mathbb{Z}/n)` has rank one over $`\mathbb{Z}/n` when $`1 < n`.

## References

* J.-P. Serre, _Local Fields_, Chapter XIII, §3 and Chapter XIV, §2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1).
-/

public section
noncomputable section

namespace TauCeti.ClassFieldTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The local invariants of roots-of-unity cohomology are exactly the {lean}`n`-torsion of
$`\mathbb{Q}/\mathbb{Z}`, when {lean}`n` is invertible in the field. -/
theorem range_invMap_comp_h2MuToBr (hn : IsUnit (n : F)) :
    ((invMap F).toAddMonoidHom.comp (h2MuToBr n F)).range =
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      ← map_nsmul, (h2MuToBr_range n F hn _).mp ⟨y, rfl⟩, map_zero]
  · intro hx
    have hz : n • (invMap F).symm x = 0 := by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp hx, map_zero]
    obtain ⟨y, hy⟩ := (h2MuToBr_range n F hn _).mpr hz
    exact ⟨y, by simp [hy]⟩

/-- The normalized local invariant $`H^2(F, \mu_n) \simeq_{+} \mathbb{Z}/n`, for {lean}`n`
invertible in the field. It sends a class of Brauer invariant $`k/n` to $`k`. -/
def h2MuEquivZMod (hn : IsUnit (n : F)) :
    continuousCohomology 2 (muNRep n F) ≃+ ZMod n :=
  letI : NeZero (n : F) := ⟨hn.ne_zero⟩
  let f := (invMap F).toAddMonoidHom.comp (h2MuToBr n F)
  let hf : Function.Injective f := (invMap F).injective.comp (h2MuToBr_injective n F hn)
  let hr : Set.range f = (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) : Set _) := by
    rw [← AddMonoidHom.coe_range, range_invMap_comp_h2MuToBr F hn]
  let hu := (AddCircle.existsUnique_apply_eq_coe_period_div (1 : ℚ) hf hr).exists
  (AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy (1 : ℚ)
    (NeZero.pos_of_neZero_natCast F) hf hr hu.choose_spec).symm

/-- The degree-two invariant followed by $`k \mapsto k/n` is the Brauer invariant of the Kummer
coefficient image. This characterizes its arithmetic normalization. -/
@[simp]
theorem toRatAddCircle_h2MuEquivZMod (hn : IsUnit (n : F))
    (x : continuousCohomology 2 (muNRep n F)) :
    ZMod.toRatAddCircle n (h2MuEquivZMod F hn x) = invMap F (h2MuToBr n F x) := by
  have : NeZero (n : F) := ⟨hn.ne_zero⟩
  let f := (invMap F).toAddMonoidHom.comp (h2MuToBr n F)
  have hf : Function.Injective f := (invMap F).injective.comp (h2MuToBr_injective n F hn)
  have hr : Set.range f = (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) : Set _) := by
    rw [← AddMonoidHom.coe_range, range_invMap_comp_h2MuToBr F hn]
  let hu := (AddCircle.existsUnique_apply_eq_coe_period_div (1 : ℚ) hf hr).exists
  let e := AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy (1 : ℚ)
    (NeZero.pos_of_neZero_natCast F) hf hr hu.choose_spec
  have hgen : invMap F (h2MuToBr n F hu.choose) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
    simpa only [f, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] using hu.choose_spec
  have he (z : ZMod n) :
      invMap F (h2MuToBr n F (e z)) = ZMod.toRatAddCircle n z := by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
    rw [AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy_apply_intCast,
      map_zsmul, map_zsmul]
    rw [hgen, ZMod.toRatAddCircle_intCast, ← AddCircle.coe_zsmul]
    congr 1
    simp [zsmul_eq_mul, div_eq_mul_inv]
  simpa only [AddEquiv.apply_symm_apply, h2MuEquivZMod, e, f] using (he (e.symm x)).symm

/-- The inverse degree-two identification has the prescribed Brauer invariant. For an integer
residue $`k`, the right side is the class of $`k/n` in $`\mathbb{Q}/\mathbb{Z}`. -/
@[simp]
theorem invMap_h2MuToBr_h2MuEquivZMod_symm (hn : IsUnit (n : F)) (z : ZMod n) :
    invMap F (h2MuToBr n F ((h2MuEquivZMod F hn).symm z)) = ZMod.toRatAddCircle n z := by
  rw [← toRatAddCircle_h2MuEquivZMod F hn, AddEquiv.apply_symm_apply]

/-- A roots-of-unity cohomology class maps to a residue exactly when its Brauer invariant is
that residue's rational-circle image. -/
theorem h2MuEquivZMod_eq_iff (hn : IsUnit (n : F))
    (x : continuousCohomology 2 (muNRep n F)) (z : ZMod n) :
    h2MuEquivZMod F hn x = z ↔ invMap F (h2MuToBr n F x) = ZMod.toRatAddCircle n z := by
  have : NeZero (n : F) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast F
  rw [← (ZMod.toRatAddCircle_injective n).eq_iff, toRatAddCircle_h2MuEquivZMod]

/-- Roots-of-unity cohomology in degree two is $`\mathbb{Z}/n` in characteristic zero, for every
nonzero exponent. In particular this applies to finite extensions of $`\mathbb{Q}_p`, including
{lean}`n` divisible by $`p`. The witness is the normalized equivalence {name}`h2MuEquivZMod`. -/
theorem h2MuEquivZMod_mixed [CharZero F] (n : ℕ) (hn : n ≠ 0) :
    Nonempty (continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :=
  ⟨h2MuEquivZMod F (Nat.cast_ne_zero.mpr hn).isUnit⟩

/-- *The normalized local invariant on explicit $`H^2(G_F, \mu_n)`* ({lean}`KummerCoeff F n`), for
{lean}`n` invertible in {lean}`F`, obtained by composing {name}`h2MuEquivZMod` with
{name}`galRepOfModuleH2Equiv`. -/
def explicitH2MuEquivZMod (hn : IsUnit (n : F)) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (KummerCoeff F n) ≃+ ZMod n :=
  (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).trans (h2MuEquivZMod F hn)

/-- {name}`explicitH2MuEquivZMod` applies {name}`galRepOfModuleH2Equiv` before
{name}`h2MuEquivZMod`. -/
theorem explicitH2MuEquivZMod_apply (hn : IsUnit (n : F))
    (x : ContCohomology.H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    explicitH2MuEquivZMod F hn x =
      h2MuEquivZMod F hn (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n) x) :=
  (rfl)

/-- *Normalization of {name}`explicitH2MuEquivZMod` in $`\mathbb{Q}/\mathbb{Z}`*: embedding
{lean}`explicitH2MuEquivZMod F hn x` in $`\mathbb{Q}/\mathbb{Z}` via $`k \mapsto k/n` equals the
Brauer invariant of the corresponding $`H^2(F, \mu_n)` class. -/
@[simp]
theorem toRatAddCircle_explicitH2MuEquivZMod (hn : IsUnit (n : F))
    (x : ContCohomology.H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    ZMod.toRatAddCircle n (explicitH2MuEquivZMod F hn x) =
      invMap F (h2MuToBr n F (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n) x)) := by
  rw [explicitH2MuEquivZMod_apply, toRatAddCircle_h2MuEquivZMod]

/-! ### Coefficients identified with roots of unity -/

open CategoryTheory in
/-- *The local invariant on $`H^2` with coefficients identified with $`\mu_n`*: an isomorphism of
coefficient objects $`e : \mu_n \cong T` transports {name}`h2MuEquivZMod` to $`H^2(F, T)`. The
identification of coefficients is essential: an arbitrary coefficient object, such as the zero
module, need not have $`H^2` isomorphic to $`\mathbb{Z}/n`. -/
def h2EquivZModOfMuNRepIso (hn : IsUnit (n : F)) {T : GalRep n F} (e : muNRep n F ≅ T) :
    continuousCohomology 2 T ≃+ ZMod n :=
  ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (ZMod n) _ 2).mapIso
    e).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.symm.trans (h2MuEquivZMod F hn)

open CategoryTheory in
/-- The transported invariant of the image of a roots-of-unity class under the coefficient
isomorphism is its roots-of-unity invariant. -/
@[simp]
theorem h2EquivZModOfMuNRepIso_coeffMap (hn : IsUnit (n : F)) {T : GalRep n F}
    (e : muNRep n F ≅ T) (x : continuousCohomology 2 (muNRep n F)) :
    h2EquivZModOfMuNRepIso F hn e (TauCeti.ContinuousCohomology.coeffMap e.hom 2 x) =
      h2MuEquivZMod F hn x :=
  (h2MuEquivZMod F hn).congr_arg
    (((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (ZMod n) _ 2).mapIso
      e).toContinuousLinearEquiv.toLinearEquiv.symm_apply_apply x)

open CategoryTheory in
/-- The inverse transported invariant is the image under the coefficient isomorphism of the
inverse roots-of-unity invariant. -/
@[simp]
theorem h2EquivZModOfMuNRepIso_symm_apply (hn : IsUnit (n : F)) {T : GalRep n F}
    (e : muNRep n F ≅ T) (z : ZMod n) :
    (h2EquivZModOfMuNRepIso F hn e).symm z =
      TauCeti.ContinuousCohomology.coeffMap e.hom 2 ((h2MuEquivZMod F hn).symm z) := by
  rw [AddEquiv.symm_apply_eq, h2EquivZModOfMuNRepIso_coeffMap, AddEquiv.apply_symm_apply]

/-! ### Trivial coefficients -/

section TrivialFp

variable {F} [NeZero n]

/-- *The local invariant on $`H^2(F, \mathbb{Z}/n)` with trivial coefficients*, for {lean}`F`
containing a primitive {lean}`n`th root of unity {lean}`ζ`. The root identifies the trivial
coefficients $`\mathbb{Z}/n` with $`\mu_n` ({name}`muNRepIsoTrivialFp`), and {name}`h2FpEquivZMod`
is the specialization of {name}`h2EquivZModOfMuNRepIso` to that identification. -/
def h2FpEquivZMod {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    cohomFp n (Field.absoluteGaloisGroup F) 2 ≃+ ZMod n :=
  h2EquivZModOfMuNRepIso F hζ.neZero'.out.isUnit (muNRepIsoTrivialFp n F hζ)

/-- The trivial-coefficient invariant of the transport of a roots-of-unity class is its
roots-of-unity invariant. -/
@[simp]
theorem h2FpEquivZMod_muNRepCohomologyEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : continuousCohomology 2 (muNRep n F)) :
    h2FpEquivZMod hζ (muNRepCohomologyEquivTrivialFp n F hζ 2 x) =
      h2MuEquivZMod F hζ.neZero'.out.isUnit x := by
  rw [muNRepCohomologyEquivTrivialFp_apply]
  exact h2EquivZModOfMuNRepIso_coeffMap F _ (muNRepIsoTrivialFp n F hζ) x

/-- The inverse trivial-coefficient invariant is the transport of the inverse roots-of-unity
invariant. -/
@[simp]
theorem h2FpEquivZMod_symm_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (z : ZMod n) :
    (h2FpEquivZMod hζ).symm z =
      muNRepCohomologyEquivTrivialFp n F hζ 2
        ((h2MuEquivZMod F hζ.neZero'.out.isUnit).symm z) := by
  rw [muNRepCohomologyEquivTrivialFp_apply]
  exact h2EquivZModOfMuNRepIso_symm_apply F _ (muNRepIsoTrivialFp n F hζ) z

/-- *The arithmetic normalization with trivial coefficients*: a class of $`H^2(F, \mathbb{Z}/n)`
maps to $`k` exactly when the corresponding class of $`H^2(F, \mu_n)` has Brauer invariant $`k/n`.
-/
@[simp]
theorem toRatAddCircle_h2FpEquivZMod {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : cohomFp n (Field.absoluteGaloisGroup F) 2) :
    ZMod.toRatAddCircle n (h2FpEquivZMod hζ x) =
      invMap F (h2MuToBr n F ((muNRepCohomologyEquivTrivialFp n F hζ 2).symm x)) := by
  rw [← toRatAddCircle_h2MuEquivZMod F hζ.neZero'.out.isUnit,
    ← h2FpEquivZMod_muNRepCohomologyEquivTrivialFp hζ, LinearEquiv.apply_symm_apply]

/-- A class of $`H^2(F, \mathbb{Z}/n)` maps to a residue exactly when the Brauer invariant of the
corresponding class of $`H^2(F, \mu_n)` is that residue's rational-circle image. -/
theorem h2FpEquivZMod_eq_iff {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : cohomFp n (Field.absoluteGaloisGroup F) 2) (z : ZMod n) :
    h2FpEquivZMod hζ x = z ↔
      invMap F (h2MuToBr n F ((muNRepCohomologyEquivTrivialFp n F hζ 2).symm x)) =
        ZMod.toRatAddCircle n z := by
  rw [← (ZMod.toRatAddCircle_injective n).eq_iff, toRatAddCircle_h2FpEquivZMod]

/-- If {lean}`F` contains a primitive {lean}`n`th root of unity, then $`H^2(F, \mathbb{Z}/n)` with
trivial coefficients has exactly {lean}`n` elements. -/
theorem natCard_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (cohomFp n (Field.absoluteGaloisGroup F) 2) = n :=
  (Nat.card_congr (h2FpEquivZMod hζ).toEquiv).trans (Nat.card_zmod n)

omit [NeZero n] in
/-- If {lean}`F` contains a primitive {lean}`n`th root of unity with $`1 < n`, then
$`H^2(F, \mathbb{Z}/n)` with trivial coefficients is free of rank one over $`\mathbb{Z}/n`. -/
theorem finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot [Fact (1 < n)] {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank (ZMod n) (cohomFp n (Field.absoluteGaloisGroup F) 2) = 1 :=
  haveI : NeZero n := NeZero.of_gt (Fact.out : 1 < n)
  (LinearEquiv.ofBijective ((h2FpEquivZMod hζ).toAddMonoidHom.toZModLinearMap n)
    (h2FpEquivZMod hζ).bijective).finrank_eq.trans (Module.finrank_self (ZMod n))

end TrivialFp

end TauCeti.ClassFieldTheory
