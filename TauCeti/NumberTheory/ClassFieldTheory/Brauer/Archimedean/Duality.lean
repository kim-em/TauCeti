/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.CyclicTwo

import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.Hom.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Tate duality and Euler characteristic at archimedean places

For $`F = \mathbb{R}` or {name}`NumberField.InfinitePlace.Completion` of $`w` at an infinite place
$`w` and $`n \ne 0`, {forward_lean (ns := TauCeti.ClassFieldTheory)}`h2MuToBr` composed with the
Brauer invariant embeds $`H^2(G_F, \mu_n)` into $`n`-torsion of $`\mathbb{Q}/\mathbb{Z}` ($`0` if
$`w` is complex, $`2`-torsion if real) and lifts along {forward_lean}`ZMod.toRatAddCircle n` to an
injective map $`H^2(G_F, \mu_n) \to \operatorname{ZMod}(n)` of additive groups
({forward (full := TauCeti.ClassFieldTheory.realH2MuToZMod)}`realH2MuToZMod`,
{forward (full := TauCeti.ClassFieldTheory.infiniteH2MuToZMod)}`infiniteH2MuToZMod`).

Since $`\operatorname{Gal}(\mathbb{R}^s/\mathbb{R})` has order $`2` and conjugation inverts $`\mu_n`
({forward (full := TauCeti.ClassFieldTheory.smul_kummerCoeff_real_eq_neg)}`smul_kummerCoeff_real_eq_neg`,
{forward (full := TauCeti.ClassFieldTheory.smul_kummerCoeff_completion_eq_neg)}`smul_kummerCoeff_completion_eq_neg`),
the cup-product duality for cyclic groups of order two yields:
* *Archimedean local Tate duality in degree one:* for finite discrete $`A` killed by $`n`,
  {name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` and
  {forward (full := TauCeti.ClassFieldTheory.realTatePairing)}`realTatePairing` /
  {forward (full := TauCeti.ClassFieldTheory.infiniteTatePairing)}`infiniteTatePairing` are
  bijective.
* *Archimedean local Euler characteristic:* for any topological $`A` killed by $`n`,
  $`\operatorname{card}(A)^{\operatorname{mult}(w)} \cdot \operatorname{card}(H^1(G_w, A)) = \operatorname{card}(A^{G_w}) \cdot \operatorname{card}((A')^{G_w})`.

## References

* J. Tate, _Duality theorems in Galois cohomology over number fields_, ICM (1962), 288–295.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Theorem 2.13.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.2.17).
-/

public noncomputable section

open NumberField NumberField.InfinitePlace TauCeti ContCohomology

namespace TauCeti.ClassFieldTheory

section BrInvLift

variable {F : Type*} [Field F] (n : ℕ) [NeZero n]

private theorem exists_toRatAddCircle_eq_brInv (inv : Br F →+ AddCircle (1 : ℚ))
    (x : continuousCohomology 2 (muNRep n F)) :
    inv (h2MuToBr n F x) ∈ Set.range (ZMod.toRatAddCircle n) :=
  ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n <| by
    rw [← map_nsmul, nsmul_h2MuToBr n F x, map_zero]

private def h2MuToZModOfBrInv (inv : Br F →+ AddCircle (1 : ℚ)) :
    continuousCohomology 2 (muNRep n F) →+ ZMod n :=
  ((AddMonoidHom.existsUnique_comp_eq_iff_of_injective (inv.comp (h2MuToBr n F))
    (ZMod.toRatAddCircle n) (ZMod.toRatAddCircle_injective n)).mpr
    (exists_toRatAddCircle_eq_brInv n inv)).exists.choose

private theorem toRatAddCircle_h2MuToZModOfBrInv (inv : Br F →+ AddCircle (1 : ℚ))
    (x : continuousCohomology 2 (muNRep n F)) :
    ZMod.toRatAddCircle n (h2MuToZModOfBrInv n inv x) = inv (h2MuToBr n F x) :=
  DFunLike.congr_fun
    ((AddMonoidHom.existsUnique_comp_eq_iff_of_injective (inv.comp (h2MuToBr n F))
      (ZMod.toRatAddCircle n) (ZMod.toRatAddCircle_injective n)).mpr
      (exists_toRatAddCircle_eq_brInv n inv)).exists.choose_spec x

private theorem h2MuToZModOfBrInv_injective (hn : IsUnit (n : F))
    {inv : Br F →+ AddCircle (1 : ℚ)} (hinv : Function.Injective inv) :
    Function.Injective (h2MuToZModOfBrInv n inv) := fun x y hxy =>
  h2MuToBr_injective n F hn <| hinv <| by
    rw [← toRatAddCircle_h2MuToZModOfBrInv n inv x, ← toRatAddCircle_h2MuToZModOfBrInv n inv y, hxy]

private theorem two_nsmul_h2MuToZModOfBrInv {inv : Br F →+ AddCircle (1 : ℚ)}
    (h2 : inv.range ≤ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ))
    (x : continuousCohomology 2 (muNRep n F)) : 2 • h2MuToZModOfBrInv n inv x = 0 :=
  ZMod.toRatAddCircle_injective n <| by
    rw [map_nsmul, toRatAddCircle_h2MuToZModOfBrInv,
      AddSubgroup.torsionBy.nsmul_iff.mp (h2 ⟨_, rfl⟩), map_zero]

end BrInvLift

section RealInvariant

variable (n : ℕ) [NeZero n]

/-- *The normalized real invariant on $`H^2(G_{\mathbb{R}}, \mu_n)`*, valued in {lean}`ZMod n`. -/
def realH2MuToZMod : continuousCohomology 2 (muNRep n ℝ) →+ ZMod n :=
  h2MuToZModOfBrInv n realInv

/-- Embedding {name}`realH2MuToZMod` into $`\mathbb{Q}/\mathbb{Z}` recovers the real Brauer
invariant. -/
@[simp]
theorem toRatAddCircle_realH2MuToZMod (x : continuousCohomology 2 (muNRep n ℝ)) :
    ZMod.toRatAddCircle n (realH2MuToZMod n x) = realInv (h2MuToBr n ℝ x) :=
  toRatAddCircle_h2MuToZModOfBrInv n realInv x

/-- {lean}`realH2MuToZMod n x = z` iff the real Brauer invariant of {lean}`x` is the image of
{lean}`z` in $`\mathbb{Q}/\mathbb{Z}`. -/
theorem realH2MuToZMod_eq_iff (x : continuousCohomology 2 (muNRep n ℝ)) (z : ZMod n) :
    realH2MuToZMod n x = z ↔ realInv (h2MuToBr n ℝ x) = ZMod.toRatAddCircle n z := by
  rw [← (ZMod.toRatAddCircle_injective n).eq_iff, toRatAddCircle_realH2MuToZMod]

/-- *The real roots-of-unity invariant into {lean}`ZMod n` is injective* for every nonzero
{lean}`n`. -/
theorem realH2MuToZMod_injective : Function.Injective (realH2MuToZMod n) :=
  h2MuToZModOfBrInv_injective n (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n)) realInv_injective

/-- {name}`realH2MuToZMod` vanishes exactly when its cohomology class vanishes. -/
@[simp]
theorem realH2MuToZMod_eq_zero_iff (x : continuousCohomology 2 (muNRep n ℝ)) :
    realH2MuToZMod n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (realH2MuToZMod_injective n)

/-- Every value of {name}`realH2MuToZMod` is $`2`-torsion in {lean}`ZMod n`. -/
theorem two_nsmul_realH2MuToZMod_eq_zero (x : continuousCohomology 2 (muNRep n ℝ)) :
    2 • realH2MuToZMod n x = 0 :=
  two_nsmul_h2MuToZModOfBrInv n (SetLike.coe_subset_coe.mp range_realInv.le) x

end RealInvariant

section InfiniteInvariant

variable {K : Type*} [Field K] (w : InfinitePlace K) (n : ℕ) [NeZero n]

/-- *The normalized archimedean invariant on $`H^2(G_{K_w}, \mu_n)`*, valued in {lean}`ZMod n`. -/
def infiniteH2MuToZMod : continuousCohomology 2 (muNRep n w.Completion) →+ ZMod n :=
  h2MuToZModOfBrInv n (infiniteInvMap w)

/-- Embedding {name}`infiniteH2MuToZMod` into $`\mathbb{Q}/\mathbb{Z}` recovers the archimedean
Brauer invariant. -/
@[simp]
theorem toRatAddCircle_infiniteH2MuToZMod (x : continuousCohomology 2 (muNRep n w.Completion)) :
    ZMod.toRatAddCircle n (infiniteH2MuToZMod w n x) =
      infiniteInvMap w (h2MuToBr n w.Completion x) :=
  toRatAddCircle_h2MuToZModOfBrInv n (infiniteInvMap w) x

/-- {lean}`infiniteH2MuToZMod w n x = z` iff the archimedean Brauer invariant of {lean}`x` is the
image of {lean}`z` in $`\mathbb{Q}/\mathbb{Z}`. -/
theorem infiniteH2MuToZMod_eq_iff (x : continuousCohomology 2 (muNRep n w.Completion))
    (z : ZMod n) : infiniteH2MuToZMod w n x = z ↔
      infiniteInvMap w (h2MuToBr n w.Completion x) = ZMod.toRatAddCircle n z := by
  rw [← (ZMod.toRatAddCircle_injective n).eq_iff, toRatAddCircle_infiniteH2MuToZMod]

/-- *The archimedean roots-of-unity invariant into {lean}`ZMod n` is injective* at every {lean}`w`.
-/
theorem infiniteH2MuToZMod_injective : Function.Injective (infiniteH2MuToZMod w n) :=
  h2MuToZModOfBrInv_injective n (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))
    (infiniteInvMap_injective w)

/-- {name}`infiniteH2MuToZMod` vanishes exactly when its cohomology class vanishes. -/
@[simp]
theorem infiniteH2MuToZMod_eq_zero_iff (x : continuousCohomology 2 (muNRep n w.Completion)) :
    infiniteH2MuToZMod w n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (infiniteH2MuToZMod_injective w n)

/-- At a complex place, {name}`infiniteH2MuToZMod` is the zero homomorphism. -/
@[simp]
theorem infiniteH2MuToZMod_of_isComplex (hw : w.IsComplex) : infiniteH2MuToZMod w n = 0 := by
  ext x
  exact ZMod.toRatAddCircle_injective n (by simp [hw])

/-- Every value of {name}`infiniteH2MuToZMod` is $`2`-torsion in {lean}`ZMod n`. -/
theorem two_nsmul_infiniteH2MuToZMod_eq_zero (x : continuousCohomology 2 (muNRep n w.Completion)) :
    2 • infiniteH2MuToZMod w n x = 0 := by
  rcases w.isReal_or_isComplex with hw | hw
  · exact two_nsmul_h2MuToZModOfBrInv n
      (SetLike.coe_subset_coe.mp (range_infiniteInvMap_of_isReal w hw).le) x
  · simp [hw]

end InfiniteInvariant

private theorem smul_kummerCoeff_eq_neg_iff {F : Type*} [Field F] {n : ℕ}
    (g : AbsoluteGaloisGroup F) (y : KummerCoeff F n) :
    g • y = -y ↔
      g (((y.toMul : rootsOfUnity n (SeparableClosure F)) : (SeparableClosure F)ˣ) :
        SeparableClosure F) =
      (((y.toMul : rootsOfUnity n (SeparableClosure F)) : (SeparableClosure F)ˣ) :
        SeparableClosure F)⁻¹ := by
  rw [← Additive.toMul.injective.eq_iff, Subtype.ext_iff, Units.ext_iff]
  simp [AlgEquiv.smul_units_def]

private theorem smul_kummerCoeff_congr_eq_neg {F L : Type*} [Field F] [Field L] (e : F ≃+* L)
    {n : ℕ} (hF : ∀ g : AbsoluteGaloisGroup F, g ≠ 1 → ∀ y : KummerCoeff F n, g • y = -y)
    {g : AbsoluteGaloisGroup L} (hg : g ≠ 1) (y : KummerCoeff L n) : g • y = -y := by
  have hg' : e.absoluteGaloisGroupCongr g ≠ 1 := fun h =>
    hg (e.absoluteGaloisGroupCongr.injective (h.trans (map_one _).symm))
  let u : (SeparableClosure L)ˣ := (y.toMul : rootsOfUnity n (SeparableClosure L))
  let uF : (SeparableClosure F)ˣ := Units.map e.separableClosureCongr.toRingHom.toMonoidHom u
  have huF : uF ∈ rootsOfUnity n (SeparableClosure F) :=
    (mem_rootsOfUnity n uF).mpr
        (by rw [← map_pow, (mem_rootsOfUnity n u).mp y.toMul.property, map_one])
  have hval := (smul_kummerCoeff_eq_neg_iff (e.absoluteGaloisGroupCongr g)
    (Additive.ofMul ⟨uF, huF⟩)).mp (hF _ hg' (Additive.ofMul ⟨uF, huF⟩))
  rw [smul_kummerCoeff_eq_neg_iff]
  refine e.separableClosureCongr.injective ?_
  rw [map_inv₀]
  simpa [u, uF, RingEquiv.absoluteGaloisGroupCongr_apply] using hval

/-- *At an infinite place, any nontrivial element of $`\operatorname{Gal}(K_w^s/K_w)` inverts every
root of unity.* -/
theorem smul_kummerCoeff_completion_eq_neg {K : Type*} [Field K] (w : InfinitePlace K)
    {n : ℕ} [NeZero n] {g : AbsoluteGaloisGroup w.Completion} (hg : g ≠ 1)
    (y : KummerCoeff w.Completion n) : g • y = -y := by
  set σ : Gal(AlgebraicClosure w.Completion/w.Completion) :=
    (absoluteGaloisGroupRestrictEquiv w.Completion).symm g
  have hσ : σ ≠ 1 := fun h => hg <|
    (absoluteGaloisGroupRestrictEquiv w.Completion).symm.injective (h.trans (map_one _).symm)
  let u : (SeparableClosure w.Completion)ˣ :=
    (y.toMul : rootsOfUnity n (SeparableClosure w.Completion))
  have hz : ((u : SeparableClosure w.Completion) : AlgebraicClosure w.Completion) ^ n = 1 := by
    have hu : (u : SeparableClosure w.Completion) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n u).mp y.toMul.property, Units.val_one]
    exact_mod_cast hu
  have hinv := fieldAbsoluteGaloisGroup_apply_eq_inv w hσ (NeZero.ne n) hz
  rw [absoluteGaloisGroupRestrictEquiv_symm_apply_coe] at hinv
  exact (smul_kummerCoeff_eq_neg_iff _ _).mpr (Subtype.ext hinv)

/-- *Complex conjugation inverts every root of unity* in {lean}`KummerCoeff ℝ n`. -/
theorem smul_kummerCoeff_real_eq_neg {n : ℕ} [NeZero n] {g : AbsoluteGaloisGroup ℝ} (hg : g ≠ 1)
    (y : KummerCoeff ℝ n) : g • y = -y :=
  smul_kummerCoeff_congr_eq_neg (Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
    (fun _ h => smul_kummerCoeff_completion_eq_neg Rat.infinitePlace h) hg y

local notation "Gal" => AbsoluteGaloisGroup

section AbstractFieldDuality

variable {F : Type*} [Field F] (A : Type*) [AddCommGroup A] [TopologicalSpace A]
  [DiscreteTopology A] [DistribMulAction (Gal F) A] [ContinuousSMul (Gal F) A] [Finite A]

private def tatePairingOfH2MuHom {n : ℕ} (ι : continuousCohomology 2 (muNRep n F) →+ ZMod n) :
    H1 (Gal F) A →+ H1 (Gal F) (InternalHom (Gal F) A (KummerCoeff F n)) →+ ZMod n :=
  (AddMonoidHom.compHom
    (ι.comp (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).toAddMonoidHom)).comp
    (dualityMap1 (Gal F) A (KummerCoeff F n))

variable {A}

private theorem dualityMap1_kummerCoeff_bijective_of_natCard_eq_two_or_subsingleton
    (hG : Nat.card (Gal F) = 2 ∨ Subsingleton (Gal F)) {n : ℕ} [NeZero n] (hn : IsUnit (n : F))
    (hA : ∀ a : A, n • a = 0) (hneg : ∀ g : Gal F, g ≠ 1 → ∀ y : KummerCoeff F n, g • y = -y) :
    Function.Bijective (dualityMap1 (Gal F) A (KummerCoeff F n)) :=
  hG.elim
    (fun h2 => dualityMap1_bijective_of_natCard_eq_two h2 (kummerCoeffAddEquivZMod hn) hA hneg)
    (fun hsub => by have := hsub; exact dualityMap1_bijective_of_subsingleton)

private theorem tatePairingOfH2MuHom_bijective_of_natCard_eq_two_or_subsingleton
    (hG : Nat.card (Gal F) = 2 ∨ Subsingleton (Gal F)) {n : ℕ} [NeZero n] (hn : IsUnit (n : F))
    {ι : continuousCohomology 2 (muNRep n F) →+ ZMod n} (hι : Function.Injective ι)
    (hA : ∀ a : A, n • a = 0) (hneg : ∀ g : Gal F, g ≠ 1 → ∀ y : KummerCoeff F n, g • y = -y) :
    Function.Bijective (tatePairingOfH2MuHom A ι) :=
  hG.elim
    (fun h2 =>
      compHom_comp_dualityMap1_bijective_of_natCard_eq_two h2 (kummerCoeffAddEquivZMod hn) hA hneg
        (ι := ι.comp (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).toAddMonoidHom)
        (hι.comp (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).injective))
    (fun hsub => by have := hsub; exact compHom_comp_dualityMap1_bijective_of_subsingleton _)

end AbstractFieldDuality

section RealDuality

/-- Every class in $`H^1(G_{\mathbb{R}}, A)` is $`2`-torsion. -/
theorem two_nsmul_H1_eq_zero_real {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (Gal ℝ) A] [ContinuousSMul (Gal ℝ) A]
    (x : H1 (Gal ℝ) A) : 2 • x = 0 :=
  natCard_absoluteGaloisGroup_real ▸ natCard_nsmul_H1_eq_zero x

/-- *Real local Euler characteristic in degree one* ($`0 = 0` when {lean}`A` is infinite). -/
theorem natCard_mul_natCard_H1_real {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (Gal ℝ) A] [ContinuousSMul (Gal ℝ) A]
    {n : ℕ} [NeZero n] (hA : ∀ a : A, n • a = 0) :
    Nat.card A * Nat.card (H1 (Gal ℝ) A) =
      Nat.card (H0 (Gal ℝ) A) * Nat.card (H0 (Gal ℝ) (InternalHom (Gal ℝ) A (KummerCoeff ℝ n))) :=
  natCard_mul_natCard_H1_of_natCard_eq_two natCard_absoluteGaloisGroup_real
    (kummerCoeffAddEquivZMod (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))) hA
    (fun _ hg => smul_kummerCoeff_real_eq_neg hg)

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (Gal ℝ) A] [ContinuousSMul (Gal ℝ) A] [Finite A]

/-- *Tate's degree-one local pairing over $`\mathbb{R}`*, valued in {lean}`ZMod n`. -/
def realTatePairing (n : ℕ) [NeZero n] :
    H1 (Gal ℝ) A →+ H1 (Gal ℝ) (InternalHom (Gal ℝ) A (KummerCoeff ℝ n)) →+ ZMod n :=
  tatePairingOfH2MuHom A (realH2MuToZMod n)

/-- {name}`realTatePairing` evaluates {name}`dualityMap1` and applies {name}`realH2MuToZMod`. -/
@[simp]
theorem realTatePairing_apply (n : ℕ) [NeZero n] (x : H1 (Gal ℝ) A)
    (y : H1 (Gal ℝ) (InternalHom (Gal ℝ) A (KummerCoeff ℝ n))) :
    realTatePairing A n x y =
      realH2MuToZMod n
        (galRepOfModuleH2Equiv (ZMod n) ℝ (KummerCoeff ℝ n)
          (dualityMap1 (Gal ℝ) A (KummerCoeff ℝ n) x y)) :=
  (rfl)

/-- Embedded into $`\mathbb{Q}/\mathbb{Z}`, {name}`realTatePairing` is the real Brauer invariant of
the cup product. -/
theorem toRatAddCircle_realTatePairing (n : ℕ) [NeZero n] (x : H1 (Gal ℝ) A)
    (y : H1 (Gal ℝ) (InternalHom (Gal ℝ) A (KummerCoeff ℝ n))) :
    ZMod.toRatAddCircle n (realTatePairing A n x y) = realInv (h2MuToBr n ℝ
      (galRepOfModuleH2Equiv (ZMod n) ℝ (KummerCoeff ℝ n)
        (dualityMap1 (Gal ℝ) A (KummerCoeff ℝ n) x y))) :=
  toRatAddCircle_realH2MuToZMod n _

variable {A} {n : ℕ} [NeZero n]

/-- Over $`\mathbb{R}`, $`H^1(G_{\mathbb{R}}, A)` and
$`H^1(G_{\mathbb{R}}, \operatorname{Hom}(A, \mu_n))` have equal cardinality. -/
theorem natCard_H1_internalHom_kummerCoeff_real (hA : ∀ a : A, n • a = 0) :
    Nat.card (H1 (Gal ℝ) (InternalHom (Gal ℝ) A (KummerCoeff ℝ n))) = Nat.card (H1 (Gal ℝ) A) :=
  natCard_H1_internalHom_eq_of_natCard_eq_two natCard_absoluteGaloisGroup_real
    (kummerCoeffAddEquivZMod (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))) hA
    (fun _ hg => smul_kummerCoeff_real_eq_neg hg)

/-- *Real local Tate duality in degree one (cohomological target).* -/
theorem dualityMap1_kummerCoeff_real_bijective (hA : ∀ a : A, n • a = 0) :
    Function.Bijective (dualityMap1 (Gal ℝ) A (KummerCoeff ℝ n)) :=
  dualityMap1_kummerCoeff_bijective_of_natCard_eq_two_or_subsingleton
    (Or.inl natCard_absoluteGaloisGroup_real)
    (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n)) hA (fun _ hg => smul_kummerCoeff_real_eq_neg hg)

/-- *Real local Tate duality in degree one ($`\mathbb{Z}/n` target).* -/
theorem realTatePairing_bijective (hA : ∀ a : A, n • a = 0) :
    Function.Bijective (realTatePairing A n) :=
  tatePairingOfH2MuHom_bijective_of_natCard_eq_two_or_subsingleton
    (Or.inl natCard_absoluteGaloisGroup_real) (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))
    (realH2MuToZMod_injective n) hA (fun _ hg => smul_kummerCoeff_real_eq_neg hg)

end RealDuality

section InfiniteDuality

variable {K : Type*} [Field K] (w : InfinitePlace K)

private theorem natCard_eq_two_or_subsingleton_completion :
    Nat.card (Gal w.Completion) = 2 ∨ Subsingleton (Gal w.Completion) :=
  w.isReal_or_isComplex.imp (natCard_absoluteGaloisGroup_of_isReal w)
    (subsingleton_absoluteGaloisGroup_of_isComplex w)

/-- At any infinite place {lean}`w`, every class in $`H^1(G_{K_w}, A)` is $`2`-torsion. -/
theorem two_nsmul_H1_eq_zero_completion {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (Gal w.Completion) A]
    [ContinuousSMul (Gal w.Completion) A] (x : H1 (Gal w.Completion) A) : 2 • x = 0 := by
  rcases natCard_eq_two_or_subsingleton_completion w with h2 | _
  · exact h2 ▸ natCard_nsmul_H1_eq_zero x
  · have := subsingleton_H1_of_subsingleton (Gal w.Completion) A
    exact Subsingleton.elim _ _

/-- *Archimedean local Euler characteristic in degree one* ($`0 = 0` when {lean}`A` is infinite). -/
theorem natCard_pow_mult_mul_natCard_H1_completion {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction (Gal w.Completion) A]
    [ContinuousSMul (Gal w.Completion) A] {n : ℕ} [NeZero n] (hA : ∀ a : A, n • a = 0) :
    Nat.card A ^ w.mult * Nat.card (H1 (Gal w.Completion) A) =
      Nat.card (H0 (Gal w.Completion) A) *
        Nat.card (H0 (Gal w.Completion)
          (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n))) := by
  have hn : IsUnit (n : w.Completion) := isUnit_natCast_of_ne_zero ℚ (NeZero.ne n)
  rcases w.isReal_or_isComplex with hw | hw
  · rw [hw.mult_eq_one, pow_one]
    exact natCard_mul_natCard_H1_of_natCard_eq_two (natCard_absoluteGaloisGroup_of_isReal w hw)
      (kummerCoeffAddEquivZMod hn) hA (fun _ hg => smul_kummerCoeff_completion_eq_neg w hg)
  · have := subsingleton_absoluteGaloisGroup_of_isComplex w hw
    rw [hw.mult_eq_two]
    exact natCard_sq_mul_natCard_H1_of_subsingleton (kummerCoeffAddEquivZMod hn) hA

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (Gal w.Completion) A] [ContinuousSMul (Gal w.Completion) A] [Finite A]

/-- *Tate's degree-one local pairing at an infinite place {lean}`w`*, valued in {lean}`ZMod n`. -/
def infiniteTatePairing (n : ℕ) [NeZero n] : H1 (Gal w.Completion) A →+
    H1 (Gal w.Completion) (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n)) →+
      ZMod n :=
  tatePairingOfH2MuHom A (infiniteH2MuToZMod w n)

/-- {name}`infiniteTatePairing` evaluates {name}`dualityMap1` and applies
{lean}`infiniteH2MuToZMod w n`. -/
@[simp]
theorem infiniteTatePairing_apply (n : ℕ) [NeZero n] (x : H1 (Gal w.Completion) A)
    (y : H1 (Gal w.Completion) (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n))) :
    infiniteTatePairing w A n x y = infiniteH2MuToZMod w n
      (galRepOfModuleH2Equiv (ZMod n) w.Completion (KummerCoeff w.Completion n)
        (dualityMap1 (Gal w.Completion) A (KummerCoeff w.Completion n) x y)) :=
  (rfl)

/-- In $`\mathbb{Q}/\mathbb{Z}`, {name}`infiniteTatePairing` is the archimedean Brauer invariant of
the cup product. -/
theorem toRatAddCircle_infiniteTatePairing (n : ℕ) [NeZero n] (x : H1 (Gal w.Completion) A)
    (y : H1 (Gal w.Completion) (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n))) :
    ZMod.toRatAddCircle n (infiniteTatePairing w A n x y) = infiniteInvMap w (h2MuToBr n
      w.Completion (galRepOfModuleH2Equiv (ZMod n) w.Completion (KummerCoeff w.Completion n)
        (dualityMap1 (Gal w.Completion) A (KummerCoeff w.Completion n) x y))) :=
  toRatAddCircle_infiniteH2MuToZMod w n _

/-- At a complex place, {name}`infiniteTatePairing` is the zero homomorphism. -/
@[simp]
theorem infiniteTatePairing_of_isComplex (hw : w.IsComplex) (n : ℕ) [NeZero n] :
    infiniteTatePairing w A n = 0 := by
  ext x y; simp [hw]

variable {A} {n : ℕ} [NeZero n]

/-- At any infinite place {lean}`w`,
$`\#H^1(G_{K_w}, \operatorname{Hom}(A, \mu_n)) = \#H^1(G_{K_w}, A)`. -/
theorem natCard_H1_internalHom_kummerCoeff_completion (hA : ∀ a : A, n • a = 0) :
    Nat.card (H1 (Gal w.Completion)
      (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n))) =
      Nat.card (H1 (Gal w.Completion) A) := by
  rcases natCard_eq_two_or_subsingleton_completion w with h2 | _
  · exact natCard_H1_internalHom_eq_of_natCard_eq_two h2
      (kummerCoeffAddEquivZMod (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))) hA
      (fun _ hg => smul_kummerCoeff_completion_eq_neg w hg)
  · have h1 := subsingleton_H1_of_subsingleton (Gal w.Completion) A
    have h2 := subsingleton_H1_of_subsingleton (Gal w.Completion)
      (InternalHom (Gal w.Completion) A (KummerCoeff w.Completion n))
    exact (Nat.card_eq_one_iff_unique.mpr ⟨h2, ⟨0⟩⟩).trans
      (Nat.card_eq_one_iff_unique.mpr ⟨h1, ⟨0⟩⟩).symm

/-- *Archimedean local Tate duality in degree one (cohomological target).* -/
theorem dualityMap1_kummerCoeff_completion_bijective (hA : ∀ a : A, n • a = 0) :
    Function.Bijective (dualityMap1 (Gal w.Completion) A (KummerCoeff w.Completion n)) :=
  dualityMap1_kummerCoeff_bijective_of_natCard_eq_two_or_subsingleton
    (natCard_eq_two_or_subsingleton_completion w) (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n)) hA
    (fun _ hg => smul_kummerCoeff_completion_eq_neg w hg)

/-- *Archimedean local Tate duality in degree one ($`\mathbb{Z}/n` target).* -/
theorem infiniteTatePairing_bijective (hA : ∀ a : A, n • a = 0) :
    Function.Bijective (infiniteTatePairing w A n) :=
  tatePairingOfH2MuHom_bijective_of_natCard_eq_two_or_subsingleton
    (natCard_eq_two_or_subsingleton_completion w) (isUnit_natCast_of_ne_zero ℚ (NeZero.ne n))
    (infiniteH2MuToZMod_injective w n) hA (fun _ hg => smul_kummerCoeff_completion_eq_neg w hg)

end InfiniteDuality

end TauCeti.ClassFieldTheory
