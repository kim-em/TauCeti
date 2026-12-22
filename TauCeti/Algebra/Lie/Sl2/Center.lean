/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Linear
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Sl2.Killing
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Sl2.Associative
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Injective
public import TauCeti.Algebra.Polynomial.EvenComp
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of $`U(sl_2)` and linkage

The worked rank-one case of the Harish-Chandra theorem. In $`U(sl(\operatorname{Fin}(2), K))`, with
standard basis $`e = E_{01}`, $`f = E_{10}`, $`h = E_{00} - E_{11}`, the element

$`\Omega = h^2 + 2h + 4fe`

is eight times the Casimir element of the Killing form, so it is central. In the coordinate
$`t = \lambda(h)` on weights, for the base $`\{\alpha\}` selecting $`e` as positive (so
$`\rho(h) = 1`), the Harish-Chandra projection sends $`\Omega` to $`t^2 + 2t`, which is invariant
under the dot action $`t \mapsto -t - 2`, and the linear Harish-Chandra projection sends it to
$`t^2 - 1`, invariant under the Weyl group $`t \mapsto -t`. Consequently:

* two central characters agree exactly when their weights are equal or exchanged by the dot action
  (linkage), and the value on the weight $`n` is $`n(n + 2)`;
* $`\Omega` generates the centre: evaluation at $`\Omega` is an algebra isomorphism
  $`K[X] \simeq Z(U(sl_2))`.

The surjectivity of that isomorphism is the invariant theory of one variable: the Harish-Chandra
projection of a central element is a polynomial $`q(t)` with $`q(-t - 2) = q(t)`, hence a polynomial
in $`(t + 1)^2`, hence in $`t^2 + 2t`; and a central element is determined by its Harish-Chandra
projection ({name}`TauCeti.hcProjection_injective`).

## Main definitions

* {forward}`TauCeti.slTwoOmega`: the element $`\Omega` of $`U(sl_2)`, and
  {forward}`TauCeti.slTwoOmegaCenter` the same element in the centre.
* {forward}`TauCeti.slTwoCenterEquiv`: the isomorphism $`K[X] \simeq_{K\text{-alg}} Z(U(sl_2))`
  sending $`X` to $`\Omega`.

## Main results

* {forward}`TauCeti.slTwoOmega_eq_smul_casimirElement`:
  $`\Omega = 8 \cdot \operatorname{casimirElement}`.
* {forward}`TauCeti.hcProjection_slTwoOmegaCenter` and
  {forward}`TauCeti.hcProjectionLinear_slTwoOmegaCenter`: the two Harish-Chandra projections of
  $`\Omega`.
* {forward}`TauCeti.vermaCentralCharacter_slTwoOmegaCenter`: $`\chi_\lambda(\Omega) = t^2 + 2t`, and
  {forward}`TauCeti.vermaCentralCharacter_slTwoWeight_natCast`: $`\chi_n(\Omega) = n (n + 2)`.
* {forward}`TauCeti.dotAction_ofIdx_slTwoWeight`: the dot action of the simple reflection is
  $`t \mapsto -t - 2`.
* {forward}`TauCeti.vermaCentralCharacter_eq_iff_slTwoCartanGenerator`: linkage for $`sl_2`, and
  {forward}`TauCeti.subsingleton_vermaModuleHom_slTwo_of_ne`: over a field of characteristic zero,
  every homomorphism $`M(mu) \to M(\operatorname{lam})` between Verma modules of unlinked weights is
  zero, for example every homomorphism $`M(-1) \to M(1)`.
* {forward}`TauCeti.range_hcProjection_slTwoPositiveBase` and
  {forward}`TauCeti.range_hcProjectionLinear_slTwoPositiveBase`: the images $`K[t^2 + 2t]` and
  $`K[t^2]`.

## Implementation notes

The isomorphism and the images take $`K` of type {lean}`Type`, the universe in which
{name}`TauCeti.hcProjection_injective` is available; the other results hold in an arbitrary
universe. Only a field of characteristic zero is needed, not an algebraically closed one, because
the diagonal Cartan of $`sl_2` is split over every field.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §22.1 and §23.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {R : Type*} [CommRing R]

variable (R) in
/-- *The element $`\Omega = h^2 + 2h + 4fe` of $`U(sl_2)`*, where $`e = E_{01}`, $`f = E_{10}` and
$`h = E_{00} - E_{11}` are the standard basis. Over a field of characteristic zero it is $`8 \cdot`
the Casimir element ({forward}`TauCeti.slTwoOmega_eq_smul_casimirElement`) and generates the centre
({forward}`TauCeti.slTwoCenterEquiv`). -/
noncomputable def slTwoOmega : _root_.UniversalEnvelopingAlgebra R (SpecialLinear.sl (Fin 2) R) :=
  _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) *
      _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) +
    (2 : R) • _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) +
    (4 : R) • (_root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 1) *
      _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 0))

/-- The defining equation $`\Omega = h^2 + 2h + 4fe`. -/
theorem slTwoOmega_def :
    slTwoOmega R =
      _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) *
          _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) +
        (2 : R) • _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 2) +
        (4 : R) • (_root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 1) *
          _root_.UniversalEnvelopingAlgebra.ι R (slFinTwoBasis R 0)) := (rfl)

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

local notation "U" => _root_.UniversalEnvelopingAlgebra K
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι K

/-- *$`\Omega` is eight times the Casimir element* of the Killing form. -/
theorem slTwoOmega_eq_smul_casimirElement :
    slTwoOmega K = (8 : K) • casimirElement K (SpecialLinear.sl (Fin 2) K) := by
  rw [casimirElement_eq_sum (slFinTwoBasis K), killingDualBasis_slFinTwoBasis, Fin.sum_univ_three,
    slTwoOmega]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_smul, mul_smul_comm,
    sub_eq_iff_eq_add'.mp (Sl2.ι_e_mul_ι_f_sub_mul K (lie_slFinTwoBasis_zero_one K))]
  module

/-- $`\Omega` is central. -/
theorem slTwoOmega_mem_center :
    slTwoOmega K ∈ Subalgebra.center K (U (SpecialLinear.sl (Fin 2) K)) := by
  rw [slTwoOmega_eq_smul_casimirElement]
  exact Subalgebra.smul_mem _ (casimirElement_mem_center K _) _

variable (K) in
/-- $`\Omega` as an element of the centre of $`U(sl_2)`. -/
noncomputable def slTwoOmegaCenter : Subalgebra.center K (U (SpecialLinear.sl (Fin 2) K)) :=
  ⟨slTwoOmega K, slTwoOmega_mem_center⟩

/-- The element of the centre {name}`slTwoOmegaCenter` is $`\Omega`. -/
@[simp]
theorem coe_slTwoOmegaCenter :
    (slTwoOmegaCenter K : U (SpecialLinear.sl (Fin 2) K)) = slTwoOmega K := (rfl)

/-- $`f = E_{10}` lies in the negative nilradical of the positive base. -/
private theorem slFinTwoBasis_one_mem_negativeNilradical :
    slFinTwoBasis K 1 ∈ negativeNilradical (slTwoDiagonalCartan K) (slTwoPositiveBase K) := by
  let i : (LieSubalgebra.root : Finset (Weight K (slTwoDiagonalCartan K)
      (SpecialLinear.sl (Fin 2) K))) :=
    ⟨-slTwoRoot K, by simpa [LieSubalgebra.root] using slTwoRoot_isNonZero⟩
  refine mem_negativeNilradical_of_mem_rootSpace (slTwoDiagonalCartan K) (slTwoPositiveBase K)
    (α := i) ?_ ?_
  · rw [eq_reflectionPerm_slTwoRootIndex (i := i) rfl,
      reflectionPerm_self_mem_negRoots_iff_mem_posRoots]
    exact (mem_posRoots _ _ _).mpr
      (RootPairing.Base.isPos_of_mem_support slTwoRootIndex_mem_support)
  · rw [slFinTwoBasis_one]
    exact single_one_zero_mem_rootSpace_neg_slTwoRoot 1

/-- *The Cartan projection of $`\Omega`* is $`h^2 + 2h`. -/
theorem cartanProjection_slTwoOmega :
    cartanProjection (slTwoPositiveBase K) (slTwoOmega K) =
      ι (slTwoCartanGenerator K) * ι (slTwoCartanGenerator K) +
        (2 : K) • ι (slTwoCartanGenerator K) := by
  have hι : ι (slFinTwoBasis K 2) = ι ((slTwoCartanGenerator K : slTwoDiagonalCartan K) :
      SpecialLinear.sl (Fin 2) K) := by
    rw [slFinTwoBasis_two, coe_slTwoCartanGenerator]
  rw [slTwoOmega, map_add, map_add, map_smul, map_smul,
    cartanProjection_ι_mul_of_mem_negativeNilradical _ slFinTwoBasis_one_mem_negativeNilradical,
    hι, cartanProjection_ι_coe_mul, cartanProjection_ι_coe, smul_zero, add_zero]

/-- *The Harish-Chandra projection of $`\Omega`* is $`h^2 + 2h`. -/
@[simp]
theorem hcProjection_slTwoOmegaCenter :
    hcProjection (slTwoPositiveBase K) (slTwoOmegaCenter K) =
      SymmetricAlgebra.ι K _ (slTwoCartanGenerator K) ^ 2 +
        (2 : K) • SymmetricAlgebra.ι K _ (slTwoCartanGenerator K) := by
  rw [hcProjection_apply, coe_slTwoOmegaCenter, cartanProjection_slTwoOmega, map_add, map_mul,
    map_smul, UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι, sq]

/-- *The central character of $`\Omega`*: in the coordinate $`t = \lambda(h)` it is $`t^2 + 2t`. -/
@[simp]
theorem vermaCentralCharacter_slTwoOmegaCenter
    (lam : Module.Dual K (slTwoDiagonalCartan K)) :
    vermaCentralCharacter (slTwoPositiveBase K) lam (slTwoOmegaCenter K) =
      lam (slTwoCartanGenerator K) ^ 2 + 2 * lam (slTwoCartanGenerator K) := by
  rw [← lift_hcProjection, hcProjection_slTwoOmegaCenter]
  simp

/-- $`\chi_n(\Omega) = n (n + 2)`, the central character at the highest weight {lean}`n`. -/
theorem vermaCentralCharacter_slTwoWeight_natCast (n : ℕ) :
    vermaCentralCharacter (slTwoPositiveBase K) (slTwoWeight (n : K)) (slTwoOmegaCenter K) =
      n * (n + 2) := by
  rw [vermaCentralCharacter_slTwoOmegaCenter, slTwoWeight_slTwoCartanGenerator]
  ring

/-- The linear Harish-Chandra projection of $`\Omega` is $`h^2 - 1`. -/
@[simp]
theorem hcProjectionLinear_slTwoOmegaCenter :
    hcProjectionLinear (slTwoPositiveBase K) (slTwoOmegaCenter K) =
      SymmetricAlgebra.ι K _ (slTwoCartanGenerator K) ^ 2 - 1 := by
  rw [hcProjectionLinear_apply, hcProjection_slTwoOmegaCenter]
  simp only [two_smul, map_add, map_pow, SymmetricAlgebra.translation_ι, LinearMap.neg_apply,
    weylVector_slTwoCartanGenerator, map_neg, map_one]
  ring

/-- The non-trivial dot action on weights of $`sl_2`: $`t \mapsto -t - 2`. -/
theorem dotAction_ofIdx_slTwoCartanGenerator (lam : Module.Dual K (slTwoDiagonalCartan K)) :
    dotAction (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K)
      (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K)) lam (slTwoCartanGenerator K) =
        -lam (slTwoCartanGenerator K) - 2 := by
  rw [← coroot'_slTwoRootIndex, ← coroot'_slTwoRootIndex,
    coroot'_dotAction_ofIdx _ _ slTwoRootIndex_mem_support]

/-- *The dot action of the simple reflection of $`sl_2`* is $`t \mapsto -t - 2`: it carries the
weight {lean}`t` to $`s(t + 1) - 1 = -(t + 1) - 1`. -/
theorem dotAction_ofIdx_slTwoWeight (t : K) :
    dotAction (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K)
        (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K)) (slTwoWeight t) =
      slTwoWeight (-t - 2) :=
  dual_ext_slTwoCartanGenerator <| by
    rw [dotAction_ofIdx_slTwoCartanGenerator, slTwoWeight_slTwoCartanGenerator,
      slTwoWeight_slTwoCartanGenerator]

/-- *Linkage for $`sl_2`*: two central characters agree exactly when the values at $`h` are equal or
exchanged by $`t \mapsto -t - 2`. -/
theorem vermaCentralCharacter_eq_iff_slTwoCartanGenerator
    (lam mu : Module.Dual K (slTwoDiagonalCartan K)) :
    vermaCentralCharacter (slTwoPositiveBase K) lam =
        vermaCentralCharacter (slTwoPositiveBase K) mu ↔
      mu (slTwoCartanGenerator K) = lam (slTwoCartanGenerator K) ∨
        mu (slTwoCartanGenerator K) = -lam (slTwoCartanGenerator K) - 2 := by
  constructor
  · intro h
    have := congrArg (· (slTwoOmegaCenter K)) h
    simp only [vermaCentralCharacter_slTwoOmegaCenter] at this
    have hprod : (mu (slTwoCartanGenerator K) - lam (slTwoCartanGenerator K)) *
        (mu (slTwoCartanGenerator K) + lam (slTwoCartanGenerator K) + 2) = 0 := by
      linear_combination -this
    obtain h | h := mul_eq_zero.mp hprod
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  · rintro (h | h)
    · rw [dual_ext_slTwoCartanGenerator h]
    · rw [← vermaCentralCharacter_dotAction (slTwoPositiveBase K)
        (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K)) lam,
        dual_ext_slTwoCartanGenerator ((dotAction_ofIdx_slTwoCartanGenerator lam).trans h.symm)]

/-- *Homomorphisms between $`sl_2` Verma modules of unlinked weights vanish*, over a field of
characteristic zero: if $`mu(h) \ne \operatorname{lam}(h)` and
$`mu(h) \ne -\operatorname{lam}(h) - 2`, every homomorphism $`M(mu) \to M(\operatorname{lam})` is
zero, because the two Verma modules have different central characters
({name}`TauCeti.vermaCentralCharacter_eq_iff_slTwoCartanGenerator`). For example, every homomorphism
$`M(-1) \to M(1)` is zero: with the linear action $`s(1) = -1` of the Weyl group in place of the dot
action $`s\cdot1 = -3`, the resolution of $`L(1)` would need a nonzero one. -/
theorem subsingleton_vermaModuleHom_slTwo_of_ne {lam mu : Module.Dual K (slTwoDiagonalCartan K)}
    (h₁ : mu (slTwoCartanGenerator K) ≠ lam (slTwoCartanGenerator K))
    (h₂ : mu (slTwoCartanGenerator K) ≠ -lam (slTwoCartanGenerator K) - 2) :
    Subsingleton (VermaModule (slTwoPositiveBase K) mu →ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆
      VermaModule (slTwoPositiveBase K) lam) := by
  refine subsingleton_of_forall_eq 0 fun φ ↦ by_contra fun hφ ↦ ?_
  exact ((vermaCentralCharacter_eq_iff_slTwoCartanGenerator lam mu).mp
    (VermaModule.vermaCentralCharacter_eq_of_ne_zero hφ).symm).elim h₁ h₂

end Field

section Center

variable {K : Type} [Field K] [CharZero K]

local notation "U" => _root_.UniversalEnvelopingAlgebra K
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι K

open Polynomial

/-- $`p(\Omega) = 0` forces $`p = 0`, since $`\Omega` takes infinitely many values under central
characters. -/
private theorem aeval_slTwoOmegaCenter_injective :
    Function.Injective (aeval (R := K) (slTwoOmegaCenter K)) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
  have hroot (t : K) : p.eval (t ^ 2 + 2 * t) = 0 := by
    have := congrArg (vermaCentralCharacter (slTwoPositiveBase K) (slTwoWeight t)) hp
    rw [← aeval_algHom_apply, vermaCentralCharacter_slTwoOmegaCenter,
      slTwoWeight_slTwoCartanGenerator, map_zero, coe_aeval_eq_eval] at this
    exact this
  have hmono : StrictMono (fun n : ℕ ↦ n ^ 2 + 2 * n) := fun a b h ↦ by
    simp only
    nlinarith
  refine p.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (n : K) ^ 2 + 2 * (n : K)) (fun m n hmn ↦ hmono.injective ?_)
    fun n ↦ hroot n)
  simp only at hmn ⊢
  exact_mod_cast hmn

omit [CharZero K] in
/-- Every element of $`S(H)` is a polynomial in the generator $`h`. -/
private theorem exists_aeval_eq_symmetricAlgebra
    (p : SymmetricAlgebra K (slTwoDiagonalCartan K)) :
    ∃ q : K[X], aeval (SymmetricAlgebra.ι K _ (slTwoCartanGenerator K)) q = p := by
  have htop : Algebra.adjoin K {(SymmetricAlgebra.ι K (slTwoDiagonalCartan K)
      (slTwoCartanGenerator K))} = ⊤ := by
    rw [eq_top_iff, ← SymmetricAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    rw [eq_smul_slTwoCartanGenerator x, map_smul]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _
  have hp : p ∈ Algebra.adjoin K {(SymmetricAlgebra.ι K (slTwoDiagonalCartan K)
      (slTwoCartanGenerator K))} := htop ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hp
  exact hp

/-- The Harish-Chandra projection of a central element is a polynomial in $`t^2 + 2t`. -/
private theorem exists_hcProjection_eq_aeval
    (z : Subalgebra.center K (U (SpecialLinear.sl (Fin 2) K))) :
    ∃ r : K[X], hcProjection (slTwoPositiveBase K) z =
      aeval (hcProjection (slTwoPositiveBase K) (slTwoOmegaCenter K)) r := by
  obtain ⟨q, hq⟩ := exists_aeval_eq_symmetricAlgebra (hcProjection (slTwoPositiveBase K) z)
  have heval (lam : Module.Dual K (slTwoDiagonalCartan K)) :
      SymmetricAlgebra.lift lam (hcProjection (slTwoPositiveBase K) z) =
        q.eval (lam (slTwoCartanGenerator K)) := by
    rw [← hq, ← aeval_algHom_apply, SymmetricAlgebra.lift_ι_apply, coe_aeval_eq_eval]
  have hinv : q.comp (-X - 2) = q := Polynomial.funext fun t ↦ by
    have := mem_dotInvariants_iff.mp (hcProjection_mem_dotInvariants (b := slTwoPositiveBase K) z)
      (RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K)) (slTwoWeight t)
    rw [heval, heval, dotAction_ofIdx_slTwoCartanGenerator,
      slTwoWeight_slTwoCartanGenerator] at this
    simpa [eval_comp] using this
  obtain ⟨r, rfl⟩ := exists_eq_comp_X_sq_add_two_mul_X_of_comp_neg_X_sub_two_eq hinv
  refine ⟨r, ?_⟩
  rw [← hq, aeval_comp, hcProjection_slTwoOmegaCenter]
  simp [two_smul, sq, two_mul]

/-- Evaluation at $`\Omega` is a bijection from polynomials to the centre of $`U(sl_2)`. -/
theorem aeval_slTwoOmegaCenter_bijective :
    Function.Bijective (aeval (R := K) (slTwoOmegaCenter K)) :=
  ⟨aeval_slTwoOmegaCenter_injective, fun z ↦ by
    obtain ⟨r, hr⟩ := exists_hcProjection_eq_aeval z
    exact ⟨r, hcProjection_injective (slTwoPositiveBase K) <| by
      rw [← aeval_algHom_apply, hr]⟩⟩

/-- *The centre of $`U(sl_2)` is the polynomial algebra on $`\Omega`.* -/
noncomputable def slTwoCenterEquiv :
    K[X] ≃ₐ[K] Subalgebra.center K (U (SpecialLinear.sl (Fin 2) K)) :=
  AlgEquiv.ofBijective _ aeval_slTwoOmegaCenter_bijective

/-- {name}`slTwoCenterEquiv` is evaluation at $`\Omega`. -/
@[simp]
theorem slTwoCenterEquiv_apply (p : K[X]) :
    slTwoCenterEquiv p = aeval (slTwoOmegaCenter K) p := (rfl)

/-- {name}`slTwoCenterEquiv` sends {name}`X` to $`\Omega`. -/
theorem slTwoCenterEquiv_X : slTwoCenterEquiv (K := K) X = slTwoOmegaCenter K := by
  simp

/-- An algebra map out of the centre of $`U(sl_2)` has image the subalgebra generated by the image
of $`\Omega`. -/
private theorem range_eq_adjoin_of_center {A : Type*} [CommRing A] [Algebra K A]
    (φ : Subalgebra.center K (U (SpecialLinear.sl (Fin 2) K)) →ₐ[K] A) :
    φ.range = Algebra.adjoin K {φ (slTwoOmegaCenter K)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  ext x
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨r, rfl⟩ := aeval_slTwoOmegaCenter_bijective.2 z
    exact ⟨r, aeval_algHom_apply φ _ r⟩
  · rintro ⟨r, rfl⟩
    exact ⟨aeval (slTwoOmegaCenter K) r, (aeval_algHom_apply φ _ r).symm⟩

/-- *The image of the Harish-Chandra projection* of $`sl_2` is $`K[t^2 + 2t]`. -/
theorem range_hcProjection_slTwoPositiveBase :
    (hcProjection (slTwoPositiveBase K)).range =
      Algebra.adjoin K {(SymmetricAlgebra.ι K _ (slTwoCartanGenerator K) ^ 2 +
        (2 : K) • SymmetricAlgebra.ι K _ (slTwoCartanGenerator K))} := by
  rw [range_eq_adjoin_of_center, hcProjection_slTwoOmegaCenter]

/-- *The image of the linear Harish-Chandra projection* of $`sl_2` is $`K[t^2]`. -/
theorem range_hcProjectionLinear_slTwoPositiveBase :
    (hcProjectionLinear (slTwoPositiveBase K)).range =
      Algebra.adjoin K {(SymmetricAlgebra.ι K _ (slTwoCartanGenerator K) ^ 2)} := by
  rw [range_eq_adjoin_of_center, hcProjectionLinear_slTwoOmegaCenter]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ rfl
    exact sub_mem (Algebra.subset_adjoin rfl) (one_mem _)
  · rintro _ rfl
    have := add_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (one_mem (Algebra.adjoin K
      {(SymmetricAlgebra.ι K (slTwoDiagonalCartan K) (slTwoCartanGenerator K) ^ 2 - 1)}))
    rwa [sub_add_cancel] at this

end Center

end TauCeti
