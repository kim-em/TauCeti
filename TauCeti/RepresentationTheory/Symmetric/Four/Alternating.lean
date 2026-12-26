/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.AlternatingFour
public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.FixedConstituents
public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Standard
public import TauCeti.RepresentationTheory.Symmetric.Four.Basic
public import TauCeti.RepresentationTheory.Symmetric.Three.Eigenvector
public import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Classification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the representations of $`S_4` to $`A_4`

Let $`\kappa`, a monoid homomorphism from $`A_4` to {lean}`Multiplicative (ZMod 3)` be the quotient
of $`A_4` by its Klein four-group ({name}`TauCeti.alternatingGroupFourZModThreeHom`), normalized by
$`\kappa((0 1 2)) = 1`. A cube root of unity $`\zeta` in a commutative monoid $`k` gives the linear
character

$`L_{\zeta}`, a monoid homomorphism from $`A_4` to $`k^\times`, $`g \mapsto \zeta^{\kappa}(g)`,

and distinct cube roots of unity give distinct characters. Let $`\omega \in \mathbb{C}` be the image
of the cube root of unity {name}`TauCeti.alternatingGroupFourOmega` under the distinguished
embedding of the sixth cyclotomic integers into $`\mathbb{C}`, that is $`\omega = \exp(2\pi i/3)`.
Then the characters of $`L_1`, $`L_{\omega}`, $`L_{\omega^2}` and of the restriction $`T` of the
standard representation of $`S_4` are the four rows of the exact character table
{name}`TauCeti.alternatingGroupFourExactCharacterTable`, in its row and column order.

The two-dimensional irreducible representation $`E` of $`S_4`
({name}`TauCeti.symmetricGroupFourTwoDimensionalRepresentation`) is the standard representation of
$`S_3` on the sum-zero vectors of $`k[\operatorname{Fin}(3)]`, pulled back along the action $`q` on
the three perfect matchings $`M_0`, $`M_1`, $`M_2` of {lean}`Fin 4`. For $`g \in A_4`, $`q(g)` is
the power $`c^{\kappa}(g)` of the three-cycle $`c = q((0 1 2))` of the matchings, so on restriction
to $`A_4` the representation $`E` splits along the eigenvectors of $`c`. For a cube root of unity
$`\zeta \ne 1` in a field, the vector

$`v_{\zeta} = \sum_r \zeta^{-r} \delta_{c^r M_0} = \delta_0 + \zeta^2 \delta_1 + \zeta \delta_2`

({name}`TauCeti.symmetricGroupThreeEigenvector`, the eigenvector of $`c` for the eigenvalue $`\zeta`
on the standard module of $`S_3`) has coefficient sum $`1 + \zeta + \zeta^2 = 0`, so lies in $`E`,
and $`g \in A_4` acts on it by $`\zeta^{\kappa}(g)`. The vectors $`v_{\zeta}` and $`v_{\zeta^2}`
form a basis of $`E`, which gives the equivalence of representations
$`\operatorname{Res} E \simeq L_{\zeta} \oplus L_{\zeta^2}`; over $`\mathbb{C}` and for
$`\zeta = \omega` this is $`\operatorname{Res} E \simeq L_{\omega} \oplus L_{\omega^2}`.

The other irreducible representations of $`S_4` restrict as follows: the trivial and sign
representations to $`L_1` ({name}`TauCeti.signLinearCharacter_comp_alternatingGroup_subtype`), and
the standard representation and its sign twist to $`T`
({name}`FDRep.resSignTwistAlternatingGroupIso`). Hence, over an algebraically closed field of
characteristic zero, each of the four irreducible representations $`L_1`, $`L_{\zeta}`,
$`L_{\zeta^2}`, $`T` of $`A_4` occurs in the restriction of an irreducible representation of $`S_4`:
$`E` lies over $`L_{\zeta}` and $`L_{\zeta^2}` through the eigenvectors $`v_{\zeta}`,
$`v_{\zeta^2}`.

## Main definitions

* {forward}`TauCeti.alternatingGroupFourLinearCharacter`: the linear character $`L_{\zeta}` of
  $`A_4`.
* {forward}`TauCeti.alternatingGroupFourTwoDimensionalEquiv`: the equivalence
  $`\operatorname{Res} E \simeq L_{\zeta} \oplus L_{\zeta^2}`.

## Main results

* {forward}`TauCeti.alternatingGroupFourZModThreeHom_classData_rep`: $`\kappa` takes the values
  $`0, 0, 1, 2` on the class representatives $`1, (01)(23), (012), (021)` of $`A_4`.
* {forward}`TauCeti.alternatingGroupFourLinearCharacter_injective`: distinct cube roots of unity
  give distinct linear characters.
* {forward}`TauCeti.complexEmbedding_alternatingGroupFourExactCharacterTable`: the rows of the exact
  character table of $`A_4` are the characters of $`L_1`, $`L_{\omega}`, $`L_{\omega^2}` and $`T`.
* {forward}`TauCeti.symmetricGroupFourTwoDimensionalRepresentation_apply_eigenvector`: $`g \in A_4`
  acts on $`v_{\zeta}` by $`L_{\zeta}(g)`.
* {forward}`TauCeti.alternatingGroupFourTwoDimensionalEquiv_symm_apply`: the inverse of the
  equivalence sends $`(a, b)` to $`a v_{\zeta} + b v_{\zeta^2}`.
* {forward}`TauCeti.symmetricGroupFourTwoDimensionalRepresentation_liesOver`: $`E` lies over
  $`L_{\zeta}` for every cube root of unity $`\zeta \ne 1`.
* {forward}`FDRep.exists_simple_liesOver_alternatingGroupFour`: every irreducible representation of
  $`A_4` occurs in the restriction of an irreducible representation of $`S_4`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Springer GTM 129 (1991),
  §2.3.
* G. James and M. Liebeck, _Representations and Characters of Groups_, Chapter 18.
-/

public section

namespace TauCeti

open Equiv

/-- *$`\kappa((0 1 2)) = 1`*: the three-cycle $`(0 1 2)` of {lean}`Fin 4` acts on the three perfect
matchings as the three-cycle $`c = (0 1 2)` of the matchings. -/
@[simp]
theorem alternatingGroupFourZModThreeHom_threeCycle :
    alternatingGroupFourZModThreeHom alternatingGroupFourThreeCycle = Multiplicative.ofAdd 1 := by
  have hc : (alternatingGroupFourThreeCycle : Perm (Fin 4)) = [0, 1, 2].formPerm := by decide
  rw [alternatingGroupFourZModThreeHom_eq_iff, hc,
    symmetricGroupFourMatchingHom_formPerm_zero_one_two, toAdd_ofAdd, ZMod.val_one, pow_one]

/-- *$`\kappa` on the class representatives of $`A_4`*: it takes the values $`0, 0, 1, 2` on the
identity, the double transposition $`(01)(23)`, the three-cycle $`(012)` and its inverse. -/
theorem alternatingGroupFourZModThreeHom_classData_rep
    (i : Fin alternatingGroupFourClassData.numClasses) :
    alternatingGroupFourZModThreeHom (alternatingGroupFourClassData.rep i) =
      Multiplicative.ofAdd ((![0, 0, 1, 2] : Fin 4 → ZMod 3)
        (i.cast numClasses_alternatingGroupFourClassData)) := by
  -- The class representatives `1, (01)(23), (012), (012)⁻¹` reduce by definitional unfolding of
  -- the exposed `TauCeti.alternatingGroupFourClassData`.
  fin_cases i
  · exact map_one _
  · rw [alternatingGroupFourZModThreeHom_eq_iff]
    exact symmetricGroupFourMatchingHom_swap_zero_one_mul_swap_two_three.trans (pow_zero _).symm
  · exact alternatingGroupFourZModThreeHom_threeCycle
  · exact (map_inv _ alternatingGroupFourThreeCycle).trans
      (by rw [alternatingGroupFourZModThreeHom_threeCycle]; decide)

section LinearCharacter

variable {k : Type*} [CommMonoid k]

/-- *The linear character $`L_{\zeta}` of $`A_4`* attached to a cube root of unity {lean}`ζ`:
$`g \mapsto \zeta^{\kappa}(g)`, where $`\kappa`, a monoid homomorphism from $`A_4` to
$`\mathbb{Z}/3\mathbb{Z}` is the quotient by the Klein four-group, normalized by
$`\kappa((0 1 2)) = 1`. -/
noncomputable def alternatingGroupFourLinearCharacter (ζ : rootsOfUnity 3 k) :
    alternatingGroup (Fin 4) →* kˣ :=
  (AddChar.zmodChar 3 ((mem_rootsOfUnity 3 _).1 ζ.property)).toMonoidHom.comp
    alternatingGroupFourZModThreeHom

/-- $`L_{\zeta}(g) = \zeta^{\kappa}(g)`. -/
theorem alternatingGroupFourLinearCharacter_apply (ζ : rootsOfUnity 3 k)
    (g : alternatingGroup (Fin 4)) :
    alternatingGroupFourLinearCharacter ζ g =
      (ζ : kˣ) ^ (Multiplicative.toAdd (alternatingGroupFourZModThreeHom g)).val :=
  (rfl)

/-- The trivial cube root of unity gives the trivial character. -/
@[simp]
theorem alternatingGroupFourLinearCharacter_one :
    alternatingGroupFourLinearCharacter (1 : rootsOfUnity 3 k) = 1 :=
  MonoidHom.ext fun g => by simp [alternatingGroupFourLinearCharacter_apply]

/-- *The values of $`L_{\zeta}`* on the class representatives $`1, (01)(23), (012), (021)` of $`A_4`
are $`1, 1, \zeta, \zeta^2`. -/
theorem alternatingGroupFourLinearCharacter_classData_rep (ζ : rootsOfUnity 3 k)
    (i : Fin alternatingGroupFourClassData.numClasses) :
    alternatingGroupFourLinearCharacter ζ (alternatingGroupFourClassData.rep i) =
      (![1, 1, (ζ : kˣ), (ζ : kˣ) ^ 2] : Fin 4 → kˣ)
        (i.cast numClasses_alternatingGroupFourClassData) := by
  rw [alternatingGroupFourLinearCharacter_apply, alternatingGroupFourZModThreeHom_classData_rep,
    toAdd_ofAdd]
  fin_cases i <;> simp [Fin.cast, Matrix.cons_val, ZMod.val_one, ZMod.val_ofNat]

/-- $`L_{\zeta}` takes the value {lean}`ζ` at the three-cycle $`(0 1 2)`. -/
@[simp]
theorem alternatingGroupFourLinearCharacter_threeCycle (ζ : rootsOfUnity 3 k) :
    alternatingGroupFourLinearCharacter ζ alternatingGroupFourThreeCycle = ζ := by
  rw [alternatingGroupFourLinearCharacter_apply, alternatingGroupFourZModThreeHom_threeCycle,
    toAdd_ofAdd, ZMod.val_one, pow_one]

/-- *Distinct cube roots of unity give distinct linear characters of $`A_4`*, since $`L_{\zeta}`
takes the value $`\zeta` at $`(0 1 2)`. -/
theorem alternatingGroupFourLinearCharacter_injective :
    Function.Injective (alternatingGroupFourLinearCharacter (k := k)) := fun ζ ζ' h =>
  Subtype.ext <| by
    rw [← alternatingGroupFourLinearCharacter_threeCycle ζ,
      ← alternatingGroupFourLinearCharacter_threeCycle ζ', h]

/-- $`L_{\zeta^{-1}}` is the inverse character $`(L_{\zeta})^{-1}`. -/
@[simp]
theorem alternatingGroupFourLinearCharacter_inv (ζ : rootsOfUnity 3 k) :
    alternatingGroupFourLinearCharacter ζ⁻¹ = (alternatingGroupFourLinearCharacter ζ)⁻¹ :=
  MonoidHom.ext fun g => by simp [alternatingGroupFourLinearCharacter_apply, inv_pow]

end LinearCharacter

section CharacterTable

/-- *The exact character table of $`A_4` is the table of $`L_1`, $`L_{\omega}`, $`L_{\omega^2}` and
$`T`.* Let {lean}`ω` be the image of the cube root of unity the element $`\zeta_6^2`
({name}`TauCeti.alternatingGroupFourOmega`) under the pinned embedding
{name}`TauCeti.Cyclotomic.complexEmbedding` (which sends $`\zeta_6` to $`\exp(2\pi i/6)`). The rows
of {name}`TauCeti.alternatingGroupFourExactCharacterTable`, embedded in $`\mathbb{C}`, are the
characters of the linear characters $`L_1`, $`L_{\omega}`, $`L_{\omega^2}` and of the restriction
$`T` of the standard representation of $`S_4`, evaluated at the class representatives
$`1, (01)(23), (012), (021)` of {name}`TauCeti.alternatingGroupFourClassData`. -/
theorem complexEmbedding_alternatingGroupFourExactCharacterTable (ω : rootsOfUnity 3 ℂ)
    (hω : ((ω : ℂˣ) : ℂ) = Cyclotomic.complexEmbedding alternatingGroupFourOmega)
    (i j : AlternatingGroupFourClassIndex) :
    Cyclotomic.complexEmbedding (alternatingGroupFourExactCharacterTable i j) =
      (![(Representation.ofLinearCharacter (alternatingGroupFourLinearCharacter 1)).character,
        (Representation.ofLinearCharacter (alternatingGroupFourLinearCharacter ω)).character,
        (Representation.ofLinearCharacter (alternatingGroupFourLinearCharacter (ω ^ 2))).character,
        (alternatingGroupFourStandard ℂ).character] : Fin 4 → alternatingGroup (Fin 4) → ℂ)
        (i.cast numClasses_alternatingGroupFourClassData)
        (alternatingGroupFourClassData.rep j) := by
  have h3 : ((ω : ℂˣ) : ℂ) ^ 3 = 1 := (mem_rootsOfUnity' 3 _).1 ω.property
  have h4 : (((ω : ℂˣ) : ℂ) ^ 2) ^ 2 = ((ω : ℂˣ) : ℂ) := by
    rw [← pow_mul]
    linear_combination ((ω : ℂˣ) : ℂ) * h3
  have hrep (ζ : rootsOfUnity 3 ℂ) := alternatingGroupFourLinearCharacter_classData_rep ζ j
  have hstd : (alternatingGroupFourStandard ℂ).character (alternatingGroupFourClassData.rep j) =
      (((![3, -1, 0, 0] : Fin 4 → ℤ) (j.cast numClasses_alternatingGroupFourClassData)) : ℂ) :=
    character_alternatingGroupFourStandard_rep ℂ j
  have ht : alternatingGroupFourExactCharacterTable i j =
      (!![1, 1, 1, 1;
          1, 1, alternatingGroupFourOmega, alternatingGroupFourOmega ^ 2;
          1, 1, alternatingGroupFourOmega ^ 2, alternatingGroupFourOmega;
          3, -1, 0, 0] : Matrix (Fin 4) (Fin 4) (Cyclotomic 6))
        (i.cast numClasses_alternatingGroupFourClassData)
        (j.cast numClasses_alternatingGroupFourClassData) :=
    alternatingGroupFourExactCharacterTable_apply i j
  rw [ht]
  generalize i.cast numClasses_alternatingGroupFourClassData = i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Representation.char_ofLinearCharacter, hrep, hstd] <;>
    generalize j.cast numClasses_alternatingGroupFourClassData = j <;>
    fin_cases j <;> simp [map_ofNat, h4, ← hω]

end CharacterTable

section Decomposition

variable {k : Type*} [Field k]

/-- *$`A_4` acts on $`v_{\zeta}` by the linear character $`L_{\zeta}`*: $`g \in A_4` acts on the
matchings as the power $`c^{\kappa}(g)` of the three-cycle $`c = (0 1 2)`, which acts on the
eigenvector $`v_{\zeta} = \delta_0 + \zeta^2 \delta_1 + \zeta \delta_2`
({name}`TauCeti.symmetricGroupThreeEigenvector`) by {lean}`ζ`. -/
theorem symmetricGroupFourTwoDimensionalRepresentation_apply_eigenvector (ζ : rootsOfUnity 3 k)
    (hζ : ζ ≠ 1) (g : alternatingGroup (Fin 4)) :
    symmetricGroupFourTwoDimensionalRepresentation k g
        (symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one hζ)) =
      (alternatingGroupFourLinearCharacter ζ g : k) •
        symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one hζ) := by
  have hc : ([0, 1, 2].formPerm : Perm (Fin 3)) = finRotate 3 := by decide
  rw [symmetricGroupFourTwoDimensionalRepresentation_apply,
    symmetricGroupFourMatchingHom_coe_eq_pow, alternatingGroupFourLinearCharacter_apply,
    Units.val_pow_eq_pow_val, map_pow, hc]
  generalize (Multiplicative.toAdd (alternatingGroupFourZModThreeHom g)).val = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp,
      standardRepresentation_finRotate_symmetricGroupThreeEigenvector, map_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- The map $`(a, b) \mapsto a v_{\zeta} + b v_{\zeta^2}` from $`L_{\zeta} \oplus L_{\zeta^2}` to
$`E`. -/
private noncomputable def eigenvectorMap (ζ : rootsOfUnity 3 k) (hζ : ζ ≠ 1) :
    k × k →ₗ[k] (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule :=
  (LinearMap.toSpanSingleton k _
      (symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one hζ))).coprod
    (LinearMap.toSpanSingleton k _ (symmetricGroupThreeEigenvector
      (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one
        (rootsOfUnity.pow_ne_one_of_ne_one hζ two_ne_zero (by norm_num)))))

private theorem eigenvectorMap_apply (ζ : rootsOfUnity 3 k) (hζ : ζ ≠ 1) (x : k × k) :
    eigenvectorMap ζ hζ x =
      x.1 • symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one hζ) +
        x.2 • symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one
          (rootsOfUnity.pow_ne_one_of_ne_one hζ two_ne_zero (by norm_num))) :=
  rfl

private theorem eigenvectorMap_bijective (ζ : rootsOfUnity 3 k) (hζ : ζ ≠ 1) :
    Function.Bijective (eigenvectorMap ζ hζ) := by
  have hne : ζ ≠ ζ ^ 2 := fun h =>
    hζ (mul_left_cancel (a := ζ) (by rw [mul_one, ← sq, ← h])).symm
  have hinj : Function.Injective (eigenvectorMap ζ hζ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    rw [eigenvectorMap_apply] at hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp
      (linearIndependent_symmetricGroupThreeEigenvector _ _ (rootsOfUnity.coe_injective.ne hne))
      a b hab
    simp [ha, hb]
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  simp

/-- *The restriction of $`E` to $`A_4` is $`L_{\zeta} \oplus L_{\zeta^2}`* for a cube root of unity
$`\zeta \ne 1` in a field: the eigenvectors $`v_{\zeta}` and $`v_{\zeta^2}` of the three-cycle of
the matchings form a basis of $`E` on which $`A_4` acts by $`L_{\zeta}` and $`L_{\zeta^2}`. Over
$`\mathbb{C}` and for $`\zeta = \omega = \exp(2\pi i/3)` this is
$`\operatorname{Res} E \simeq L_{\omega} \oplus L_{\omega^2}`. -/
noncomputable def alternatingGroupFourTwoDimensionalEquiv (ζ : rootsOfUnity 3 k) (hζ : ζ ≠ 1) :
    Representation.Equiv
      ((symmetricGroupFourTwoDimensionalRepresentation k).comp (alternatingGroup (Fin 4)).subtype)
      ((Representation.ofLinearCharacter (alternatingGroupFourLinearCharacter ζ)).prod
        (Representation.ofLinearCharacter (alternatingGroupFourLinearCharacter (ζ ^ 2)))) :=
  (Representation.Equiv.mk (LinearEquiv.ofBijective _ (eigenvectorMap_bijective ζ hζ))
    fun g => LinearMap.ext fun x => by
      simp [-symmetricGroupFourTwoDimensionalRepresentation_apply, eigenvectorMap_apply,
        symmetricGroupFourTwoDimensionalRepresentation_apply_eigenvector _ hζ,
        symmetricGroupFourTwoDimensionalRepresentation_apply_eigenvector _
          (rootsOfUnity.pow_ne_one_of_ne_one hζ two_ne_zero (by norm_num)), smul_smul,
        mul_comm]).symm

/-- The inverse of {name}`TauCeti.alternatingGroupFourTwoDimensionalEquiv` sends $`(a, b)` to
$`a v_{\zeta} + b v_{\zeta^2}`. -/
theorem alternatingGroupFourTwoDimensionalEquiv_symm_apply (ζ : rootsOfUnity 3 k) (hζ : ζ ≠ 1)
    (x : k × k) :
    (alternatingGroupFourTwoDimensionalEquiv ζ hζ).symm x =
      x.1 • symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one hζ) +
        x.2 • symmetricGroupThreeEigenvector (rootsOfUnity.isPrimitiveRoot_coe_of_ne_one
          (rootsOfUnity.pow_ne_one_of_ne_one hζ two_ne_zero (by norm_num))) :=
  (rfl)

end Decomposition

section LiesOver

open CategoryTheory

variable {k : Type*} [Field k]

/-- *$`E` lies over $`L_{\zeta}`* for every cube root of unity $`\zeta \ne 1` in a field:
$`x \mapsto x v_{\zeta}` is a nonzero intertwiner from $`L_{\zeta}` to the restriction of $`E` to
$`A_4`. -/
theorem symmetricGroupFourTwoDimensionalRepresentation_liesOver (ζ : rootsOfUnity 3 k)
    (hζ : ζ ≠ 1) :
    (FDRep.of (symmetricGroupFourTwoDimensionalRepresentation k)).LiesOver
      (alternatingGroup (Fin 4)).subtype
      (FDRep.ofLinearCharacter (alternatingGroupFourLinearCharacter ζ)) := by
  rw [FDRep.ofLinearCharacter_def]
  refine FDRep.liesOver_of_intertwiningMap _ _
    ((alternatingGroupFourTwoDimensionalEquiv ζ hζ).symm.toIntertwiningMap.comp
      (Representation.IntertwiningMap.inl k _ _)) fun h => ?_
  -- Evaluating at `1` gives `v_ζ = 0`, whose coefficient at `M₀` is `1`.
  have h1 : (alternatingGroupFourTwoDimensionalEquiv ζ hζ).symm (1, 0) = 0 :=
    DFunLike.congr_fun h (1 : k)
  rw [alternatingGroupFourTwoDimensionalEquiv_symm_apply, one_smul, zero_smul, add_zero] at h1
  exact symmetricGroupThreeEigenvector_ne_zero _ h1

end LiesOver

end TauCeti

namespace FDRep

open CategoryTheory TauCeti Equiv

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- *Every irreducible representation of $`A_4` occurs in the restriction of an irreducible
representation of $`S_4`*, over an algebraically closed field of characteristic zero. -/
theorem exists_simple_liesOver_alternatingGroupFour (W : FDRep k (alternatingGroup (Fin 4)))
    [Simple W] :
    ∃ B : FDRep k (Perm (Fin 4)), Simple B ∧ B.LiesOver (alternatingGroup (Fin 4)).subtype W := by
  have : NeZero ((3 : ℕ) : k) := ⟨by norm_num⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
  have hζ : hμ.toRootsOfUnity ≠ 1 := fun h => hμ.ne_one (by norm_num) <| by
    simpa using congrArg (fun u : rootsOfUnity 3 k => ((u : kˣ) : k)) h
  have hχ : alternatingGroupFourLinearCharacter hμ.toRootsOfUnity ≠ 1 := by
    rw [← alternatingGroupFourLinearCharacter_one]
    exact alternatingGroupFourLinearCharacter_injective.ne hζ
  have hE : Simple (FDRep.of (symmetricGroupFourTwoDimensionalRepresentation k)) :=
    (FDRep.simple_iff_isIrreducible _).mpr <| by
      rw [FDRep.of_ρ']
      exact isIrreducible_symmetricGroupFourTwoDimensionalRepresentation (by norm_num)
  have hV : Simple (FDRep.of (standardRepresentation k (Fin 4))) :=
    (FDRep.simple_iff_isIrreducible _).mpr <| by
      rw [FDRep.of_ρ']
      exact isIrreducible_standardRepresentation (by norm_num) (Or.inr (by norm_num))
  -- `W` is one of `L₁`, `L_ζ`, `L_{ζ⁻¹}` and `T`, which lie under the trivial representation,
  -- `E`, `E` and the standard representation respectively.
  rcases (simple_alternatingGroupFour_iff W hχ).mp ‹_› with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨_, inferInstance, ((liesOver_trivial_alternatingGroup_iff _).mpr
      (Or.inl ⟨Iso.refl _⟩)).of_iso_right e.symm⟩
  · exact ⟨_, hE, (symmetricGroupFourTwoDimensionalRepresentation_liesOver _ hζ).of_iso_right
      e.symm⟩
  · rw [← alternatingGroupFourLinearCharacter_inv] at e
    exact ⟨_, hE, (symmetricGroupFourTwoDimensionalRepresentation_liesOver _
      (inv_ne_one.mpr hζ)).of_iso_right e.symm⟩
  · exact ⟨_, hV, ((liesOver_alternatingGroupFourStandard_iff _).mpr
      (Or.inl ⟨Iso.refl _⟩)).of_iso_right e.symm⟩

end FDRep
