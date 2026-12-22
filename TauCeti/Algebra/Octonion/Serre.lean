/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.Algebra.Octonion.Derivation
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Chevalley generators of type $`G_2` in the derivations of the split octonions

{module}`TauCeti.Algebra.Octonion.Derivation` identifies the derivation algebra of the split
octonions, as a module, with $`\mathfrak{sl}_3 \times R^3 \times R^3`, through the special linear
derivations {name}`TauCeti.Octonion.slDerivation` and the two vector families
{name}`TauCeti.Octonion.upperDerivation` and {name}`TauCeti.Octonion.lowerDerivation`. This file
exhibits Chevalley generators of type $`G_2` in it: three families $`H`, $`E`, $`F` indexed by the
two simple roots that satisfy Serre's relations for Mathlib's Cartan matrix {name}`CartanMatrix.G₂`.
The universal property of the Serre presentation then gives a homomorphism of Lie algebras

{forward_lean (ns := TauCeti.Octonion)}`g₂ToDerivationLieAlgebra : LieAlgebra.g₂ R →ₗ⁅R⁆ derivationLieAlgebra R (Octonion R)`

from the split Lie algebra of type $`G_2` presented by generators and relations. When $`2` and $`3`
are invertible, the generators $`E` and $`F` generate $`\operatorname{Der} \mathbb{O}`, so this
homomorphism is surjective.

The trace-zero diagonal matrices act diagonally on all three families: a diagonal matrix
$`\operatorname{diag}(d_0, d_1, d_2)` acts on the upper vector derivation of the $`i`-th basis
vector by $`d_i`, on the lower one by $`-d_i`, and on the special linear derivation of the matrix
unit $`E_{ij}` by $`d_i - d_j`. The weights $`\pm\varepsilon_i` of the vector families are the six
short roots of $`G_2`, and the weights $`\varepsilon_i - \varepsilon_j` of $`\mathfrak{sl}_3` are
the six long roots. The simple roots are the short root $`\alpha_1 = \varepsilon_1` and the long
root $`\alpha_2 = \varepsilon_0 - \varepsilon_1` (indexing basis vectors from $`0`), in Bourbaki's
numbering, with $`\langle\alpha_2, \alpha_1\lor\rangle = -3` and
$`\langle\alpha_1, \alpha_2\lor\rangle = -1`, the off-diagonal entries of {name}`CartanMatrix.G₂`.
Accordingly:

* $`E_1` is the upper vector derivation of $`e_1`, and $`F_1` is minus the lower one, so that
  $`[E_1, F_1] = H_1` is the special linear derivation of $`\operatorname{diag}(-1, 2, -1)`;
* $`E_2` and $`F_2` are the special linear derivations of the matrix units $`E_{01}` and $`E_{10}`,
  and $`H_2` is the special linear derivation of $`\operatorname{diag}(1, -1, 0)`.

Every relation is checked from the bracket formulas of the three families, over an arbitrary
commutative ring. For generation, brackets of these root vectors give the upper and lower vector
derivations of $`e_0`, those of $`e_2` up to the factor $`2` coming from the cross product, and then
every matrix unit of $`\mathfrak{sl}_3` up to the factor $`-3` from the bracket of an upper with a
lower vector derivation; this is where $`2` and $`3` must be invertible.

Since $`\operatorname{Der} \mathbb{O}` has rank $`14`, the surjection shows that
{name}`LieAlgebra.g₂` has rank at least $`14` ({forward}`TauCeti.Octonion.fourteen_le_rank_g₂`). Its
injectivity in characteristic zero, which identifies $`\operatorname{Der} \mathbb{O}` with
{name}`LieAlgebra.g₂`, is
{name (scope := "TauCeti.Algebra.Octonion.G2")}`TauCeti.Octonion.g₂ToDerivationLieAlgebra_injective`
in {module -checked}`TauCeti.Algebra.Octonion.G2`.

## Main definitions

* {forward}`TauCeti.Octonion.cartanDerivation`, {forward}`TauCeti.Octonion.raisingDerivation` and
  {forward}`TauCeti.Octonion.loweringDerivation`: the Chevalley generators $`H_i`, $`E_i`, $`F_i` in
  $`\operatorname{Der} \mathbb{O}`.
* {forward}`TauCeti.Octonion.g₂ToDerivationLieAlgebra`: the homomorphism of Lie algebras over $`R`
  from {name}`LieAlgebra.g₂` to $`\operatorname{Der} \mathbb{O}` they determine.

## Main results

* {forward}`TauCeti.Octonion.isSerreSystem`: the generators satisfy Serre's relations for
  {name}`CartanMatrix.G₂`.
* {forward}`TauCeti.Octonion.lieSpan_range_raisingDerivation_union_range_loweringDerivation`: if
  $`2` and $`3` are invertible, the raising and lowering generators generate
  $`\operatorname{Der} \mathbb{O}`.
* {forward}`TauCeti.Octonion.g₂ToDerivationLieAlgebra_surjective`: hence
  $`\operatorname{Der} \mathbb{O}` is a quotient of {name}`LieAlgebra.g₂`.
* {forward}`TauCeti.Octonion.fourteen_le_rank_g₂`: hence {name}`LieAlgebra.g₂` has rank at least
  $`14`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Lecture 22, where
  $`\mathfrak{g}_2` is built as $`\mathfrak{sl}_3 \oplus W \oplus W^*` and compared with the
  derivations of the octonions.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate IX, for the numbering of the
  simple roots of $`G_2`.
-/

public section

namespace TauCeti

namespace Octonion

open LieAlgebra.SpecialLinear Matrix

variable {R : Type*} [CommRing R]

/-! ### The generators -/

/-- *The Cartan generators of type $`G_2` in $`\operatorname{Der} \mathbb{O}`*: the special linear
derivations of $`\operatorname{diag}(-1, 2, -1)`, the coroot of the short simple root, and of
$`\operatorname{diag}(1, -1, 0)`, the coroot of the long simple root. -/
def cartanDerivation : Fin 2 → derivationLieAlgebra R (Octonion R) :=
  ![slDerivation (singleSubSingle 1 0 1 + singleSubSingle 1 2 1),
    slDerivation (singleSubSingle 0 1 1)]

/-- *The raising generators of type $`G_2` in $`\operatorname{Der} \mathbb{O}`*: the upper vector
derivation of the basis vector $`e_1`, a root vector for the short simple root, and the special
linear derivation of the matrix unit $`E_{01}`, a root vector for the long simple root. -/
def raisingDerivation : Fin 2 → derivationLieAlgebra R (Octonion R) :=
  ![upperDerivation (Pi.single 1 1), slDerivation (single 0 1 (by decide) 1)]

/-- *The lowering generators of type $`G_2` in $`\operatorname{Der} \mathbb{O}`*: minus the lower
vector derivation of the basis vector $`e_1`, and the special linear derivation of the matrix unit
$`E_{10}`. -/
def loweringDerivation : Fin 2 → derivationLieAlgebra R (Octonion R) :=
  ![-lowerDerivation (Pi.single 1 1), slDerivation (single 1 0 (by decide) 1)]

@[simp] theorem cartanDerivation_zero :
    cartanDerivation (R := R) 0 = slDerivation (singleSubSingle 1 0 1 + singleSubSingle 1 2 1) :=
  (rfl)

@[simp] theorem cartanDerivation_one :
    cartanDerivation (R := R) 1 = slDerivation (singleSubSingle 0 1 1) := (rfl)

@[simp] theorem raisingDerivation_zero :
    raisingDerivation (R := R) 0 = upperDerivation (Pi.single 1 1) := (rfl)

@[simp] theorem raisingDerivation_one :
    raisingDerivation (R := R) 1 = slDerivation (single 0 1 (by decide) 1) := (rfl)

@[simp] theorem loweringDerivation_zero :
    loweringDerivation (R := R) 0 = -lowerDerivation (Pi.single 1 1) := (rfl)

@[simp] theorem loweringDerivation_one :
    loweringDerivation (R := R) 1 = slDerivation (single 1 0 (by decide) 1) := (rfl)

/-! ### Serre's relations -/

/-- The higher Serre relation $`(ad E_1)^4 E_2 = 0`: the iterated brackets run through the upper
vector derivation of $`e_0`, the lower one of $`e_2` and the special linear derivation of $`E_{12}`,
and $`E_{12}` kills $`e_1`. -/
private theorem ad_pow_raisingDerivation_zero :
    (LieAlgebra.ad R (derivationLieAlgebra R (Octonion R)) (raisingDerivation 0) ^ 3)
      ⁅raisingDerivation (R := R) 0, raisingDerivation 1⁆ = 0 := by
  simp only [raisingDerivation_zero, raisingDerivation_one, pow_succ, pow_zero,
    one_apply_eq_self, mul_apply_eq_comp, LieAlgebra.ad_apply,
    ← lie_skew (upperDerivation (R := R) _) (slDerivation _), lie_slDerivation_upperDerivation,
    lie_upperDerivation_upperDerivation, lie_upperDerivation_lowerDerivation, map_neg,
    neg_eq_zero]
  convert map_zero (upperDerivation (R := R)) using 2
  ext i
  fin_cases i <;> simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The higher Serre relation $`(ad E_2)^2 E_1 = 0`: $`E_{01}` sends $`e_1` to $`e_0` and kills
$`e_0`. -/
private theorem lie_raisingDerivation_one_lie_raisingDerivation_one_raisingDerivation_zero :
    ⁅raisingDerivation (R := R) 1, ⁅raisingDerivation (R := R) 1, raisingDerivation (R := R) 0⁆⁆ =
      0 := by
  simp only [raisingDerivation_zero, raisingDerivation_one, lie_slDerivation_upperDerivation]
  convert map_zero (upperDerivation (R := R)) using 2
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The higher Serre relation $`(ad F_1)^4 F_2 = 0`, the mirror image of
{name}`ad_pow_raisingDerivation_zero`. -/
private theorem ad_pow_loweringDerivation_zero :
    (LieAlgebra.ad R (derivationLieAlgebra R (Octonion R)) (loweringDerivation 0) ^ 3)
      ⁅loweringDerivation (R := R) 0, loweringDerivation 1⁆ = 0 := by
  simp only [loweringDerivation_zero, loweringDerivation_one, pow_succ, pow_zero,
    one_apply_eq_self, mul_apply_eq_comp, LieAlgebra.ad_apply, neg_lie, neg_neg,
    ← lie_skew (lowerDerivation (R := R) _) (slDerivation _), lie_slDerivation_lowerDerivation,
    lie_lowerDerivation_lowerDerivation,
    ← lie_skew (lowerDerivation (R := R) _) (upperDerivation _),
    lie_upperDerivation_lowerDerivation, map_neg, LinearMap.neg_apply, neg_eq_zero]
  convert map_zero (lowerDerivation (R := R)) using 2
  simp only [coe_slOfVectors, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- The higher Serre relation $`(ad F_2)^2 F_1 = 0`, the mirror image of
{name}`lie_raisingDerivation_one_lie_raisingDerivation_one_raisingDerivation_zero`. -/
private theorem lie_loweringDerivation_one_lie_loweringDerivation_one_loweringDerivation_zero :
    ⁅loweringDerivation (R := R) 1,
      ⁅loweringDerivation (R := R) 1, loweringDerivation (R := R) 0⁆⁆ = 0 := by
  simp only [loweringDerivation_zero, loweringDerivation_one, lie_neg,
    lie_slDerivation_lowerDerivation, map_neg, neg_eq_zero]
  convert map_zero (lowerDerivation (R := R)) using 2
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The Cartan generators of $`\operatorname{Der} \mathbb{O}` commute. -/
private theorem lie_cartanDerivation_cartanDerivation :
    ∀ i j, ⁅cartanDerivation (R := R) i, cartanDerivation (R := R) j⁆ = 0 := by
  simp only [Fin.forall_fin_two, cartanDerivation_zero, cartanDerivation_one,
    ← LieHom.map_lie]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← map_zero (slDerivation (R := R))] <;> congr 1 <;>
    apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

/-- $`[E_i, F_i] = H_i` for the Chevalley generators of $`\operatorname{Der} \mathbb{O}`. -/
private theorem lie_raisingDerivation_loweringDerivation_self :
    ∀ i, ⁅raisingDerivation (R := R) i, loweringDerivation (R := R) i⁆ = cartanDerivation i := by
  simp only [Fin.forall_fin_two, cartanDerivation_zero, cartanDerivation_one,
    raisingDerivation_zero, raisingDerivation_one, loweringDerivation_zero,
    loweringDerivation_one, ← LieHom.map_lie, lie_upperDerivation_lowerDerivation, ← map_neg]
  constructor <;> congr 1 <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Ring.lie_def, Matrix.vecMulVec_apply]

/-- $`E_i` and $`F_j` commute for $`i \ne j`, for the Chevalley generators of
$`\operatorname{Der} \mathbb{O}`. -/
private theorem lie_raisingDerivation_loweringDerivation_of_ne :
    ∀ i j, i ≠ j → ⁅raisingDerivation (R := R) i, loweringDerivation (R := R) j⁆ = 0 := by
  simp only [Fin.forall_fin_two, raisingDerivation_zero, raisingDerivation_one,
    loweringDerivation_zero, loweringDerivation_one, ne_eq, not_true_eq_false,
    IsEmpty.forall_iff, zero_ne_one, one_ne_zero, not_false_eq_true, forall_const, true_and,
    and_true, lie_neg, ← lie_skew (upperDerivation _), lie_slDerivation_upperDerivation,
    lie_slDerivation_lowerDerivation, neg_eq_zero]
  constructor
  · convert map_zero (upperDerivation (R := R)) using 2
    ext i
    fin_cases i <;> simp
  · convert map_zero (lowerDerivation (R := R)) using 2
    ext i
    fin_cases i <;> simp [Matrix.transpose_single]

/-- $`E_j` is an eigenvector of $`ad H_i` of eigenvalue $`G_{2ij}`, for the Chevalley generators of
$`\operatorname{Der} \mathbb{O}`. -/
private theorem lie_cartanDerivation_raisingDerivation :
    ∀ i j, ⁅cartanDerivation (R := R) i, raisingDerivation (R := R) j⁆ =
    CartanMatrix.G₂ i j • raisingDerivation (R := R) j := by
  simp only [Fin.forall_fin_two, cartanDerivation_zero, cartanDerivation_one,
    raisingDerivation_zero, raisingDerivation_one, ← LieHom.map_lie,
    lie_slDerivation_upperDerivation, ← map_zsmul]
  -- Each of the four equations is an equality of vectors or of `sl₃` matrices; check it entrywise.
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> congr 1 <;> first
    | (apply Subtype.ext
       ext i j
       fin_cases i <;> fin_cases j <;>
         norm_num [CartanMatrix.G₂, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply])
    | (ext i
       fin_cases i <;> norm_num [CartanMatrix.G₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- $`F_j` is an eigenvector of $`ad H_i` of eigenvalue $`-G_{2ij}`, for the Chevalley generators of
$`\operatorname{Der} \mathbb{O}`. -/
private theorem lie_cartanDerivation_loweringDerivation :
    ∀ i j, ⁅cartanDerivation (R := R) i, loweringDerivation (R := R) j⁆ =
    -(CartanMatrix.G₂ i j • loweringDerivation (R := R) j) := by
  simp only [Fin.forall_fin_two, cartanDerivation_zero, cartanDerivation_one,
    loweringDerivation_zero, loweringDerivation_one, ← LieHom.map_lie,
    lie_slDerivation_lowerDerivation, ← map_neg, ← map_zsmul]
  -- Each of the four equations is an equality of vectors or of `sl₃` matrices; check it entrywise.
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> congr 1 <;> first
    | (apply Subtype.ext
       ext i j
       fin_cases i <;> fin_cases j <;>
         norm_num [CartanMatrix.G₂, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply])
    | (ext i
       fin_cases i <;> norm_num [CartanMatrix.G₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- *The Chevalley generators of $`\operatorname{Der} \mathbb{O}` satisfy Serre's relations of type
$`G_2`*, for Mathlib's Cartan matrix {name}`CartanMatrix.G₂`, over every commutative ring. -/
theorem isSerreSystem :
    IsSerreSystem R CartanMatrix.G₂ (cartanDerivation (R := R)) raisingDerivation
      loweringDerivation where
  lie_H_H := lie_cartanDerivation_cartanDerivation
  lie_E_F_self := lie_raisingDerivation_loweringDerivation_self
  lie_E_F_of_ne := lie_raisingDerivation_loweringDerivation_of_ne
  lie_H_E := lie_cartanDerivation_raisingDerivation
  lie_H_F := lie_cartanDerivation_loweringDerivation
  ad_pow_lie_E_E := by
    simp only [Fin.forall_fin_two, CartanMatrix.toNat_neg_G₂, pow_zero, one_apply_eq_self,
      lie_self, pow_one, LieAlgebra.ad_apply, ad_pow_raisingDerivation_zero,
      lie_raisingDerivation_one_lie_raisingDerivation_one_raisingDerivation_zero, and_self]
  ad_pow_lie_F_F := by
    simp only [Fin.forall_fin_two, CartanMatrix.toNat_neg_G₂, pow_zero, one_apply_eq_self,
      lie_self, pow_one, LieAlgebra.ad_apply, ad_pow_loweringDerivation_zero,
      lie_loweringDerivation_one_lie_loweringDerivation_one_loweringDerivation_zero, and_self]

/-! ### The homomorphism from the Serre algebra -/

/-- *The homomorphism from the split Lie algebra of type $`G_2` to
$`\operatorname{Der} \mathbb{O}`*, determined by the Chevalley generators of
{name}`TauCeti.Octonion.isSerreSystem` through the universal property of the Serre presentation. -/
noncomputable def g₂ToDerivationLieAlgebra :
    LieAlgebra.g₂ (R := R) →ₗ⁅R⁆ derivationLieAlgebra R (Octonion R) :=
  serreLift isSerreSystem

@[simp] theorem g₂ToDerivationLieAlgebra_serreH (i : Fin 2) :
    g₂ToDerivationLieAlgebra (serreH R CartanMatrix.G₂ i) = cartanDerivation i :=
  serreLift_serreH isSerreSystem i

@[simp] theorem g₂ToDerivationLieAlgebra_serreE (i : Fin 2) :
    g₂ToDerivationLieAlgebra (serreE R CartanMatrix.G₂ i) = raisingDerivation i :=
  serreLift_serreE isSerreSystem i

@[simp] theorem g₂ToDerivationLieAlgebra_serreF (i : Fin 2) :
    g₂ToDerivationLieAlgebra (serreF R CartanMatrix.G₂ i) = loweringDerivation i :=
  serreLift_serreF isSerreSystem i

/-! ### Generation -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie subalgebra of $`\operatorname{Der} \mathbb{O}` containing the special linear derivations
of the off-diagonal matrix units contains every special linear derivation: brackets of opposite
matrix units give the diagonal elements $`E_{ii} - E_{jj}`, and these together span
$`\mathfrak{sl}_3`. -/
private theorem slDerivation_mem {S : LieSubalgebra R (derivationLieAlgebra R (Octonion R))}
    (hsingle : ∀ i j (h : i ≠ j), slDerivation (single i j h (1 : R)) ∈ S)
    (M : LieAlgebra.SpecialLinear.sl (Fin 3) R) : slDerivation M ∈ S := by
  have hsingle' : ∀ i j (h : i ≠ j) (c : R), slDerivation (single i j h c) ∈ S := fun i j h c => by
    simpa [← _root_.map_smul] using S.smul_mem c (hsingle i j h)
  -- The pullback of `S` to `gl₃`, as a submodule of trace-zero matrices.
  let N : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
    (S.toSubmodule.comap slDerivation.toLinearMap).map (sl (Fin 3) R).incl.toLinearMap
  have hN : ∀ M : LieAlgebra.SpecialLinear.sl (Fin 3) R, slDerivation M ∈ S → M.val ∈ N :=
    fun M hM => ⟨M, hM, rfl⟩
  obtain ⟨M', hM', hMM'⟩ : M.val ∈ N := by
    refine mem_of_trace_eq_zero_of_single_mem (fun {p q} hpq c => ?_) (fun p q c => ?_)
      (LinearMap.mem_ker.mp M.property)
    · simpa using hN _ (hsingle' p q hpq c)
    · rcases eq_or_ne p q with rfl | hpq
      · simp
      · refine (val_singleSubSingle p q c).symm ▸ hN _ ?_
        rw [← lie_single_single_eq_singleSubSingle hpq, LieHom.map_lie]
        exact S.lie_mem (hsingle' _ _ _ _) (hsingle _ _ _)
  rwa [← Subtype.ext hMM']

/-- When $`3` is invertible, a Lie subalgebra of $`\operatorname{Der} \mathbb{O}` containing the
upper and lower vector derivations of the three basis vectors is everything: the bracket of the
upper vector derivation of $`e_i` with the lower one of $`e_j`, for $`i \ne j`, is $`-3` times the
special linear derivation of the matrix unit $`E_{ij}`, and every derivation is a sum of the three
families ({name}`TauCeti.Octonion.derivationOfTriple_surjective`). -/
theorem eq_top_of_upperDerivation_mem_of_lowerDerivation_mem [Invertible (3 : R)]
    {S : LieSubalgebra R (derivationLieAlgebra R (Octonion R))}
    (hu : ∀ i, upperDerivation (Pi.single i (1 : R)) ∈ S)
    (hl : ∀ i, lowerDerivation (Pi.single i (1 : R)) ∈ S) : S = ⊤ := by
  have hsingle : ∀ i j (h : i ≠ j), slDerivation (single i j h (1 : R)) ∈ S := by
    intro i j h
    have hm := S.smul_mem (-⅟(3 : R)) (S.lie_mem (hu i) (hl j))
    rw [lie_upperDerivation_lowerDerivation, ← _root_.map_smul] at hm
    convert hm using 2
    apply Subtype.ext
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [Matrix.single_apply, Matrix.vecMulVec_apply, h, ha, hb] <;> grind
  have hsingle_smul : ∀ (i : Fin 3) (r : R), Pi.single i r = r • Pi.single i (1 : R) := by
    intro i r
    simp [← Pi.single_smul]
  have hup : ∀ u, upperDerivation u ∈ S := fun u => by
    rw [← Finset.univ_sum_single u, map_sum]
    refine sum_mem fun i _ => ?_
    rw [hsingle_smul, _root_.map_smul]
    exact S.smul_mem _ (hu i)
  have hlow : ∀ t, lowerDerivation t ∈ S := fun t => by
    rw [← Finset.univ_sum_single t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [hsingle_smul, _root_.map_smul]
    exact S.smul_mem _ (hl i)
  refine eq_top_iff.2 fun D _ => ?_
  obtain ⟨⟨M, u, t⟩, rfl⟩ := derivationOfTriple_surjective D
  rw [derivationOfTriple_apply]
  exact add_mem (slDerivation_mem hsingle M) (add_mem (hup u) (hlow t))

/-- *The raising and lowering generators generate $`\operatorname{Der} \mathbb{O}`* when $`2` and
$`3` are invertible.

Brackets of the generators give the upper and lower vector derivations of $`e_0`, and the bracket of
two upper (lower) vector derivations gives twice the lower (upper) vector derivation of $`e_2`. The
vector derivations of all three basis vectors generate $`\operatorname{Der} \mathbb{O}` once $`3` is
invertible. -/
theorem lieSpan_range_raisingDerivation_union_range_loweringDerivation [Invertible (2 : R)]
    [Invertible (3 : R)] :
    LieSubalgebra.lieSpan R (derivationLieAlgebra R (Octonion R))
      (Set.range raisingDerivation ∪ Set.range loweringDerivation) = ⊤ := by
  set S := LieSubalgebra.lieSpan R (derivationLieAlgebra R (Octonion R))
      (Set.range raisingDerivation ∪ Set.range loweringDerivation)
  have hE : ∀ i, raisingDerivation i ∈ S := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hF : ∀ i, loweringDerivation i ∈ S := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hu1 : upperDerivation (Pi.single 1 1) ∈ S := hE 0
  have hl1 : lowerDerivation (Pi.single 1 1) ∈ S := by
    simpa using neg_mem (hF 0)
  have hu0 : upperDerivation (Pi.single 0 1) ∈ S := by
    have h := S.lie_mem (hE 1) hu1
    rw [raisingDerivation_one, lie_slDerivation_upperDerivation] at h
    convert h using 2
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hl0 : lowerDerivation (Pi.single 0 1) ∈ S := by
    have h := neg_mem (S.lie_mem (hF 1) hl1)
    rw [loweringDerivation_one, lie_slDerivation_lowerDerivation, ← map_neg, neg_neg] at h
    convert h using 2
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hl2 : lowerDerivation (Pi.single 2 1) ∈ S := by
    have h := S.smul_mem ⅟(2 : R) (S.lie_mem hu0 hu1)
    rw [lie_upperDerivation_upperDerivation, ← _root_.map_smul] at h
    convert h using 2
    ext i
    fin_cases i <;> simp [cross_apply]
  have hu2 : upperDerivation (Pi.single 2 1) ∈ S := by
    have h := S.smul_mem ⅟(2 : R) (S.lie_mem hl0 hl1)
    rw [lie_lowerDerivation_lowerDerivation, ← _root_.map_smul] at h
    convert h using 2
    ext i
    fin_cases i <;> simp [cross_apply]
  refine eq_top_of_upperDerivation_mem_of_lowerDerivation_mem (fun i => ?_) fun i => ?_
  · fin_cases i
    exacts [hu0, hu1, hu2]
  · fin_cases i
    exacts [hl0, hl1, hl2]

/-- *$`\operatorname{Der} \mathbb{O}` is a quotient of the split Lie algebra of type $`G_2`*: when
$`2` and $`3` are invertible, {name}`TauCeti.Octonion.g₂ToDerivationLieAlgebra` is surjective. -/
theorem g₂ToDerivationLieAlgebra_surjective [Invertible (2 : R)] [Invertible (3 : R)] :
    Function.Surjective (g₂ToDerivationLieAlgebra (R := R)) :=
  serreLift_surjective isSerreSystem
    lieSpan_range_raisingDerivation_union_range_loweringDerivation

/-- *The split Lie algebra of type $`G_2` has rank at least $`14`* over a commutative ring with the
strong rank condition in which $`2` and $`3` are invertible, since it surjects onto the
$`14`-dimensional $`\operatorname{Der} \mathbb{O}`. -/
theorem fourteen_le_rank_g₂ (R : Type*) [CommRing R] [StrongRankCondition R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    14 ≤ Module.rank R (LieAlgebra.g₂ (R := R)) := by
  have h := LinearMap.rank_le_of_surjective (g₂ToDerivationLieAlgebra (R := R)).toLinearMap
    g₂ToDerivationLieAlgebra_surjective
  rw [← Module.finrank_eq_rank, finrank_derivationLieAlgebra] at h
  exact_mod_cast h

end Octonion

end TauCeti
