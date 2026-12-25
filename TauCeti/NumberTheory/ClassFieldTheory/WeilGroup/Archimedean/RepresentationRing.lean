/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The real Weil representation ring

Let $`K_\infty` be the Grothendieck ring of finite-dimensional semisimple continuous complex
representations of the Weil group $`W_{\mathbb{R}} = \mathbb{C}^\times \sqcup j\mathbb{C}^\times`
that are trivial on $`\mathbb{R}_{>0}`. As an abelian group it is free on the trivial character
$`1`, the sign character $`e` (trivial on $`\mathbb{C}^x`, with $`e(j) = -1`) and, for $`w \ge 1`,
the two-dimensional inductions
$`I_w = \operatorname{Ind}_{\mathbb{C}^x}^{W_{\mathbb{R}}} (z \mapsto (z / |z|)^w)`, with the
multiplication rules $`e^2 = 1`, $`e I_w = I_w` and $`I_a I_b = I_{a+b} + I_{|a-b|}`, where
$`I_0 = 1 + e`. Its elements record the archimedean Langlands parameters of algebraic automorphic
representations, as in Chenevier–Taïbi.

This file realises $`K_\infty` through characters. A representation trivial on $`\mathbb{R}_{>0}`
has a character determined by its restriction to the circle $`|z| = 1`, a Laurent polynomial in
$`t = z / |z|`, and by its trace at $`j`, an integer: every element of $`j\mathbb{C}^\times` is
conjugate to $`j` times a positive real. So {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing` is
the subring of $`\mathbb{Z}[T, T^{-1}] \times \mathbb{Z}` of pairs $`(f, c)` with
$`f(T^{-1}) = f(T)` and $`c \equiv f(1) \pmod 2`, which is the image of this character map: $`1`,
$`e` and $`I_w` have characters $`(1, 1)`, $`(1, -1)` and $`(T^w + T^{-w}, 0)`. The exponents of
$`T` are twice the weights of the parameter, so $`I_w` has weights $`\pm w / 2`. The comparison with
the Grothendieck ring of representations of
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic")}`TauCeti.ClassFieldTheory.WeilGroupReal`
is not made here.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing`: the ring $`K_\infty`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.character`: the injective character map to
  $`\mathbb{Z}[T, T^{-1}] \times \mathbb{Z}`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.sign` and
  {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.ind`: the elements $`e` and $`I_w`, the latter
  for every integer $`w`, with $`I_{-w} = I_w`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.basis`: the additive basis $`1, e, I_w`
  ($`w \ge 1`), indexed by {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.Irr`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.effectiveCone`: the classes of genuine
  representations.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.filtration`: the subgroups $`K_\infty^{\le w}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.ind_mul_ind`: $`I_a I_b = I_{a+b} + I_{a-b}`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.ind_zero`: $`I_0 = 1 + e`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.mem_effectiveCone_iff`: an element is effective
  exactly when all its basis coefficients are nonnegative.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.ind_mem_filtration_iff`:
  $`I_v \in K_\infty^{\le w}` exactly when $`|v| \le w` and $`|v| \equiv w \pmod 2`.
* {forward}`TauCeti.ClassFieldTheory.RealWeilRepRing.ind_mul_self_notMem_filtration`:
  $`K_\infty^{\le w}` is not closed under multiplication for $`w \ge 1`.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over $`\mathbb{Z}`
  and level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §2.1.
-/

public noncomputable section

open LaurentPolynomial Module

namespace TauCeti.ClassFieldTheory

/-- The subring of {lean}`ℤ[T;T⁻¹] × ℤ` of pairs $`(f, c)` with $`f(T^{-1}) = f(T)` and
$`c \equiv f(1) \pmod 2`. It is the image of the character map of {forward}`RealWeilRepRing`, which
records the restriction of a character of $`W_{\mathbb{R}}` to the circle and its value at $`j`. -/
def realWeilCharacterSubring : Subring (ℤ[T;T⁻¹] × ℤ) :=
  (RingHom.fst ℤ[T;T⁻¹] ℤ).eqLocus ((invert (R := ℤ)).toRingHom.comp (RingHom.fst ℤ[T;T⁻¹] ℤ)) ⊓
    ((eval₂ (Int.castRingHom (ZMod 2)) 1).comp (RingHom.fst ℤ[T;T⁻¹] ℤ)).eqLocus
      ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ[T;T⁻¹] ℤ))

/-- Membership in {name}`realWeilCharacterSubring`: invariance under $`T \mapsto T^{-1}` of the
first component, and agreement mod $`2` of its value at $`T = 1` with the second component. -/
@[simp]
theorem mem_realWeilCharacterSubring {x : ℤ[T;T⁻¹] × ℤ} :
    x ∈ realWeilCharacterSubring ↔
      invert x.1 = x.1 ∧ eval₂ (Int.castRingHom (ZMod 2)) 1 x.1 = (x.2 : ZMod 2) := by
  simp [realWeilCharacterSubring, RingHom.mem_eqLocus, eq_comm]

/-- The real Weil representation ring $`K_\infty` of virtual representations of $`W_{\mathbb{R}}`
trivial on $`\mathbb{R}_{>0}`, realised through their characters as the subring
{name}`realWeilCharacterSubring` of {lean}`ℤ[T;T⁻¹] × ℤ`. It is free as an abelian group on $`1`,
$`e` and the $`I_w` with $`w \ge 1`
({forward (full := TauCeti.ClassFieldTheory.RealWeilRepRing.basis)}`basis`). -/
def RealWeilRepRing : Type :=
  realWeilCharacterSubring

namespace RealWeilRepRing

instance : CommRing RealWeilRepRing :=
  inferInstanceAs (CommRing realWeilCharacterSubring)

/-- The character of a virtual representation: its restriction to the circle $`|z| = 1` of
$`\mathbb{C}^x`, as a Laurent polynomial in $`z`, together with its trace at $`j`. -/
def character : RealWeilRepRing →+* ℤ[T;T⁻¹] × ℤ :=
  realWeilCharacterSubring.subtype

/-- A virtual representation is determined by its character. -/
theorem character_injective : Function.Injective character :=
  Subtype.val_injective

private def mk (x : ℤ[T;T⁻¹] × ℤ) (hx : x ∈ realWeilCharacterSubring) : RealWeilRepRing :=
  ⟨x, hx⟩

/-- The character map identifies {name}`RealWeilRepRing` with {name}`realWeilCharacterSubring`. -/
theorem range_character : character.range = realWeilCharacterSubring :=
  Subring.range_subtype _

private theorem character_mem (x : RealWeilRepRing) : character x ∈ realWeilCharacterSubring :=
  x.property

/-- The restriction of a character to the circle is invariant under $`z \mapsto z^{-1}`, so the
weights of a parameter are symmetric under negation. -/
theorem invert_character_fst (x : RealWeilRepRing) : invert (character x).1 = (character x).1 :=
  (mem_realWeilCharacterSubring.1 (character_mem x)).1

/-- The constant term of the restriction to the circle and the trace of $`j` have the same
parity. -/
private theorem two_dvd_coeff_zero_add (x : RealWeilRepRing) :
    2 ∣ (character x).1.coeff 0 + (character x).2 := by
  have h := mem_realWeilCharacterSubring.1 (character_mem x)
  rw [eval₂_one_eq_coeff_zero_of_invert_eq_self _ h.1, eq_intCast,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := h.2
  omega

/-- The sign character $`e = \varepsilon_{\mathbb{C}/\mathbb{R}}`: trivial on $`\mathbb{C}^x`, with
$`e(j) = -1`. -/
def sign : RealWeilRepRing :=
  mk (1, -1) (mem_realWeilCharacterSubring.2 ⟨map_one _, by simp⟩)

/-- The induction
$`I_w = \operatorname{Ind}_{\mathbb{C}^x}^{W_{\mathbb{R}}} (z \mapsto (z / |z|)^w)`, of character
$`(T^w + T^{-w}, 0)`. It is defined for every integer {lean}`w`, with $`I_{-w} = I_w`
({forward}`ind_neg`) and $`I_0 = 1 + e` ({forward}`ind_zero`); for $`w \ge 1` it is the class of an
irreducible two-dimensional representation and a basis vector ({forward}`basis_ind`). -/
def ind (w : ℤ) : RealWeilRepRing :=
  mk (T w + T (-w), 0) (mem_realWeilCharacterSubring.2 ⟨by simp [add_comm], by
    simp only [map_add, eval₂_T, one_zpow, Units.val_one, Int.cast_zero]
    decide⟩)

/-- The character of $`e`. -/
@[simp]
theorem character_sign : character sign = (1, -1) :=
  (rfl)

/-- The character of $`I_w`. -/
@[simp]
theorem character_ind (w : ℤ) : character (ind w) = (T w + T (-w), 0) :=
  (rfl)

/-- $`e^2 = 1`. -/
@[simp]
theorem sign_mul_self : sign * sign = 1 :=
  character_injective (by simp)

/-- $`e^2 = 1`, as a square. -/
@[simp]
theorem sign_sq : sign ^ 2 = 1 := by
  rw [sq, sign_mul_self]

/-- $`e I_w = I_w`. -/
@[simp]
theorem sign_mul_ind (w : ℤ) : sign * ind w = ind w :=
  character_injective (by simp)

/-- $`I_w e = I_w`. -/
@[simp]
theorem ind_mul_sign (w : ℤ) : ind w * sign = ind w := by
  rw [mul_comm, sign_mul_ind]

/-- $`I_{-w} = I_w`. -/
@[simp]
theorem ind_neg (w : ℤ) : ind (-w) = ind w :=
  character_injective (by simp [add_comm])

/-- $`I_0 = 1 + e`: the induction of the trivial character of $`\mathbb{C}^x`. -/
@[simp]
theorem ind_zero : ind 0 = 1 + sign :=
  character_injective (by simp [Prod.ext_iff])

/-- The multiplication rule $`I_a I_b = I_{a+b} + I_{a-b}`; for $`a, b \ge 0` the last term is
$`I_{|a-b|}`, which is $`1 + e` when $`a = b`. -/
theorem ind_mul_ind (a b : ℤ) : ind a * ind b = ind (a + b) + ind (a - b) :=
  character_injective <| by
    simp only [map_add, map_mul, character_ind, Prod.mk_mul_mk, Prod.mk_add_mk, mul_zero, add_zero]
    congr 1
    simp only [add_mul, mul_add, ← T_add]
    ring_nf

/-- The sign character is not the trivial character. -/
theorem sign_ne_one : sign ≠ 1 := fun h ↦ by
  simpa using congrArg (fun x ↦ (character x).2) h

/-- $`I_{|w|} = I_w`. -/
@[simp]
theorem ind_abs (w : ℤ) : ind |w| = ind w := by
  rcases abs_choice w with h | h <;> rw [h]
  exact ind_neg w

/-! ### The basis -/

/-- Labels of the additive basis $`1, e, I_w` ($`w \ge 1`) of {name}`RealWeilRepRing`, the
isomorphism classes of irreducible representations of $`W_{\mathbb{R}}` trivial on
$`\mathbb{R}_{>0}`. -/
inductive Irr : Type
  /-- The trivial character $`1`. -/
  | one
  /-- The sign character $`e = \varepsilon_{\mathbb{C}/\mathbb{R}}`: trivial on $`\mathbb{C}^x`,
  with $`e(j) = -1`. -/
  | sign
  /-- The induced representation $`I_w` with $`w \ge 1`. -/
  | ind (w : ℕ+)
  deriving DecidableEq

namespace Irr

/-- The motivic weight, twice the largest weight: $`0` for $`1` and $`e`, and $`w` for $`I_w`. -/
def motivicWeight : Irr → ℕ
  | one => 0
  | sign => 0
  | ind w => w

/-- The motivic weight of $`1`. -/
@[simp]
theorem motivicWeight_one : one.motivicWeight = 0 :=
  (rfl)

/-- The motivic weight of $`e`. -/
@[simp]
theorem motivicWeight_sign : sign.motivicWeight = 0 :=
  (rfl)

/-- The motivic weight of $`I_w`. -/
@[simp]
theorem motivicWeight_ind (w : ℕ+) : (ind w).motivicWeight = w :=
  (rfl)

end Irr

private def basisFun : Irr → RealWeilRepRing
  | .one => 1
  | .sign => sign
  | .ind w => ind w

private def coeffFun (x : RealWeilRepRing) : Irr → ℤ
  | .one => ((character x).1.coeff 0 + (character x).2) / 2
  | .sign => ((character x).1.coeff 0 - (character x).2) / 2
  | .ind w => (character x).1.coeff w

private def coeffs : RealWeilRepRing →+ (Irr → ℤ) :=
  AddMonoidHom.mk' coeffFun fun x y ↦ funext fun i ↦ by
    have hx := two_dvd_coeff_zero_add x
    have hy := two_dvd_coeff_zero_add y
    cases i <;> simp only [coeffFun, map_add, Prod.fst_add, Prod.snd_add,
      AddMonoidAlgebra.coeff_add, add_apply, Pi.add_apply] <;> omega

private theorem coeffs_basisFun (j : Irr) : coeffs (basisFun j) = Pi.single j 1 := by
  funext i
  rcases j with _ | _ | w'
  · cases i <;> simp [coeffs, coeffFun, basisFun, ← T_zero, T_apply]
  · cases i <;> simp [coeffs, coeffFun, basisFun, ← T_zero, T_apply]
  · rcases i with _ | _ | w
    · simp [coeffs, coeffFun, basisFun, @eq_comm ℤ 0]
    · simp [coeffs, coeffFun, basisFun, @eq_comm ℤ 0]
    · rcases eq_or_ne w' w with rfl | h
      · simp [coeffs, coeffFun, basisFun]
      · simp [coeffs, coeffFun, basisFun, h.symm]

private theorem linearIndependent_basisFun : LinearIndependent ℤ basisFun := by
  refine LinearIndependent.of_comp coeffs.toIntLinearMap ?_
  have : ⇑coeffs.toIntLinearMap ∘ basisFun = fun i ↦ Pi.single i 1 := funext coeffs_basisFun
  rw [this]
  exact Pi.linearIndependent_single_one Irr ℤ

private theorem ind_mem_span (w : ℤ) : ind w ∈ Submodule.span ℤ (Set.range basisFun) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ind_zero]
    exact add_mem (Submodule.subset_span ⟨.one, rfl⟩) (Submodule.subset_span ⟨.sign, rfl⟩)
  · rw [← ind_abs, ← Int.natCast_natAbs]
    exact Submodule.subset_span ⟨.ind ⟨w.natAbs, Int.natAbs_pos.2 hw⟩, rfl⟩

private theorem exists_mem_span_character_eq (p : ℤ[T;T⁻¹]) :
    ∃ y ∈ Submodule.span ℤ (Set.range basisFun), character y = (p + invert p, 0) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨y, hy, hy'⟩ := hp
    obtain ⟨z, hz, hz'⟩ := hq
    refine ⟨y + z, add_mem hy hz, ?_⟩
    rw [map_add, hy', hz', map_add, Prod.mk_add_mk, add_zero, add_add_add_comm]
  | C_mul_T n a =>
    refine ⟨a • ind n, Submodule.smul_mem _ _ (ind_mem_span n), ?_⟩
    simp only [map_zsmul, character_ind, Prod.smul_mk, smul_zero, smul_eq_C_mul, mul_add, map_mul,
      invert_C, invert_T]

private theorem span_basisFun : ⊤ ≤ Submodule.span ℤ (Set.range basisFun) := by
  intro x _
  obtain ⟨y, hy, hy'⟩ := exists_mem_span_character_eq (trunc (character x).1).toLaurent
  have h2 := two_dvd_coeff_zero_add x
  have hf := toLaurent_trunc_add_invert (character x).1
  rw [invert_character_fst, sub_eq_iff_eq_add] at hf
  have hx : x = (((character x).2 - (character x).1.coeff 0) / 2) • 1 +
      ((-(character x).1.coeff 0 - (character x).2) / 2) • sign + y := by
    refine character_injective (Prod.ext ?_ ?_)
    · have hab : ((character x).2 - (character x).1.coeff 0) / 2 +
          (-(character x).1.coeff 0 - (character x).2) / 2 = -(character x).1.coeff 0 := by omega
      simp only [map_add, map_zsmul, map_one, character_sign, hy', hf, Prod.fst_add, Prod.smul_fst,
        Prod.fst_one]
      rw [← add_smul, hab, smul_eq_C_mul, mul_one, map_neg]
      abel
    · simp only [map_add, map_zsmul, map_one, character_sign, hy', Prod.snd_add, Prod.smul_snd,
        Prod.snd_one, smul_eq_mul, mul_one, mul_neg, add_zero]
      omega
  rw [hx]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.one, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.sign, rfl⟩))) hy

/-- The additive basis $`1, e, I_w` ($`w \ge 1`) of $`K_\infty`. -/
def basis : Basis Irr ℤ RealWeilRepRing :=
  Basis.mk linearIndependent_basisFun span_basisFun

private theorem basis_eq_basisFun (i : Irr) : basis i = basisFun i :=
  Basis.mk_apply _ _ _

/-- The basis vector labelled {name (full := TauCeti.ClassFieldTheory.RealWeilRepRing.Irr.one)}`one`
is $`1`. -/
@[simp]
theorem basis_one : basis .one = 1 :=
  basis_eq_basisFun .one

/-- The basis vector labelled {name}`sign` is $`e`. -/
@[simp]
theorem basis_sign : basis .sign = sign :=
  basis_eq_basisFun .sign

/-- The basis vector labelled {lean}`ind w` is $`I_w`. -/
@[simp]
theorem basis_ind (w : ℕ+) : basis (.ind w) = ind w :=
  basis_eq_basisFun (.ind w)

/-- For a nonzero integer {lean}`w`, the basis vector labelled {lean}`ind |w|` is $`I_w`. -/
theorem basis_ind_natAbs {w : ℤ} (hw : w ≠ 0) : basis (.ind w.natAbs.toPNat') = ind w := by
  rw [basis_ind, PNat.toPNat'_coe (Int.natAbs_pos.2 hw), Int.natCast_natAbs, ind_abs]

private theorem basis_repr_eq_coeffs (x : RealWeilRepRing) (i : Irr) :
    basis.repr x i = coeffs x i := by
  have : basis.coord i = LinearMap.proj i ∘ₗ coeffs.toIntLinearMap :=
    basis.ext fun j ↦ by
      rw [Basis.coord_apply, Basis.repr_self]
      simp [basis_eq_basisFun, coeffs_basisFun, Finsupp.single_apply, Pi.single_apply]
  simpa using LinearMap.congr_fun this x

/-- The coefficient of $`1` is the average of the constant term of the restriction to the circle
and the trace of $`j`. -/
theorem basis_repr_one (x : RealWeilRepRing) :
    basis.repr x .one = ((character x).1.coeff 0 + (character x).2) / 2 :=
  basis_repr_eq_coeffs x .one

/-- The coefficient of $`e` is half the difference of the constant term of the restriction to the
circle and the trace of $`j`. -/
theorem basis_repr_sign (x : RealWeilRepRing) :
    basis.repr x .sign = ((character x).1.coeff 0 - (character x).2) / 2 :=
  basis_repr_eq_coeffs x .sign

/-- The coefficient of $`I_w` is the coefficient of $`T^w` in the restriction to the circle. -/
theorem basis_repr_ind (x : RealWeilRepRing) (w : ℕ+) :
    basis.repr x (.ind w) = (character x).1.coeff w :=
  basis_repr_eq_coeffs x (.ind w)

/-! ### The effective cone -/

/-- The effective cone: the classes of genuine representations, the $`\mathbb{N}`-linear
combinations of the basis $`1, e, I_w`. -/
def effectiveCone : AddSubmonoid RealWeilRepRing :=
  AddSubmonoid.closure (Set.range basis)

/-- An element is effective exactly when all its basis coefficients are nonnegative. -/
theorem mem_effectiveCone_iff {x : RealWeilRepRing} :
    x ∈ effectiveCone ↔ ∀ i, 0 ≤ basis.repr x i := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy => exact fun i ↦ by simpa using add_nonneg (hx i) (hy i)
  · rw [← basis.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx i)
    dsimp only
    rw [hn, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) n

/-- Every basis vector is effective. -/
theorem basis_mem_effectiveCone (i : Irr) : basis i ∈ effectiveCone :=
  AddSubmonoid.subset_closure (Set.mem_range_self i)

/-- The trivial character is effective. -/
@[simp]
theorem one_mem_effectiveCone : (1 : RealWeilRepRing) ∈ effectiveCone :=
  basis_one ▸ basis_mem_effectiveCone .one

/-- The sign character is effective. -/
@[simp]
theorem sign_mem_effectiveCone : sign ∈ effectiveCone :=
  basis_sign ▸ basis_mem_effectiveCone .sign

/-- Every $`I_w` is effective, also $`I_0 = 1 + e`. -/
@[simp]
theorem ind_mem_effectiveCone (w : ℤ) : ind w ∈ effectiveCone := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ind_zero ▸ add_mem one_mem_effectiveCone sign_mem_effectiveCone
  · exact basis_ind_natAbs hw ▸ basis_mem_effectiveCone _

/-! ### The weight filtration -/

/-- The subgroup $`K_\infty^{\le w}` spanned by the $`I_v` with $`0 < v \le w` and
$`v \equiv w \pmod 2`, together with $`1` and $`e` when {lean}`w` is even: the basis vectors of
motivic weight at most {lean}`w` and of the parity of {lean}`w`. It is not a subring
({forward}`ind_mul_self_notMem_filtration`). -/
def filtration (w : ℕ) : Submodule ℤ RealWeilRepRing :=
  Submodule.span ℤ (basis '' {i | i.motivicWeight ≤ w ∧ i.motivicWeight ≡ w [MOD 2]})

/-- An element lies in $`K_\infty^{\le w}` exactly when every basis vector occurring in it has
motivic weight at most {lean}`w` and of the parity of {lean}`w`. -/
theorem mem_filtration_iff {w : ℕ} {x : RealWeilRepRing} :
    x ∈ filtration w ↔
      ∀ i, basis.repr x i ≠ 0 → i.motivicWeight ≤ w ∧ i.motivicWeight ≡ w [MOD 2] := by
  rw [filtration, Basis.mem_span_image]
  simp [Set.subset_def]

/-- A basis vector lies in $`K_\infty^{\le w}` exactly when its motivic weight is at most {lean}`w`
and of the parity of {lean}`w`. -/
@[simp]
theorem basis_mem_filtration_iff {w : ℕ} {i : Irr} :
    basis i ∈ filtration w ↔ i.motivicWeight ≤ w ∧ i.motivicWeight ≡ w [MOD 2] :=
  Basis.self_mem_span_image _

/-- $`1 \in K_\infty^{\le w}` exactly when {lean}`w` is even. -/
@[simp]
theorem one_mem_filtration_iff {w : ℕ} : (1 : RealWeilRepRing) ∈ filtration w ↔ Even w := by
  rw [← basis_one, basis_mem_filtration_iff]
  simp [Nat.ModEq, Nat.even_iff, eq_comm]

/-- $`e \in K_\infty^{\le w}` exactly when {lean}`w` is even. -/
@[simp]
theorem sign_mem_filtration_iff {w : ℕ} : sign ∈ filtration w ↔ Even w := by
  rw [← basis_sign, basis_mem_filtration_iff]
  simp [Nat.ModEq, Nat.even_iff, eq_comm]

/-- $`I_v \in K_\infty^{\le w}` exactly when $`|v| \le w` and $`|v| \equiv w \pmod 2`; for $`v = 0`
this says that {lean}`w` is even. -/
@[simp]
theorem ind_mem_filtration_iff {w : ℕ} (v : ℤ) :
    ind v ∈ filtration w ↔ v.natAbs ≤ w ∧ v.natAbs ≡ w [MOD 2] := by
  rw [← ind_abs, ← Int.natCast_natAbs]
  rcases Nat.eq_zero_or_pos v.natAbs with h | h
  · rw [h]
    refine ⟨fun hv ↦ mem_filtration_iff.1 hv .one ?_, fun hv ↦ ?_⟩
    · simp [basis_repr_one]
    · have hw : Even w := by simpa [Nat.ModEq, Nat.even_iff, eq_comm] using hv.2
      rw [Nat.cast_zero, ind_zero]
      exact add_mem (one_mem_filtration_iff.2 hw) (sign_mem_filtration_iff.2 hw)
  · obtain ⟨u, hu⟩ : ∃ u : ℕ+, (u : ℕ) = v.natAbs := ⟨v.natAbs.toPNat h, rfl⟩
    rw [← hu, ← basis_ind, basis_mem_filtration_iff, Irr.motivicWeight_ind]

/-- $`K_\infty^{\le w} \subseteq K_\infty^{\le w+2}`. -/
theorem filtration_le_filtration_add_two (w : ℕ) : filtration w ≤ filtration (w + 2) :=
  Submodule.span_mono <| Set.image_mono fun _ hi ↦
    ⟨hi.1.trans (Nat.le_add_right w 2), hi.2.trans (Nat.add_mod_right w 2).symm⟩

/-- For $`w \ge 1`, $`I_w^2` does not lie in $`K_\infty^{\le w}`, because it contains $`I_{2w}`,
although $`I_w` does ({name}`ind_mem_filtration_iff`). -/
theorem ind_mul_self_notMem_filtration {w : ℕ} (hw : 0 < w) :
    ind w * ind w ∉ filtration w := fun h ↦ by
  rw [ind_mul_ind, mem_filtration_iff] at h
  obtain ⟨u, hu⟩ : ∃ u : ℕ+, (u : ℕ) = 2 * w := ⟨(2 * w).toPNat (by omega), rfl⟩
  have := h (.ind u) (by
    rw [basis_repr_ind, hu]
    simp only [map_add, character_ind, Prod.fst_add, AddMonoidAlgebra.coeff_add, add_apply,
      T_apply]
    split_ifs <;> omega)
  rw [Irr.motivicWeight_ind, hu] at this
  omega

end RealWeilRepRing

end TauCeti.ClassFieldTheory
