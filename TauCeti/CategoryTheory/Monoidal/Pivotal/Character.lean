/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Semisimple.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The dimension character and the nonvanishing of the global dimension

Let $`C` be a pivotal category which is $`k`-linear, for an algebraically closed field $`k`, whose
tensor unit is simple with finite-dimensional endomorphisms. Reading the left dimension in $`k`
through {name}`TauCeti.endAlgEquivOfSimple` of $`k` and $`\mathbb{1}_C`, it is additive on
biproducts, $`1` on the unit, and multiplicative on tensor products, because every scalar acts
on every object in the same way from the left and from the right
({name}`TauCeti.leftDim_tensor_eq_comp_of_simple`). So it is a ring homomorphism from the
Grothendieck ring, the _left dimension character_ {forward}`TauCeti.SplitK0.leftDimChar` of
$`k` and $`C`, with a mirror {forward}`TauCeti.SplitK0.rightDimChar` of $`k` and $`C`; the
duality $`[X] \mapsto [X^\vee]` exchanges them, and they coincide in a spherical category.

For a fusion category over a field of characteristic zero this gives the theorem of
Etingof–Nikshych–Ostrik that the global dimension
$`\operatorname{globalDim}(C) = \sum_S \operatorname{leftDim}(S) \gg \operatorname{leftDim}(S^\vee)`
is nonzero:

1. the global dimension is the scalar $`\sum_S \chi([S])\,\chi([S^\vee])`, where $`\chi` is the left
   dimension character ({forward}`TauCeti.globalDim_eq_sum_leftDimChar_smul`);
2. the values of $`\chi` are algebraic integers, since the Grothendieck ring is a finitely generated
   abelian group ({name}`TauCeti.SplitK0.isIntegral_ringHom_apply`), so they lie in the algebraic
   closure of $`\mathbb{Q}` in $`k`, which embeds into $`\mathbb{C}` by some $`\sigma`;
3. every ring homomorphism $`\psi` from the Grothendieck ring to $`\mathbb{C}` satisfies
   $`\psi([S^\vee]) = \overline{\psi([S])}` ({name}`TauCeti.SplitK0.ringHom_apply_dual`);
4. so $`\sigma` sends the global dimension to $`\sum_S |\sigma(\chi([S]))|^2`, which is at least
   $`|\sigma(\chi([\mathbb{1}_C]))|^2 = 1`.

Characteristic zero is used exactly in the second step. It cannot be dropped: over an algebraically
closed field of characteristic $`p > 0`, the pointed fusion category of $`\mathbb{Z}/p`-graded
vector spaces has $`p` simple objects, each of dimension $`1` for its standard pivotal structure, so
its global dimension is $`p = 0`.

## Main declarations

* {forward}`TauCeti.SplitK0.leftDimChar` and {forward}`TauCeti.SplitK0.rightDimChar`: the left and
  right dimension characters of the Grothendieck ring;
* {forward}`TauCeti.globalDim_eq_sum_leftDimChar_smul`: the global dimension as a scalar;
* {forward}`TauCeti.SplitK0.rightDimChar_apply_eq_conj` and
  {forward}`TauCeti.norm_rightDim_eq_norm_leftDim`: over $`\mathbb{C}`, the right dimension
  character of a fusion category is the complex conjugate of the left one, so the two categorical
  dimensions of an object have the same absolute value;
* {forward}`TauCeti.endAlgEquivOfSimple_globalDim`: over $`\mathbb{C}`, the global dimension of a
  fusion category is $`\sum_S |\dim_L(S)|^2`;
* {forward}`TauCeti.globalDim_ne_zero`: the global dimension of a pivotal fusion category over a
  field of characteristic zero is nonzero.

## References

* P. Etingof, D. Nikshych, V. Ostrik, _On fusion categories_, Ann. of Math. *162* (2005),
  Theorem 2.3
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §§4.7, 7.21
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ComplexConjugate

universe w w' v u

namespace TauCeti

namespace SplitK0

section Character

variable (k : Type w') [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [HasKernels C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The left dimension, read in {lean}`k`, as a biproduct-additive invariant. -/
private noncomputable def leftDimInvariant : AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim X))
  map_iso _ _ e := by rw [leftDim_congr e]
  map_biprod X Y := by rw [leftDim_biprod, End.of_add, map_add]

/-- The right dimension, read in {lean}`k`, as a biproduct-additive invariant. -/
private noncomputable def rightDimInvariant : AdditiveInvariant C k where
  obj X := endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim X))
  map_iso _ _ e := by rw [rightDim_congr e]
  map_biprod X Y := by rw [rightDim_biprod, End.of_add, map_add]

/-- The _left dimension character_ of a pivotal category whose tensor unit is simple with
finite-dimensional endomorphisms over an algebraically closed field {lean}`k`: the ring homomorphism
from the Grothendieck ring to {lean}`k` sending the class of $`X` to its left dimension, read in
{lean}`k`. -/
noncomputable def leftDimChar : SplitK0 C →+* k :=
  liftRingHom (leftDimInvariant k C)
    (by simp [leftDimInvariant, leftDim_unit])
    (fun X Y ↦ by simp [leftDimInvariant, leftDim_tensor_eq_comp_of_simple k, mul_comm])

/-- The _right dimension character_ of a pivotal category whose tensor unit is simple with
finite-dimensional endomorphisms over an algebraically closed field {lean}`k`: the ring homomorphism
from the Grothendieck ring to {lean}`k` sending the class of $`X` to its right dimension, read in
{lean}`k`. -/
noncomputable def rightDimChar : SplitK0 C →+* k :=
  liftRingHom (rightDimInvariant k C)
    (by simp [rightDimInvariant, rightDim_unit])
    (fun X Y ↦ by simp [rightDimInvariant, rightDim_tensor_eq_comp_of_simple k, mul_comm])

variable {C}

/-- The left dimension character sends the class of {lean}`X` to the left dimension of {lean}`X`,
read in {lean}`k`. -/
@[simp]
theorem leftDimChar_of (X : C) :
    leftDimChar k C (of X) = endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim X)) :=
  liftRingHom_of _ _ _ X

/-- The right dimension character sends the class of {lean}`X` to the right dimension of {lean}`X`,
read in {lean}`k`. -/
@[simp]
theorem rightDimChar_of (X : C) :
    rightDimChar k C (of X) = endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim X)) :=
  liftRingHom_of _ _ _ X

/-- The left dimension of {lean}`X` is the value of the left dimension character at $`[X]` times the
identity of the unit. -/
theorem leftDimChar_of_smul_id (X : C) : leftDimChar k C (of X) • 𝟙 (𝟙_ C) = leftDim X := by
  rw [leftDimChar_of, endAlgEquivOfSimple_smul_id]

/-- The right dimension of {lean}`X` is the value of the right dimension character at $`[X]` times
the identity of the unit. -/
theorem rightDimChar_of_smul_id (X : C) : rightDimChar k C (of X) • 𝟙 (𝟙_ C) = rightDim X := by
  rw [rightDimChar_of, endAlgEquivOfSimple_smul_id]

/-- The left dimension character of the dual class is the right dimension character, since
{lean}`∀ X : C, leftDim Xᘁ = rightDim X`. -/
@[simp]
theorem leftDimChar_dual (x : SplitK0 C) : leftDimChar k C (dual x) = rightDimChar k C x := by
  refine DFunLike.congr_fun (hom_ext (f := (leftDimChar k C : SplitK0 C →+ k).comp dual)
    (g := (rightDimChar k C : SplitK0 C →+ k)) fun X ↦ ?_) x
  simp [leftDim_rightDual]

/-- The right dimension character of the dual class is the left dimension character, since
{lean}`∀ X : C, rightDim Xᘁ = leftDim X`. -/
@[simp]
theorem rightDimChar_dual (x : SplitK0 C) : rightDimChar k C (dual x) = leftDimChar k C x := by
  refine DFunLike.congr_fun (hom_ext (f := (rightDimChar k C : SplitK0 C →+ k).comp dual)
    (g := (leftDimChar k C : SplitK0 C →+ k)) fun X ↦ ?_) x
  simp [rightDim_rightDual]

/-- In a spherical category the left and right dimension characters agree. -/
theorem leftDimChar_eq_rightDimChar [SphericalCategory C] : leftDimChar k C = rightDimChar k C := by
  ext X
  simp [leftDim_eq_rightDim]

end Character

end SplitK0

section GlobalDim

variable (k : Type w') [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [HasKernels C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] [Fintype (SimpleClasses C)]

/-- The global dimension is the scalar $`\sum_S \chi([S])\,\chi([S^\vee])` times the identity of the
unit, where $`\chi` is the left dimension character. -/
theorem globalDim_eq_sum_leftDimChar_smul :
    globalDim C = (∑ S : SimpleClasses C,
      SplitK0.leftDimChar k C (SplitK0.of S.repr) *
        SplitK0.leftDimChar k C (SplitK0.of (S.repr)ᘁ)) • 𝟙 (𝟙_ C) := by
  rw [globalDim_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← SplitK0.leftDimChar_of_smul_id k S.repr, ← SplitK0.leftDimChar_of_smul_id k (S.repr)ᘁ,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

end GlobalDim

section Complex

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [Linear ℂ C] [MonoidalLinear ℂ C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C]

section Finite

variable [Finite (SimpleClasses C)]

/-- In a complex pivotal fusion category, the right dimension character is the complex conjugate
of the left dimension character, since characters of the Grothendieck ring are ⋆-characters. -/
theorem SplitK0.rightDimChar_apply_eq_conj (x : SplitK0 C) :
    SplitK0.rightDimChar ℂ C x = conj (SplitK0.leftDimChar ℂ C x) := by
  rw [← SplitK0.leftDimChar_dual, SplitK0.ringHom_apply_dual ℂ]

omit [EssentiallySmall.{w} C] in
/-- In a complex pivotal fusion category, the left and right categorical dimensions of an object
have the same absolute value. -/
theorem norm_rightDim_eq_norm_leftDim (X : C) :
    ‖endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (rightDim X))‖ =
      ‖endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X))‖ := by
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  rw [← SplitK0.rightDimChar_of, ← SplitK0.leftDimChar_of, SplitK0.rightDimChar_apply_eq_conj,
    RCLike.norm_conj]

end Finite

variable (C) [Fintype (SimpleClasses C)]

/-- In a complex pivotal fusion category, the global dimension, read as a complex number, is the
sum of the squared absolute values of the left dimensions of the simple classes. -/
theorem endAlgEquivOfSimple_globalDim :
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (globalDim C)) =
      ((∑ S : SimpleClasses C, ‖endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim S.repr))‖ ^ 2 : ℝ) :
        ℂ) := by
  rw [globalDim_eq_sum_leftDimChar_smul ℂ, End.of_smul, End.of_id, map_smul, map_one,
    smul_eq_mul, mul_one, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← SplitK0.dual_of, SplitK0.leftDimChar_dual, SplitK0.rightDimChar_apply_eq_conj,
    RCLike.mul_conj, SplitK0.leftDimChar_of]
  norm_cast

end Complex

section NeZero

variable (k : Type w') [Field k] [IsAlgClosed k] [CharZero k]
variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

include k in
/-- *The global dimension of a pivotal fusion category over a field of characteristic zero is
nonzero* (Etingof–Nikshych–Ostrik). Here {lean}`C` is pivotal, {lean}`k`-linear abelian and finite
semisimple over an algebraically closed field {lean}`k` of characteristic zero, with
finite-dimensional morphism spaces, simple tensor unit, and finitely many simple classes. -/
theorem globalDim_ne_zero : globalDim C ≠ 0 := by
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  let χ : SplitK0.{max u v} C →+* k := SplitK0.leftDimChar k C
  -- The values of `χ` are algebraic integers, so they lie in the algebraic closure of `ℚ` in `k`,
  -- which embeds into `ℂ`.
  have hχ (x : SplitK0 C) : χ x ∈ algebraicClosure ℚ k :=
    mem_algebraicClosure_iff'.2 (SplitK0.isIntegral_ringHom_apply χ x).tower_top
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ψ : SplitK0 C →+* ℂ := (σ : algebraicClosure ℚ k →+* ℂ).comp (χ.codRestrict _ hχ)
  intro h
  rw [globalDim_eq_sum_leftDimChar_smul k, smul_eq_zero,
    or_iff_left (CategoryTheory.id_ne_zero _)] at h
  -- Transport the vanishing scalar `∑ S, χ [S] * χ [Sᘁ]` to `ℂ` along `σ`.
  have h₁ : ∑ S : SimpleClasses C, ψ (SplitK0.of S.repr) * ψ (SplitK0.of (S.repr)ᘁ) = 0 := by
    have h₀ : ∑ S : SimpleClasses C, χ.codRestrict _ hχ (SplitK0.of S.repr) *
        χ.codRestrict _ hχ (SplitK0.of (S.repr)ᘁ) = 0 :=
      Subtype.ext (by simpa [χ] using h)
    simpa [ψ, map_sum, map_mul] using congrArg σ h₀
  -- Since `ψ [Sᘁ] = conj (ψ [S])`, the sum is `∑ S, |ψ [S]|²`.
  have h₂ : ∑ S : SimpleClasses C, Complex.normSq (ψ (SplitK0.of S.repr)) = 0 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_zero, ← h₁]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← SplitK0.dual_of, SplitK0.ringHom_apply_dual k ψ, Complex.mul_conj]
  -- But the term of the unit class is `|ψ 1|² = 1`.
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ Complex.normSq_nonneg _).1 h₂
    (SimpleClasses.classOf (𝟙_ C)) (Finset.mem_univ _)
  rw [← SplitK0.simpleBasis_apply, ← SplitK0.one_eq_simpleBasis, map_one, map_one] at h₃
  exact one_ne_zero h₃

end NeZero

end TauCeti
