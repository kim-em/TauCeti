/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Basic

set_option doc.verso true

/-!
# Hom spaces of a C\*-category as Hilbert C\*-modules

In a C\*-category, the Hom space $`X \longrightarrow Y` is a right Hilbert module over the
C\*-algebra $`\operatorname{End}(X)`: the right action of $`a : \operatorname{End}(X)` is
precomposition, $`f a = a \gg f` in categorical notation, and the
$`\operatorname{End}(X)`-valued inner product is $`\langle f, g\rangle = f^\dagger g`, that is
$`g \gg \operatorname{dagger}(f)`. The module norm is the given Hom norm, by the C\*-identity
$`\|f\|^2 = \|f^\dagger f\|`. Following Tau Ceti's convention for right Hilbert modules, this is
the instance {forward}`TauCeti.CStarCategory.instCStarModule` of
{name}`CStarModule` $`(\operatorname{End}(X))^{\mathrm{mop}}\ (X \longrightarrow Y)`, built on
Mathlib's action {name}`SMul` $`(\operatorname{End}(X))^{\mathrm{mop}}\ (X \longrightarrow Y)`.
It makes the Hilbert-module theory, such as Cauchy–Schwarz, norm recovery and Paschke's
inequality, available on Hom spaces.

Read through this instance, its norm recovery says that $`\|f\|` is the largest value of
$`\|g^\dagger f\|` over $`\|g\| \le 1`, and its norm monotonicity says that
$`f^\dagger f \le g^\dagger g` implies $`\|f\| \le \|g\|`. The conjugation bounds, which use only
the C\*-identity and the order on $`\operatorname{End}(X)`, are in
{module}`TauCeti.Analysis.CStarAlgebra.Category.Basic`, and the operator-order composition bounds
{name (scope := "TauCeti.Analysis.CStarAlgebra.Category.Order")}`CategoryTheory.End.self_comp_dagger_comp_le`
(giving operator-order Cauchy–Schwarz when specialized to $`\operatorname{dagger}(g)`) are in
{module -checked}`TauCeti.Analysis.CStarAlgebra.Category.Order`.

The polarization identity for $`f^\dagger g` holds in any complex linear dagger category
({name}`TauCeti.comp_dagger_polarization`).

## Main declarations

* {forward}`TauCeti.CStarCategory.instCStarModule`: $`X \longrightarrow Y` is a right Hilbert
  $`\operatorname{End}(X)`-module.
* {forward}`TauCeti.CStarCategory.isGreatest_norm_comp_dagger`: $`\|f\|` is the largest value of
  $`\|g^\dagger f\|` over arrows $`g` of norm at most one.
* {forward}`TauCeti.CStarCategory.norm_le_norm_of_self_comp_dagger_le`:
  $`f^\dagger f \le g^\dagger g` implies $`\|f\| \le \|g\|`.

## References

* P. Ghez, R. Lima, J. E. Roberts, _W\*-categories_, Pacific J. Math. 120 (1985), 79–109.
* P. D. Mitchener, _C\*-categories_, Proc. London Math. Soc. 84 (2002), 375–404.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti.CStarCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] {X Y : C}

/-- The Hom space $`X \longrightarrow Y` of a C*-category is a right Hilbert module over the
C*-algebra {lean}`End X`, with right action by precomposition and inner product
$`\langle f, g\rangle = f^\dagger g`, that is $`g \gg \operatorname{dagger}(f)`. -/
instance instCStarModule (X Y : C) : CStarModule (End X)ᵐᵒᵖ (X ⟶ Y) where
  inner f g := MulOpposite.op (.of (g ≫ dagger f))
  inner_add_right := by
    intro f g h
    rw [← MulOpposite.op_add]
    congr 1
    ext
    simp
  inner_self_nonneg := MulOpposite.op_nonneg.2 (End.self_comp_dagger_nonneg _)
  inner_self {f} := by
    rw [MulOpposite.op_eq_zero_iff, End.ext_iff, End.zero_asHom]
    exact self_comp_dagger_eq_zero
  inner_smul_right {a f g} := by
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_mul]
    congr 1
    ext
    simp [End.smul_left]
  inner_smul_right_complex := by
    intro z f g
    rw [← MulOpposite.op_smul]
    congr 1
    ext
    simp
  star_inner f g := by
    rw [← MulOpposite.op_star]
    congr 1
    ext
    simp
  norm_eq_sqrt_norm_inner_self f := by
    rw [MulOpposite.norm_op, End.norm_of, norm_self_comp_dagger, Real.sqrt_sq (norm_nonneg f)]

/-- The {lean}`(End X)ᵐᵒᵖ`-valued inner product of the Hilbert module $`X \longrightarrow Y`. -/
theorem inner_def (f g : X ⟶ Y) :
    inner (End X)ᵐᵒᵖ f g = MulOpposite.op (.of (g ≫ dagger f)) := (rfl)

/-- The {lean}`End X`-valued inner product of the Hilbert module $`X \longrightarrow Y` is
$`\langle f, g\rangle = f^\dagger g`, that is {lean}`g ≫ dagger f`. -/
@[simp] theorem unop_inner (f g : X ⟶ Y) :
    MulOpposite.unop (inner (End X)ᵐᵒᵖ f g) = .of (g ≫ dagger f) := (rfl)

/-- Composition with $`g : Y \longrightarrow Z`, from the Hilbert module $`X \longrightarrow Y` to
$`X \longrightarrow Z`, has adjoint composition with {lean}`dagger g`:
$`\langle f \gg g, h\rangle = \langle f, h \gg \operatorname{dagger}(g)\rangle`. -/
theorem inner_comp_left {Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
    inner (End X)ᵐᵒᵖ (f ≫ g) h = inner (End X)ᵐᵒᵖ f (h ≫ dagger g) := by
  simp [inner_def]

/-- Norm recovery: $`\|f\|` is the largest value of $`\|g^\dagger f\|`, that is
{lean}`∀ g : X ⟶ Y, ‖f ≫ dagger g‖ ≤ ‖f ≫ dagger g‖`, over arrows $`g : X \longrightarrow Y` of norm
at most one. -/
theorem isGreatest_norm_comp_dagger (f : X ⟶ Y) :
    IsGreatest {‖f ≫ dagger g‖ | (g : X ⟶ Y) (_ : ‖g‖ ≤ 1)} ‖f‖ := by
  simpa only [unop_inner, End.norm_of] using
    CStarModule.isGreatest_norm_unop_inner (A := End X) f

/-- Norms are monotone in $`f^\dagger f`: for arrows $`f : X \longrightarrow Y` and
$`g : X \longrightarrow Z` with $`f^\dagger f \le g^\dagger g` in {lean}`End X`, that is
$`f \gg \operatorname{dagger}(f) \le g \gg \operatorname{dagger}(g)`, we have $`\|f\| \le \|g\|`. -/
theorem norm_le_norm_of_self_comp_dagger_le {Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : End.of (f ≫ dagger f) ≤ End.of (g ≫ dagger g)) : ‖f‖ ≤ ‖g‖ :=
  CStarModule.norm_le_of_inner_self_le (A := (End X)ᵐᵒᵖ) (MulOpposite.op_le_op.2 h)

end TauCeti.CStarCategory
