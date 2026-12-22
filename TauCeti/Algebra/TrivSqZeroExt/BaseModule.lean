/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The base ring as a module over a trivial square-zero extension

Mathlib's {name}`TrivSqZeroExt.algebraBase` makes a commutative ring $`R` a left module over
{forward_lean}`TrivSqZeroExt R M` through the projection {forward_lean (ns := TrivSqZeroExt)}`fst`;
{forward}`TrivSqZeroExt.algebraBase_smul` records that $`b \cdot r = \operatorname{fst}(b) \cdot r`.
Its right-hand counterpart is {forward}`TrivSqZeroExt.moduleMulOppositeBase`: any semiring $`R` is a
right {forward_lean}`TrivSqZeroExt R M`-module, that is, a
{forward_lean}`(TrivSqZeroExt R M)ᵐᵒᵖ`-module, through {forward_lean (ns := TrivSqZeroExt)}`fst`, so
that $`M` acts by zero ({forward}`TrivSqZeroExt.moduleMulOppositeBase_smul`). For commutative $`R`
the two actions agree ({forward}`TrivSqZeroExt.isCentralScalar_base`). Over the dual numbers
$`k[\varepsilon]` these are the left and right modules $`k[\varepsilon] / (\varepsilon)`.
-/

public section

open MulOpposite

namespace TrivSqZeroExt

section Left

variable {R : Type*} {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

attribute [local instance] algebraBase

/-- {lean}`(b : TrivSqZeroExt R M)` acts on {lean}`R`, through {name}`TrivSqZeroExt.algebraBase`, by
multiplication by {lean}`fst b`. -/
@[simp]
theorem algebraBase_smul (b : TrivSqZeroExt R M) (r : R) : b • r = fst b * r :=
  (rfl)

end Left

section Right

variable (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- {lean}`R` as a right module over {lean}`TrivSqZeroExt R M` through {name}`fst`:
$`r \cdot b = r \cdot \operatorname{fst}(b)`. Not an instance, like
{name}`TrivSqZeroExt.algebraBase`: it is a non-canonical choice of right action on {lean}`R`. -/
abbrev moduleMulOppositeBase : Module (TrivSqZeroExt R M)ᵐᵒᵖ R :=
  Module.compHom R (RingHom.op (fstHom ℕ R M).toRingHom)

attribute [local instance] moduleMulOppositeBase

variable {R M}

/-- {lean}`(b : (TrivSqZeroExt R M)ᵐᵒᵖ)` acts on {lean}`R` by right multiplication by
{lean}`fst (unop b)`.
-/
@[simp]
theorem moduleMulOppositeBase_smul (b : (TrivSqZeroExt R M)ᵐᵒᵖ) (r : R) :
    b • r = r * fst (unop b) :=
  (rfl)

end Right

section Central

variable (R : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

attribute [local instance] algebraBase moduleMulOppositeBase

/-- Over a commutative semiring {lean}`R`, the left action {name}`TrivSqZeroExt.algebraBase` and the
right action {name}`TrivSqZeroExt.moduleMulOppositeBase` of {lean}`TrivSqZeroExt R M` on {lean}`R`
agree, so {lean}`R` is a {lean}`TrivSqZeroExt R M`-bimodule with central scalars. -/
theorem isCentralScalar_base : IsCentralScalar (TrivSqZeroExt R M) R :=
  ⟨fun b r ↦ by rw [moduleMulOppositeBase_smul, unop_op, algebraBase_smul, mul_comm]⟩

end Central

end TrivSqZeroExt
