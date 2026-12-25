/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Basic

set_option doc.verso true

/-!
# The group $`\operatorname{Spin}^c(n)` of the standard form on $`\mathbb{R}^n`

This file specializes the group $`\operatorname{Spin}^c(Q)` ({name}`CliffordAlgebra.spinCGroup`) to
the standard positive-definite form on $`\mathbb{R}^n`, as $`\operatorname{Spin}(n)`
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic")}`CliffordAlgebra.realCliffordSpinGroupZero`)
specializes $`\operatorname{Spin}(Q)`.

## Main definitions

* {forward}`CliffordAlgebra.realCliffordSpinCGroupZero` $`n`: the group $`\operatorname{Spin}^c(n)`
  of the standard positive-definite form on $`\mathbb{R}^n`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

namespace CliffordAlgebra

/-- *The group $`\operatorname{Spin}^c(n)`* of the standard positive-definite form on
$`\mathbb{R}^n`, for $`n \ge 1`. -/
abbrev realCliffordSpinCGroupZero (n : ℕ) [NeZero n] : Type :=
  spinCGroup (TauCeti.realCliffordForm n 0) (TauCeti.nondegenerate_realCliffordForm n 0).ne_zero

end CliffordAlgebra
