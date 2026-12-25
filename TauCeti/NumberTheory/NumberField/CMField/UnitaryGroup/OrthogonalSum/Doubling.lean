/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Doubling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The doubled space

Let $`E` be a CM field, $`V = (J, x)` a hermitian space with an adelic frame of signs $`s`, and
$`V^- = (-J, (x_{\infty}, x_f c))` its negative for a finite adele $`c` with
$`\operatorname{conj}(c) \cdot c = -1` ({name}`TauCeti.FramedHermitianSpace.neg`). The doubled space
$`V \oplus V^-` has Gram matrix $`\operatorname{diag}(J, -J)`, which is split over the empty core by
the diagonal $`k = (1; 1)` and the antidiagonal $`l = \tfrac{1}{2} (J^{-1}; -J^{-1})`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.doublingSplitting`: the diagonal splitting of
  $`V \oplus V^-` over the standard space on the empty index type.

## Provenance

Ported from the source's diagonal splitting construction in the files
[src/Lib/Weil/MixedModel/IsotropicSplitting.lean][IsotropicSplitting] and
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[IsotropicSplitting]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/IsotropicSplitting.lean
[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- The *diagonal splitting* of the doubled space $`V \oplus V^-` over the standard space on the
empty index type, with isotropic frames the diagonal $`k = (1; 1)` and the antidiagonal
$`l = \tfrac{1}{2} (J^{-1}; -J^{-1})`. -/
noncomputable def doublingSplitting :
    IsotropicSplitting (V.sum (V.neg hc)).gram (standard E Empty).gram ι :=
  (IsotropicSplitting.doubling V.isHermitian_gram V.isUnit_gram _).copy
    (A' := (V.sum (V.neg hc)).gram) (A₀' := (standard E Empty).gram) (by rw [gram_sum, gram_neg])
    rfl

/-- The frame $`k` of the diagonal splitting of $`V \oplus V^-` is the diagonal $`(1; 1)`. -/
@[simp]
theorem doublingSplitting_k : (V.doublingSplitting hc).k = fromRows 1 1 := by
  simp [doublingSplitting]

/-- The core embedding of the diagonal splitting of $`V \oplus V^-` is zero, the core being empty.
-/
@[simp]
theorem doublingSplitting_ι : (V.doublingSplitting hc).ι = 0 :=
  Subsingleton.elim _ _

/-- The frame $`l` of the diagonal splitting of $`V \oplus V^-` is the antidiagonal
$`\tfrac{1}{2} (J^{-1}; -J^{-1})`.
-/
@[simp]
theorem doublingSplitting_l :
    (V.doublingSplitting hc).l = fromRows ((⅟2 : E) • V.gram⁻¹) (-((⅟2 : E) • V.gram⁻¹)) := by
  simp [doublingSplitting]

end FramedHermitianSpace

end TauCeti
