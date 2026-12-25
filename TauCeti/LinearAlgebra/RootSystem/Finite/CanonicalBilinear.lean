/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of the canonical bilinear form on two roots

For a finite root pairing over a linearly ordered commutative ring, the canonical bilinear form
{name}`RootPairing.RootForm` of two roots $`\alpha_i`, $`\alpha_j` has the same sign as the pairing
$`\langle \alpha_i, \alpha_j^\vee \rangle`. Mathlib records this for the form
{name}`RootPairing.posRootForm` restricted to the span of the roots and for
{name}`RootPairing.pairingIn`; this file states it for {name}`RootPairing.RootForm` and
{name}`RootPairing.pairing` themselves, with no integrality hypothesis.

## Main results

* {forward}`RootPairing.zero_lt_rootForm_root_root_iff`:
  $`0 < B(\alpha_i, \alpha_j) \iff 0 < \langle \alpha_i, \alpha_j^\vee \rangle`.
* {forward}`RootPairing.rootForm_root_root_le_zero_iff`:
  $`B(\alpha_i, \alpha_j) \le 0 \iff \langle \alpha_i, \alpha_j^\vee \rangle \le 0`.
* {forward}`RootPairing.rootForm_root_self_mul_coroot'`:
  $`B(\alpha_k, \alpha_k) \langle x, \alpha_k^\vee \rangle = 2 B(\alpha_k, x)`, the pointwise form
  of Mathlib's {name}`RootPairing.rootForm_self_smul_coroot`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) {i j : ι}

/-- The canonical bilinear form of two roots is positive exactly when their pairing is. -/
lemma zero_lt_rootForm_root_root_iff :
    0 < P.RootForm (P.root i) (P.root j) ↔ 0 < P.pairing i j := by
  have h₁ := P.algebraMap_posRootForm_posForm R (P.rootSpanMem R i) (P.rootSpanMem R j)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h₁
  rw [← h₁, ← pairingIn_eq_pairing]
  exact (P.posRootForm R).zero_lt_apply_root_root_iff i j

/-- The canonical bilinear form of two roots is nonpositive exactly when their pairing is. -/
lemma rootForm_root_root_le_zero_iff :
    P.RootForm (P.root i) (P.root j) ≤ 0 ↔ P.pairing i j ≤ 0 := by
  rw [← not_iff_not, not_le, not_le, zero_lt_rootForm_root_root_iff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- For the canonical bilinear form,
$`B(\alpha_k, \alpha_k) \langle x, \alpha_k^\vee \rangle = 2 B(\alpha_k, x)`. This is the pointwise
form of {name}`RootPairing.rootForm_self_smul_coroot`. -/
lemma rootForm_root_self_mul_coroot' (k : ι) (x : M) :
    P.RootForm (P.root k) (P.root k) * P.coroot' k x = 2 * P.RootForm (P.root k) x := by
  simpa [two_mul, toLinearMap_apply_apply_Polarization, -Polarization_apply] using
    congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot k)

end RootPairing
