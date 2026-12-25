/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
import TauCeti.NumberTheory.Modular
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson product of conjugate forms

The conjugate form $`f_{\rho}(\tau) = \operatorname{conj}(f(-\operatorname{conj}(\tau)))` is the
slash of $`f` by the reflection {forward_lean}`J = !![-1, 0; 0, 1]` ({name}`CuspForm.conj`). The
reflection $`\tau \mapsto -\operatorname{conj}(\tau)` preserves the invariant measure of
$`\mathbb{H}`, and the Petersson integrand of $`f \mid[k] J` and $`g \mid[k] J` at $`\tau` is the
complex conjugate of that of $`f` and $`g` at $`J \cdot \tau`. So conjugating both arguments
conjugates the Petersson product,

```
⟪f_ρ, g_ρ⟫ = conj ⟪f, g⟫,
```

for a finite-index $`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` normalized by $`J`, such as
$`\Gamma_0(N)` and $`\Gamma_1(N)`: $`J` carries a fundamental domain of $`\Gamma` to another one. In
particular $`f \mapsto f_{\rho}` preserves Petersson orthogonality, which is how it acts on the old
and new subspaces.

## Main results

* {forward}`UpperHalfPlane.peterssonInner_slash_slash_J`: slashing both arguments by $`J` conjugates
  the pairing and reflects its domain.
* {forward}`CuspForm.peterssonInnerCosets_conj_conj`:
  $`\langle f_{\rho}, g_{\rho} \rangle = \operatorname{conj}(\langle f, g \rangle)` on
  $`S_k(\Gamma)`.

## References

* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.6, where the conjugate form is written
  $`f_{\rho}`.
-/

public section

open MeasureTheory UpperHalfPlane Matrix.SpecialLinearGroup TauCeti

open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace UpperHalfPlane

/-- *Slashing both arguments by the reflection {name}`J` conjugates the Petersson pairing*:
$`\langle f \mid[k] J, h \mid[k] J \rangle_S = \operatorname{conj}(\langle f, h \rangle_{J \cdot S})`.
The slash by the determinant $`-1` matrix {name}`J` conjugates values, and {name}`J` preserves the
invariant measure. -/
theorem peterssonInner_slash_slash_J (k : ℤ) (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] J) (h ∣[k] J) = conj (peterssonInner k (J • S) f h) := by
  rw [peterssonInner_def, peterssonInner_def, ← Set.image_smul,
    (measurePreserving_smul J volume).setIntegral_image_emb (measurableEmbedding_const_smul J)]
  simp_rw [petersson_slash]
  simp [integral_conj]

end UpperHalfPlane

namespace CuspForm

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- *Conjugating both forms conjugates the Petersson product*:
$`\langle f_{\rho}, g_{\rho} \rangle = \operatorname{conj}(\langle f, g \rangle)` on $`S_k(\Gamma)`,
for a finite-index $`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` normalized by the reflection
{name}`J`. -/
theorem peterssonInnerCosets_conj_conj
    (hJ : Γ.map (mapGL ℝ) ≤ ConjAct.toConjAct J⁻¹ • Γ.map (mapGL ℝ))
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosets (CuspForm.conj hJ f) (CuspForm.conj hJ g) =
      conj (peterssonInnerCosets f g) := by
  -- the reflection `J` carries the coset fundamental domain `D` of `Γ` to another one
  have hD := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ
  have hJD := ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq
    (conjAct_inv_J_smul_eq_of_le hJ) hD
  rw [peterssonInnerCosets_eq_peterssonInner, peterssonInnerCosets_eq_peterssonInner,
    CuspForm.coe_conj, CuspForm.coe_conj, peterssonInner_slash_slash_J,
    UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain k f g hJD hD]

end CuspForm
