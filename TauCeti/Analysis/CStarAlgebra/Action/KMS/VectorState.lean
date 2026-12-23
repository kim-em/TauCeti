/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.KMS.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.VonNeumannAlgebra
import TauCeti.Analysis.CStarAlgebra.Action.KMS.Separating
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector trace of a tracial state

Let $`\omega` be a state of a unital C⋆-algebra $`A`, with GNS representation $`\pi_{\omega}`, GNS
vector $`\Omega = [1]` and GNS von Neumann algebra $`M = \pi_{\omega}(A)''`. The GNS vector state
$`\tau''(x) = \langle \Omega, x \Omega \rangle` on $`M` ({name}`PositiveLinearMap.gnsVectorState`)
extends $`\omega` along $`\pi_{\omega}`.

* {forward}`TauCeti.CStarAction.IsKMSState.gnsVectorState_star_mul_self_eq_zero_iff`: if $`\omega`
  is a β-KMS state of some dynamics, $`\tau''` is faithful. Indeed
  $`\tau''(x^\star x) = \|x \Omega\|^2`, and $`\Omega` is separating for $`M`,
  {name}`TauCeti.CStarAction.IsKMSState.eq_zero_of_apply_toPreGNS_one_eq_zero`.
* {forward}`TauCeti.CStarAction.IsKMSState.isKMSState_gnsVectorState`: if $`\omega` is a tracial
  state, that is a $`0`-KMS state, then $`\tau''` is a tracial state of $`M`, the _vector trace_ of
  $`\omega`. Its traciality is {name}`PositiveLinearMap.gnsVectorState_mul_comm`, and it has norm
  $`\tau''(1) = \omega(1) = 1`.

## References

N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_, Mem. Amer. Math.
Soc. 184 (2006), Chapter 2 and §3.1, for the vector trace of the GNS von Neumann algebra of a
tracial state.
-/

public section

open Complex PositiveLinearMap
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.CStarAction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {α : CStarAction (Multiplicative ℝ) A} {β : ℝ} {ω : A →P[ℂ] ℂ}

/-- *The GNS vector state of a KMS state is faithful.* For a β-KMS state {lean}`ω` of a unital
C⋆-algebra and {lean}`x` in the GNS von Neumann algebra,
$`\langle \Omega, x^\star x \Omega \rangle = 0` only for $`x = 0`. -/
theorem IsKMSState.gnsVectorState_star_mul_self_eq_zero_iff (hω : α.IsKMSState β ω)
    {x : ω.toPositiveLinearMap.gnsVonNeumannAlgebra.toStarSubalgebra} :
    ω.toPositiveLinearMap.gnsVectorState (star x * x) = 0 ↔ x = 0 := by
  refine ⟨fun hx => Subtype.ext ?_, by rintro rfl; simp⟩
  rw [gnsVectorState_star_mul_self, ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    gnsVector_def] at hx
  refine hω.eq_zero_of_apply_toPreGNS_one_eq_zero ?_ hx
  rw [← gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom]
  exact x.property

/-- *The vector trace.* For a tracial state, that is a $`0`-KMS state, {lean}`ω` of a unital
C⋆-algebra, the GNS vector state $`x \mapsto \langle \Omega, x \Omega \rangle` is a tracial state of
the GNS von Neumann algebra $`\pi_{\omega}(A)''`. Since the $`0`-KMS condition does not involve the
dynamics, it is a $`0`-KMS state for every action {lean}`γ` on $`\pi_{\omega}(A)''`. -/
theorem IsKMSState.isKMSState_gnsVectorState (hω : α.IsKMSState 0 ω)
    {γ : CStarAction (Multiplicative ℝ)
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.toStarSubalgebra} :
    γ.IsKMSState 0 ω.toPositiveLinearMap.gnsVectorState := by
  refine isKMSState_zero_iff.mpr
    ⟨?_, gnsVectorState_mul_comm _ (isKMSState_zero_iff.mp hω).2⟩
  have h1 := ω.ofReal_opNorm_eq_map_one
  rw [hω.norm_eq_one] at h1
  exact_mod_cast (ofReal_opNorm_gnsVectorState _).trans h1.symm

end TauCeti.CStarAction
