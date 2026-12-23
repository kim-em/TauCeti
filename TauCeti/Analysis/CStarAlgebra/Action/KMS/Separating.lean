/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Action.KMS.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.CStarAlgebra.Action.GaussianSmearing
import TauCeti.Analysis.CStarAlgebra.GNS.VonNeumannAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The GNS vector of a KMS state is separating

Let $`\alpha` be a point-norm continuous real action on a unital C⋆-algebra $`A`, and let $`\omega`
be a β-KMS state of $`\alpha` for some real $`\beta`. Write $`\pi_{\omega}` for the GNS
representation of $`\omega` on the Hilbert space $`H_{\omega}`, $`[a]` for the class of $`a \in A`
in $`H_{\omega}`, and $`\Omega = [1]` for the cyclic vector. The vector $`\Omega` is _separating_
for the von Neumann algebra $`M = \pi_{\omega}(A)''`: an operator $`x \in M` with $`x \Omega = 0` is
zero, {forward}`TauCeti.CStarAction.IsKMSState.eq_zero_of_apply_toPreGNS_one_eq_zero`. Since
$`\Omega` is also cyclic for $`M`, the pair $`(M, \Omega)` is the input of Tomita–Takesaki modular
theory.

The first step extends the analytic KMS identity
$`\omega(a^{\star} c \, \alpha_{i\beta}(b)) = \omega(b \, a^{\star} c)` from $`\pi_{\omega}(c)` to
every $`x \in M`:
$`\langle [a], x [\alpha_{i\beta}(b)] \rangle = \langle [a b^{\star}], x \Omega \rangle` for
$`a \in A` and entire analytic $`b`,
{forward}`TauCeti.CStarAction.IsKMSState.inner_apply_toPreGNS_entireExtension_mul_I`. Both sides are
vector functionals of $`x` and agree on $`\pi_{\omega}(A)`, so they agree on $`M` by the von Neumann
density theorem, {name}`PositiveLinearMap.inner_apply_eq_of_mem_gnsVonNeumannAlgebra`.

If $`x \Omega = 0`, the identity makes $`x [\alpha_{i\beta}(b)]` orthogonal to every class $`[a]`.
The classes are dense in $`H_{\omega}`, so $`x [\alpha_{i\beta}(b)] = 0`. Every entire analytic
element has the form $`\alpha_{i\beta}(b)`, namely for $`b = \alpha_{-i\beta}(c)`, and the entire
analytic elements are dense in $`A`, so $`x` vanishes on the dense subspace of classes and $`x = 0`.

The argument uses neither invariance of $`\omega` nor the condition $`\beta \ne 0`. At $`\beta = 0`
the KMS states are the tracial states, so the GNS vector of a tracial state is separating as well.

## References

Bratteli–Robinson, _Operator Algebras and Quantum Statistical Mechanics 2_, second edition,
Corollary 5.3.9, for the separating property of the GNS vector of a KMS state.
-/

public section

open Complex PositiveLinearMap UniformSpace
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.CStarAction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {α : CStarAction (Multiplicative ℝ) A} {β : ℝ} {ω : A →P[ℂ] ℂ}

/-- *The KMS condition on the GNS von Neumann algebra.* Let {lean}`ω` be a β-KMS state on a unital
C⋆-algebra, with GNS representation $`\pi_{\omega}`, classes $`[a]` and GNS vector $`\Omega = [1]`.
For every operator {lean}`x` in the von Neumann algebra $`\pi_{\omega}(A)''`, every {lean}`a` and
every entire analytic {lean}`b`,
$`\langle [a], x [\alpha_{i\beta}(b)] \rangle = \langle [a b^{\star}], x \Omega \rangle`. For
$`x = \pi_{\omega}(c)` this is the analytic KMS identity
$`\omega(a^{\star} c \, \alpha_{i\beta}(b)) = \omega(b \, a^{\star} c)`. -/
theorem IsKMSState.inner_apply_toPreGNS_entireExtension_mul_I (hω : α.IsKMSState β ω)
    {x : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hx : x ∈ VonNeumannAlgebra.adjoin (Set.range ω.toPositiveLinearMap.gnsStarAlgHom))
    (a : A) {b : A} (hb : α.IsEntireAnalytic b) :
    ⟪(ω.toPositiveLinearMap.toPreGNS a : ω.toPositiveLinearMap.GNS),
        x (ω.toPositiveLinearMap.toPreGNS (α.entireExtension b (β * I)))⟫_ℂ =
      ⟪(ω.toPositiveLinearMap.toPreGNS (a * star b) : ω.toPositiveLinearMap.GNS),
        x (ω.toPositiveLinearMap.toPreGNS 1)⟫_ℂ := by
  let f := ω.toPositiveLinearMap
  -- the class of `a` in the GNS space, so that `π c (cls a) = cls (c * a)`
  let cls : A → f.GNS := fun a => (f.toPreGNS a : f.GNS)
  have hπ (c a : A) : f.gnsStarAlgHom c (cls a) = cls (c * a) := by
    simp [cls, f.gnsNonUnitalStarAlgHom_apply_coe]
  have hinner (a b : A) : ⟪cls a, cls b⟫_ℂ = ω (star a * b) := by
    simp [cls, f, Completion.inner_coe, preGNS_inner_def]
  -- both sides are vector functionals of `x`, so it suffices to compare them on `π(A)`
  rw [← gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom] at hx
  refine f.inner_apply_eq_of_mem_gnsVonNeumannAlgebra (fun c => ?_) hx
  -- the analytic KMS identity for the pair `a⋆ c, b`
  rw [hπ, hπ, hinner, hinner, mul_one, ← mul_assoc,
    hω.apply_mul_entireExtension_mul_I _ hb, star_mul, star_star, mul_assoc]

/-- *The GNS vector of a KMS state is separating.* Let {lean}`ω` be a β-KMS state on a unital
C⋆-algebra, with GNS representation $`\pi_{\omega}` and GNS vector $`\Omega = [1]`. An operator
{lean}`x` in the von Neumann algebra $`\pi_{\omega}(A)''` with $`x \Omega = 0` is zero. -/
theorem IsKMSState.eq_zero_of_apply_toPreGNS_one_eq_zero (hω : α.IsKMSState β ω)
    {x : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hx : x ∈ VonNeumannAlgebra.adjoin (Set.range ω.toPositiveLinearMap.gnsStarAlgHom))
    (hx₀ : x (ω.toPositiveLinearMap.toPreGNS 1) = 0) : x = 0 := by
  let f := ω.toPositiveLinearMap
  let cls : A → f.GNS := fun a => (f.toPreGNS a : f.GNS)
  -- `x` kills `[α_{iβ}(b)]` for entire analytic `b`, as this vector is orthogonal to every class
  have hkill (b : A) (hb : α.IsEntireAnalytic b) : x (cls (α.entireExtension b (β * I))) = 0 := by
    have horth (u : f.GNS) : ⟪u, x (cls (α.entireExtension b (β * I)))⟫_ℂ = 0 := by
      induction u using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_const
      | ih u =>
        have h := hω.inner_apply_toPreGNS_entireExtension_mul_I hx (f.ofPreGNS u) hb
        rwa [hx₀, inner_zero_right] at h
    exact inner_self_eq_zero.mp (horth _)
  -- every entire analytic `c` is `α_{iβ}(α_{-iβ}(c))`, and these are dense in `A`
  have hentire (c : A) (hc : α.IsEntireAnalytic c) : x (cls c) = 0 := by
    have h := hkill _ (isEntireAnalytic_entireExtension α c (-(β * I)))
    rwa [entireExtension_entireExtension, neg_add_cancel, hc.entireExtension_apply_zero] at h
  have hclosed : IsClosed {c : A | x (cls c) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hcls (c : A) : x (cls c) = 0 :=
    hclosed.closure_subset_iff.mpr (fun c hc => hentire c (mem_entireAnalytic.mp hc))
      (α.dense_entireAnalytic c)
  -- so `x` vanishes on the dense subspace of classes
  ext u
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih u => exact hcls (f.ofPreGNS u)

end TauCeti.CStarAction
