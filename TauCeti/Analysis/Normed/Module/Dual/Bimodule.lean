/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Operator.Restrict
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a Banach bimodule

Let $`A` be a normed algebra over $`\mathbb{k}` and $`E` a normed space. A bounded bimodule
structure on $`E` is given by two bounded bilinear maps
$`L, R \colon A \to_{\mathbb{k}} (E \to_{\mathbb{k}} E)`, with
$`a \cdot x = L a x` and $`x \cdot a = R a x`, satisfying $`L(a \cdot b, x) = L(a, L(b, x))`,
$`R(a \cdot b, x) = R(b, R(a, x))` and $`L(a, R(b, x)) = R(b, L(a, x))`. The actions need not be
contractive or unital.

The continuous dual $`E^*` is again a bounded bimodule, with the _dual actions_

$`(a \cdot \varphi) x = \varphi (x \cdot a)` and $`(\varphi \cdot a) x = \varphi (a \cdot x)`.

Both are instances of one construction: for a bounded bilinear action
$`M \colon A \to_{\mathbb{k}} (E \to_{\mathbb{k}} E)`, the
bounded bilinear map {forward}`ContinuousLinearMap.dualAction` $`M` sends $`a` to the adjoint
$`\varphi \mapsto \varphi \circ M a` of $`M(a)`. The left action of $`A` on $`E^*` is
$`\operatorname{dualAction}(R)` and the right action is $`\operatorname{dualAction}(L)`. Dual
bimodules are the coefficient modules in the definition of amenability, where derivations into duals
of Banach bimodules are required to be inner, and in the bounded Hochschild cohomology
$`H^n(A, E^*)`.

This file proves the bimodule laws of the dual actions, the weak-star continuity of each dual action
in the dual variable, and that adjoints of bounded module maps are module maps for the dual actions.
Since $`\operatorname{dualAction}(M, a)` is the adjoint $`\operatorname{precomp}(\mathbb{k}, M(a))`
of $`M(a)` ({forward}`ContinuousLinearMap.dualAction_apply`), the adjoint API applies directly after
rewriting:
{name (scope := "TauCeti.Analysis.Normed.Operator.Basic")}`ContinuousLinearMap.norm_precomp_le`
gives the bound $`\|\operatorname{dualAction}(M, a)\| \le \|M(a)\|`,
{name}`ContinuousLinearMap.norm_precomp` gives equality over $`\mathbb{R}` or $`\mathbb{C}`, and
{name}`ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual` shows that the canonical map of
$`E` into its bidual $`E\cdot\cdot` is a bimodule map when $`E\cdot\cdot` carries the dual actions
of $`E^*`. Likewise, the correspondence between invariant subspaces and their annihilators in
{module -checked}`TauCeti.Analysis.Normed.Module.Dual.Invariant` identifies the closed submodules of
$`E` with the weak-star closed submodules of $`E^*`.

## Main definitions

* {forward}`ContinuousLinearMap.dualAction`: the dual action
  $`a \mapsto (\varphi \mapsto \varphi \circ M a)` of a bounded bilinear action $`M`.

## Main results

* {forward}`ContinuousLinearMap.dualAction_apply`: the dual action of $`a` is the adjoint of the
  action of $`a`.
* {forward}`ContinuousLinearMap.dualAction_mul_apply_of_right`,
  {forward}`ContinuousLinearMap.dualAction_mul_apply_of_left`,
  {forward}`ContinuousLinearMap.dualAction_apply_dualAction_apply_comm`: the dual actions of a
  bounded bimodule satisfy the bimodule laws.
* {forward}`ContinuousLinearMap.continuous_toWeakDual_dualAction`: each dual action is weak-star
  continuous in the dual variable.
* {forward}`ContinuousLinearMap.precomp_dualAction_apply` and
  {forward}`ContinuousLinearMap.dualAction_restrictAction_comp_subtypeL`: the adjoint of a module
  map intertwines the dual actions, in particular when restricting to an invariant submodule.
* {forward}`ContinuousLinearMap.dualAction_dualAction_inclusionInDoubleDual` and
  {forward}`ContinuousLinearMap.precomp_precomp_dualAction_dualAction_apply`: the iterated dual
  action on the bidual $`E\cdot\cdot` extends $`M` along the canonical embedding and is intertwined
  by bidual adjoints of module maps.

## References

* H. G. Dales, _Banach Algebras and Automatic Continuity_, §2.6, dual modules.
* V. Runde, _Lectures on Amenability_, §2.1, dual Banach bimodules.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 A E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The dual action of a bounded bilinear action {lean}`M : A →L[𝕜] E →L[𝕜] E` on the continuous
dual of {lean}`E`: $`\operatorname{dualAction}(M, a, \varphi) = \varphi \circ M(a)`. For a bounded
bimodule with left action $`L` and right action $`R`, the dual bimodule has left action
$`\operatorname{dualAction}(R)`, $`(a \cdot \varphi) x = \varphi (x \cdot a)`, and right action
$`\operatorname{dualAction}(L)`, $`(\varphi \cdot a) x = \varphi (a \cdot x)`. -/
def dualAction (M : A →L[𝕜] E →L[𝕜] E) :
    A →L[𝕜] StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E :=
  (compL 𝕜 E E 𝕜).flip ∘L M

/-- The dual action evaluates as {lean}`(dualAction M a φ) x = φ (M a x)`. -/
@[simp]
theorem dualAction_apply_apply (M : A →L[𝕜] E →L[𝕜] E) (a : A) (φ : StrongDual 𝕜 E) (x : E) :
    dualAction M a φ x = φ (M a x) := (rfl)

/-- The dual action of {lean}`a` is the adjoint of the action of {lean}`a`. -/
theorem dualAction_apply (M : A →L[𝕜] E →L[𝕜] E) (a : A) :
    dualAction M a = precomp 𝕜 (M a) := by
  ext φ x
  simp

section Laws

variable [Mul A]

/-- The dual of a right action is a left action: if $`R(a \cdot b, x) = R(b, R(a, x))`, then
$`a \cdot b` acts on functionals as {lean}`a` after {lean}`b`. -/
theorem dualAction_mul_apply_of_right {R : A →L[𝕜] E →L[𝕜] E}
    (hR : ∀ a b x, R (a * b) x = R b (R a x)) (a b : A) (φ : StrongDual 𝕜 E) :
    dualAction R (a * b) φ = dualAction R a (dualAction R b φ) := by
  ext x
  simp [hR]

/-- The dual of a left action is a right action: if $`L(a \cdot b, x) = L(a, L(b, x))`, then
$`a \cdot b` acts on functionals as {lean}`b` after {lean}`a`. -/
theorem dualAction_mul_apply_of_left {L : A →L[𝕜] E →L[𝕜] E}
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (a b : A) (φ : StrongDual 𝕜 E) :
    dualAction L (a * b) φ = dualAction L b (dualAction L a φ) := by
  ext x
  simp [hL]

end Laws

/-- The dual actions of commuting actions commute: if $`L(a, R(b, x)) = R(b, L(a, x))`, then the
dual left action {lean}`dualAction R` commutes with the dual right action {lean}`dualAction L`. -/
theorem dualAction_apply_dualAction_apply_comm {L R : A →L[𝕜] E →L[𝕜] E}
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (a b : A) (φ : StrongDual 𝕜 E) :
    dualAction R a (dualAction L b φ) = dualAction L b (dualAction R a φ) := by
  ext x
  simp [hLR]

/-- Each dual action is continuous for the weak-star topology in the dual variable. -/
theorem continuous_toWeakDual_dualAction (M : A →L[𝕜] E →L[𝕜] E) (a : A) :
    Continuous fun φ : WeakDual 𝕜 E ↦
      StrongDual.toWeakDual (dualAction M a (WeakDual.toStrongDual φ)) :=
  WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.continuous_eval continuous_id (M a x)

/-- The adjoint of a bounded module map intertwines the dual actions: if
{lean}`∀ a x, T (M a x) = N a (T x)`, then
$`T^*(\operatorname{dualAction}(N, a, \psi)) = \operatorname{dualAction}(M, a, T^*(\psi))`. -/
theorem precomp_dualAction_apply {M : A →L[𝕜] E →L[𝕜] E} {N : A →L[𝕜] F →L[𝕜] F}
    {T : E →L[𝕜] F} (hT : ∀ a x, T (M a x) = N a (T x)) (a : A) (ψ : StrongDual 𝕜 F) :
    precomp 𝕜 T (dualAction N a ψ) = dualAction M a (precomp 𝕜 T ψ) := by
  ext x
  simp [hT]

/-- Restricting a functional to an invariant submodule intertwines the dual action with the dual of
the restricted action. -/
@[simp]
theorem dualAction_restrictAction_comp_subtypeL (M : A →L[𝕜] E →L[𝕜] E) (p : Submodule 𝕜 E)
    (hM : ∀ a x, x ∈ p → M a x ∈ p) (a : A) (φ : StrongDual 𝕜 E) :
    dualAction (M.restrictAction p hM) a (φ.comp p.subtypeL) =
      (dualAction M a φ).comp p.subtypeL := by
  ext x
  simp

/-- The iterated dual action on the bidual evaluates as
{lean}`dualAction (dualAction M) a Φ f = Φ (f.comp (M a))`. -/
theorem dualAction_dualAction_apply_apply (M : A →L[𝕜] E →L[𝕜] E) (a : A)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) (f : StrongDual 𝕜 E) :
    dualAction (dualAction M) a Φ f = Φ (f.comp (M a)) := by
  simp [dualAction_apply]

/-- The iterated dual action on the bidual extends the original action along the canonical
embedding {name}`NormedSpace.inclusionInDoubleDual`. -/
@[simp]
theorem dualAction_dualAction_inclusionInDoubleDual (M : A →L[𝕜] E →L[𝕜] E) (a : A) (x : E) :
    dualAction (dualAction M) a (NormedSpace.inclusionInDoubleDual 𝕜 E x) =
      NormedSpace.inclusionInDoubleDual 𝕜 E (M a x) := by
  ext φ
  simp [NormedSpace.dual_def]

/-- The bidual adjoint $`T\cdot\cdot` of a bounded module map intertwines the iterated dual actions
on the biduals. -/
theorem precomp_precomp_dualAction_dualAction_apply {M : A →L[𝕜] E →L[𝕜] E}
    {N : A →L[𝕜] F →L[𝕜] F} {T : E →L[𝕜] F} (hT : ∀ a x, T (M a x) = N a (T x)) (a : A)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
        (dualAction (dualAction M) a Φ) =
      dualAction (dualAction N) a
        (precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ) :=
  precomp_dualAction_apply (precomp_dualAction_apply hT) a Φ

end ContinuousLinearMap
