/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.InvariantGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariance equation of a singularly perturbed system

For the singularly perturbed system $`x' = f (x, y, \varepsilon)`,
$`\varepsilon y' = g (x, y, \varepsilon)` with $`\varepsilon \ne 0`, whose field is
{forward_lean (ns := TauCeti)}`slowFastField f g ε`, the tangency condition of
{name}`LocallyLipschitz.isInvariantGraph_iff` for a graph $`y = k(x)` is the invariance equation
$`\varepsilon \, Dk(x) f(x, k(x), \varepsilon) = g(x, k(x), \varepsilon)`
(Shchepakina–Sobolev–Mortell, Definition 4 and (2.4), §2.1, pp. 25–26). So, for complete spaces $`E`
and $`F`, locally Lipschitz $`f` and $`g` and a $`C^1` map $`k`, the graph of $`k` is invariant
exactly when $`k` solves the invariance equation.

## Main definitions

* {forward_lean}`TauCeti.slowFastField f g ε`: the field
  $`(x, y) \mapsto (f (x, y, \varepsilon), \varepsilon^{-1} \cdot g (x, y, \varepsilon))`.

## Main results

* {forward}`LocallyLipschitz.slowFastField`: the field of locally Lipschitz data is locally
  Lipschitz.
* {forward}`LocallyLipschitz.isInvariantGraph_slowFastField_iff`: the invariance equation for
  $`\varepsilon \ne 0`.

## References

* E. Shchepakina, V. Sobolev and M. P. Mortell, *Singular Perturbations: Introduction to System
  Order Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014.
-/

public section

noncomputable section

namespace TauCeti

section Definitions

variable {E F : Type*}

/-- The singularly perturbed vector field
$`(x, y) \mapsto (f (x, y, \varepsilon), \varepsilon^{-1} \cdot g (x, y, \varepsilon))` of the
system $`x' = f (x, y, \varepsilon)`, $`\varepsilon y' = g (x, y, \varepsilon)`. At
$`\varepsilon = 0` its second component is $`0 \cdot g (x, y, 0)`, since $`0^{-1} = 0` in
$`\mathbb{R}`. -/
def slowFastField [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ) (p : E × F) :
    E × F :=
  (f (p.1, p.2, ε), ε⁻¹ • g (p.1, p.2, ε))

theorem slowFastField_def [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : slowFastField f g ε p = (f (p.1, p.2, ε), ε⁻¹ • g (p.1, p.2, ε)) :=
  (rfl)

@[simp]
theorem slowFastField_fst [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : (slowFastField f g ε p).1 = f (p.1, p.2, ε) :=
  (rfl)

@[simp]
theorem slowFastField_snd [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : (slowFastField f g ε p).2 = ε⁻¹ • g (p.1, p.2, ε) :=
  (rfl)

end Definitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : E → F}

omit [NormedSpace ℝ E] in
/-- The field {lean}`slowFastField f g ε` is locally Lipschitz when {lean}`f` and {lean}`g` are. -/
theorem _root_.LocallyLipschitz.slowFastField {f : E × F × ℝ → E} {g : E × F × ℝ → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (ε : ℝ) :
    LocallyLipschitz (slowFastField f g ε) := by
  have hι : LocallyLipschitz fun p : E × F => (p.1, p.2, ε) :=
    LocallyLipschitz.prodMk (LipschitzWith.prod_fst.locallyLipschitz)
      ((LipschitzWith.prod_snd.locallyLipschitz).prodMk (LocallyLipschitz.const ε))
  exact (hf.comp hι).prodMk ((lipschitzWith_smul ε⁻¹).locallyLipschitz.comp (hg.comp hι))

/-- *The invariance equation.* For complete spaces {lean}`E` and {lean}`F`, locally Lipschitz
{lean}`f` and {lean}`g`, a $`C^1` map {lean}`k` and $`\varepsilon \ne 0`, the graph $`y = k(x)` is
invariant under the singularly perturbed system $`x' = f (x, y, \varepsilon)`,
$`\varepsilon y' = g (x, y, \varepsilon)` if and only if
$`\varepsilon \, Dk(x) f(x, k(x), \varepsilon) = g(x, k(x), \varepsilon)` for every $`x`
(Shchepakina–Sobolev–Mortell, Definition 4 and (2.4), §2.1). -/
theorem _root_.LocallyLipschitz.isInvariantGraph_slowFastField_iff [CompleteSpace E]
    [CompleteSpace F] {f : E × F × ℝ → E} {g : E × F × ℝ → F} {ε : ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hk : ContDiff ℝ 1 k) (hε : ε ≠ 0) :
    IsInvariantGraph (slowFastField f g ε) k ↔
      ∀ x, ε • fderiv ℝ k x (f (x, k x, ε)) = g (x, k x, ε) := by
  simp only [(hf.slowFastField hg ε).isInvariantGraph_iff hk, slowFastField_fst,
    slowFastField_snd, eq_inv_smul_iff₀ hε]

end TauCeti
