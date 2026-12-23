/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# De Giorgi's classes

De Giorgi's iteration for local boundedness does not use the divergence-form PDE directly; it
enters only through the Caccioppoli inequality satisfied by the upper truncations $`w = (u - l)^+`
of $`u \in H^1(\Omega)` above a level $`k`:

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2`

for every smooth cutoff $`\psi` compactly supported in $`\Omega`. This file defines De Giorgi's
class {forward}`TauCeti.PDE.CaccioppoliAbove` and its variant with a linear term
{forward}`TauCeti.PDE.CaccioppoliAboveLinear`,

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2 + E (l - k) \int_\Omega \psi^2 w`,

which accommodates a bounded mass coefficient without a sign condition, together with their basic
introduction, elimination, and monotonicity lemmas.

De Giorgi's energy recursion and dyadic iteration for these classes are in
{module -checked}`TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Iteration`.

## Main declarations

* {forward}`TauCeti.PDE.CaccioppoliAbove`: De Giorgi's class above a level, the truncations
  satisfying the Caccioppoli inequality.
* {forward}`TauCeti.PDE.CaccioppoliAboveLinear`: De Giorgi's class with the linear term of a mass
  coefficient without a sign.
* {forward}`TauCeti.PDE.CaccioppoliAbove.caccioppoliAboveLinear`: De Giorgi's class is the case
  $`E = 0` of the class with a linear term.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali
  multipli regolari*, Mem. Accad. Sci. Torino (1957).
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 4.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Chapter 8.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Gradient

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- *De Giorgi's class above a level.* {lean}`CaccioppoliAbove u k A B` states that the truncations
$`w = (u - l)^+` of $`u \in H^1(\Omega)` at every level $`l \ge k` with $`w \in L^2(\Omega)` satisfy
the Caccioppoli inequality

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2`

for every smooth $`\psi` compactly supported in $`\Omega`. This is the only way the equation enters
De Giorgi's iteration. -/
def CaccioppoliAbove (u : W1p mu Omega 2) (k A B : ℝ) : Prop :=
  ∀ l, k ≤ l → ∀ (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∫ x in Omega, ψ x ^ 2 *
          ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
        A * ∫ x in Omega,
            ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
          B * ∫ x in Omega,
            ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu

/-- Membership in De Giorgi's class above {lean}`k`: the Caccioppoli inequality for the truncations
$`(u - l)^+` at every level $`l \ge k` with $`(u - l)^+ \in L^2(\Omega)`, against every admissible
cutoff. -/
theorem CaccioppoliAbove.intro {u : W1p mu Omega 2} {k A B : ℝ}
    (h : ∀ l, k ≤ l → ∀ (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
      {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∫ x in Omega, ψ x ^ 2 *
            ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
          A * ∫ x in Omega,
              ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
            B * ∫ x in Omega,
              ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu) :
    CaccioppoliAbove u k A B :=
  h

/-- For {lean}`u` in De Giorgi's class above {lean}`k`, the truncation $`w = (u - l)^+` at a level
$`l \ge k` with $`w \in L^2(\Omega)` satisfies
$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2`
for every smooth {lean}`ψ` compactly supported in $`\Omega`. -/
theorem CaccioppoliAbove.setIntegral_sq_mul_norm_gradient_sq_le {u : W1p mu Omega 2}
    {k A B : ℝ} (h : CaccioppoliAbove u k A B) {l : ℝ} (hkl : k ≤ l)
    (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∫ x in Omega, ψ x ^ 2 *
        ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
      A * ∫ x in Omega,
          ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
        B * ∫ x in Omega,
          ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu :=
  h l hkl hl hψ hcpt hts

/-- De Giorgi's class shrinks as the level rises and grows with the constants {lean}`A` and
{lean}`B`. -/
theorem CaccioppoliAbove.mono {u : W1p mu Omega 2} {k k' A A' B B' : ℝ}
    (h : CaccioppoliAbove u k A B) (hk : k ≤ k') (hA : A ≤ A') (hB : B ≤ B') :
    CaccioppoliAbove u k' A' B' :=
  .intro fun l hkl hl _ hψ hcpt hts =>
    (h.setIntegral_sq_mul_norm_gradient_sq_le (hk.trans hkl) hl hψ hcpt hts).trans <|
      add_le_add (mul_le_mul_of_nonneg_right hA (integral_nonneg fun _ => by positivity))
        (mul_le_mul_of_nonneg_right hB (integral_nonneg fun _ => by positivity))

/-- *De Giorgi's class above a level, with a linear term.* {lean}`CaccioppoliAboveLinear u k A B E`
states that the truncations $`w = (u - l)^+` of $`u \in H^1(\Omega)` at every level $`l \ge k` with
$`w \in L^2(\Omega)` satisfy the Caccioppoli inequality

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2 + E (l - k) \int_\Omega \psi^2 w`

for every smooth $`\psi` compactly supported in $`\Omega`. The last term is what a mass coefficient
$`c` without a sign contributes at the level $`l` above $`k = 0`: on $`\{u > l\}` the product
$`|c u| w` is at most $`|c| (w^2 + l w)`. For $`E = 0` this is {name}`TauCeti.PDE.CaccioppoliAbove`
({forward}`TauCeti.PDE.CaccioppoliAbove.caccioppoliAboveLinear`). -/
def CaccioppoliAboveLinear (u : W1p mu Omega 2) (k A B E : ℝ) : Prop :=
  ∀ l, k ≤ l → ∀ (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∫ x in Omega, ψ x ^ 2 *
          ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
        A * ∫ x in Omega,
            ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
          B * ∫ x in Omega,
            ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
          E * (l - k) * ∫ x in Omega,
            ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ∂mu

/-- Membership in De Giorgi's class with a linear term above {lean}`k`: the Caccioppoli inequality
for the truncations $`(u - l)^+` at every level $`l \ge k` with $`(u - l)^+ \in L^2(\Omega)`,
against every admissible cutoff. -/
theorem CaccioppoliAboveLinear.intro {u : W1p mu Omega 2} {k A B E : ℝ}
    (h : ∀ l, k ≤ l → ∀ (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
      {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∫ x in Omega, ψ x ^ 2 *
            ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
          A * ∫ x in Omega,
              ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
            B * ∫ x in Omega,
              ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
            E * (l - k) * ∫ x in Omega,
              ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ∂mu) :
    CaccioppoliAboveLinear u k A B E :=
  h

/-- For {lean}`u` in De Giorgi's class with a linear term above {lean}`k`, the truncation
$`w = (u - l)^+` at a level $`l \ge k` with $`w \in L^2(\Omega)` satisfies
$`\int_\Omega \psi^2 \|\nabla w\|^2 \le A \int_\Omega \|\nabla \psi\|^2 w^2 + B \int_\Omega \psi^2 w^2 + E (l - k) \int_\Omega \psi^2 w`
for every smooth {lean}`ψ` compactly supported in $`\Omega`. -/
theorem CaccioppoliAboveLinear.setIntegral_sq_mul_norm_gradient_sq_le {u : W1p mu Omega 2}
    {k A B E : ℝ} (h : CaccioppoliAboveLinear u k A B E) {l : ℝ} (hkl : k ≤ l)
    (hl : MemLp (fun x => max (W1p.value u x - l) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∫ x in Omega, ψ x ^ 2 *
        ‖W1p.gradient (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x‖ ^ 2 ∂mu ≤
      A * ∫ x in Omega,
          ‖∇ ψ x‖ ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
        B * ∫ x in Omega,
          ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ^ 2 ∂mu +
        E * (l - k) * ∫ x in Omega,
          ψ x ^ 2 * W1p.value (W1p.posPartAboveOfMemLp (by norm_num) l u hl) x ∂mu :=
  h l hkl hl hψ hcpt hts

/-- De Giorgi's class with a linear term grows with the constants {lean}`A`, {lean}`B` and
{lean}`E`. Unlike {name}`TauCeti.PDE.CaccioppoliAbove.mono`, the level {lean}`k` stays fixed, since
raising it would change the linear term $`E(l - k)`. -/
theorem CaccioppoliAboveLinear.mono {u : W1p mu Omega 2} {k A A' B B' E E' : ℝ}
    (h : CaccioppoliAboveLinear u k A B E) (hA : A ≤ A') (hB : B ≤ B') (hE : E ≤ E') :
    CaccioppoliAboveLinear u k A' B' E' :=
  .intro fun l hkl hl _ hψ hcpt hts =>
    (h.setIntegral_sq_mul_norm_gradient_sq_le hkl hl hψ hcpt hts).trans <|
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hA (integral_nonneg fun _ => by positivity))
        (mul_le_mul_of_nonneg_right hB (integral_nonneg fun _ => by positivity)))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hE (sub_nonneg.2 hkl))
          (integral_nonneg_of_ae
            ((W1p.value_posPartAboveOfMemLp_ae (by norm_num) l u hl).mono fun x hx => by
              simp only [Pi.zero_apply]; rw [hx]; positivity)))

/-- De Giorgi's class is the case $`E = 0` of the class with a linear term. -/
theorem CaccioppoliAbove.caccioppoliAboveLinear {u : W1p mu Omega 2} {k A B : ℝ}
    (h : CaccioppoliAbove u k A B) : CaccioppoliAboveLinear u k A B 0 :=
  .intro fun l hkl hl _ hψ hcpt hts => by
    rw [zero_mul, zero_mul, add_zero]
    exact h.setIntegral_sq_mul_norm_gradient_sq_le hkl hl hψ hcpt hts

end PDE

end TauCeti
