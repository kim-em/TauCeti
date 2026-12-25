/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Domain
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# The hat differential between old generators after a handle slide

Slide the $`\alpha`-curve $`\alpha_1` through $`a` over the $`\alpha`-curve $`\alpha_2` through $`c`
along an arc through the region $`R`, which is {name}`TauCeti.HeegaardRegionSystem.alphaLeft` of
$`H` at $`a`, ({name}`TauCeti.HeegaardRegionSystem.handleSlide`). Every domain of the new diagram
between two old generators is the transport {name}`TauCeti.HeegaardRegionSystem.handleSlideDomain`
of a domain $`E` of the old diagram, with the same multiplicities at the basepoints and the same
Maslov index ({name}`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`,
{name}`TauCeti.HeegaardRegionSystem.maslovIndex_handleSlide_handleSlideDomain`). The transport keeps
the multiplicities of $`E` on the old regions and puts $`E(R) \ge 0` on the bigon cut off from $`R`,
but on the strip along the $`\alpha_2`-arc starting at $`q \ne c` it puts $`E(R_q) - \partial E(a)`,
where $`R_q` is the region to the right of that arc and $`\partial E(a)` is the coefficient of the
boundary of $`E` on the $`\alpha`-arc starting at $`a`. This can be negative while $`E` is not.

So the domains counted by the hat differential of the new diagram between two old generators are the
transports of the domains counted in the old diagram with $`\partial E(a) \le E(R_q)` for every
$`q \ne c` on $`\alpha_2` ({forward}`TauCeti.HeegaardRegionSystem.hatDomains_handleSlide`), and the
coefficient of the hat differential is the number of the latter modulo two
({forward}`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide`). When $`R` contains a basepoint
every counted domain vanishes on $`R`, so $`\partial E(a) \le 0`, and the coefficients of the hat
differential between old generators are unchanged
({forward}`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_mem_range_basepoint`).

These coefficients are the part of the hat complex of the new diagram among old generators; the
generators using the copies of the points of $`\alpha_2` are not treated here.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.handleSlideDomain_nonneg_iff`: a transported domain is
  nonnegative exactly when the original domain is nonnegative and $`\partial E(a) \le E(R_q)` for
  every $`q \ne c` on $`\alpha_2`.
* {forward}`TauCeti.HeegaardRegionSystem.hatDomains_handleSlide` and
  {forward}`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide`: the counted domains and the
  coefficients of the hat differential between old generators after a handle slide.
* {forward}`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_forall` and
  {forward}`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_mem_range_basepoint`: the
  coefficients are unchanged when every counted domain satisfies these inequalities, in particular
  when $`R` contains a basepoint.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the hat chain complex) and §7.3
  (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. *231* (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.4 (nice handle slides) and §7 (invariance under nice moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Nonneg

variable [DecidableEq Point]

variable (H) in
/-- A domain transported along a handle slide is nonnegative exactly when the original domain
{lean}`E` is nonnegative and its multiplicity $`E(R_q) - \partial E(a)` on the strip along each
$`\alpha_2`-arc starting at $`q \ne c` is nonnegative: the coefficient $`\partial E(a)` of the
boundary of {lean}`E` on the $`\alpha`-arc starting at {lean}`a` is at most the multiplicity of
{lean}`E` on the region $`R_q` to the right of the arc starting at $`q`. -/
theorem handleSlideDomain_nonneg_iff (a c : Point) {E : Region → ℤ} :
    0 ≤ H.handleSlideDomain a c E ↔
      0 ≤ E ∧ ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q) := by
  refine ⟨fun h => ⟨fun r => by simpa using h (Sum.inl r), fun q hq hqc => ?_⟩,
    fun ⟨h0, h⟩ => ?_⟩
  · have hq' := h (Sum.inr ⟨q, hq⟩)
    rw [Pi.zero_apply, H.handleSlideDomain_inr_of_ne (q := ⟨q, hq⟩) _ hqc] at hq'
    linarith
  · rintro (r | ⟨q, hq⟩)
    · simpa using h0 r
    · by_cases hqc : q = c
      · subst hqc
        simpa using h0 (H.alphaLeft a)
      · rw [Pi.zero_apply, H.handleSlideDomain_inr_of_ne (q := ⟨q, hq⟩) _ hqc]
        linarith [h q hq hqc]

end Nonneg

variable [DecidableEq Point] [Fintype Point] [DecidableEq Region] [Fintype Region] {a c : Point}
  (h : H.IsHandleSlideArc a c)

/-- *The counted domains after a handle slide.* The domains counted by the hat differential of the
new diagram between two old generators are the transports of the domains $`E` counted in the old
diagram whose boundary has coefficient $`\partial E(a)` on the $`\alpha`-arc starting at {lean}`a`
at most the multiplicity $`E(R_q)` to the right of every $`\alpha_2`-arc starting at a point
$`q \ne c`. -/
theorem hatDomains_handleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.handleSlide h).hatDomains (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      H.handleSlideDomain a c '' {E ∈ H.hatDomains χ x y |
        ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)} := by
  rw [hatDomains_eq_image_of_isDomainBetween_iff (H.handleSlideDomain a c)
    (fun _ => isDomainBetween_handleSlide_handleSlideDomain_iff h)
    (fun _ hE => ⟨_, ((isDomainBetween_handleSlide_iff h).mp hE).1.symm⟩)
    (fun _ _ => by simp) (fun E _ => maslovIndex_handleSlide_handleSlideDomain h χ x y E)
    (fun _ hE => ((H.handleSlideDomain_nonneg_iff a c).mp hE).1)]
  congr 1
  ext E
  exact and_congr_right fun hE =>
    (H.handleSlideDomain_nonneg_iff a c).trans (and_iff_right (mem_hatDomains_iff.mp hE).2.2.1)

/-- *The coefficients of the hat differential after a handle slide.* The coefficient of an old
generator {lean}`y` in the hat differential of an old generator {lean}`x` in the new diagram is the
number, modulo two, of the domains $`E` counted from {lean}`x` to {lean}`y` in the old diagram with
$`\partial E(a) \le E(R_q)` for every $`q \ne c` on $`\alpha_2`. -/
theorem hatCoefficient_handleSlide (χ : Region → ℤ) (x y : H.Generator) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      {E ∈ H.hatDomains χ x y |
        ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)}.ncard := by
  rw [hatCoefficient_def, hatDomains_handleSlide,
    Set.ncard_image_of_injective _ (H.handleSlideDomain_injective a c)]

/-- A handle slide does not change the coefficient of the hat differential between two old
generators when every domain $`E` counted between them satisfies $`\partial E(a) \le E(R_q)` for
every $`q \ne c` on $`\alpha_2`. -/
theorem hatCoefficient_handleSlide_of_forall {χ : Region → ℤ} {x y : H.Generator}
    (hE : ∀ E ∈ H.hatDomains χ x y,
      ∀ q, H.alpha q = H.alpha c → q ≠ c → H.alphaBoundary E a ≤ E (H.alphaRight q)) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) = H.hatCoefficient χ x y := by
  rw [hatCoefficient_handleSlide, hatCoefficient_def, Set.sep_eq_self_iff_mem_true.mpr hE]

/-- *A handle slide along an arc through a basepoint region does not change the hat differential
between old generators.* When the region $`R`, which is
{name}`TauCeti.HeegaardRegionSystem.alphaLeft` of $`H` at $`a`, through which $`\alpha_1` is slid
contains a basepoint, the coefficient of an old generator {lean}`y` in the hat differential of an
old generator {lean}`x` is the same in the new diagram as in the old one. -/
theorem hatCoefficient_handleSlide_of_mem_range_basepoint {χ : Region → ℤ}
    (hR : H.alphaLeft a ∈ Set.range H.basepoint) (x y : H.Generator) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) (handleSlideGenerator h x)
        (handleSlideGenerator h y) = H.hatCoefficient χ x y :=
  hatCoefficient_handleSlide_of_forall h fun _ hE _ _ _ =>
    alphaBoundary_le_of_mem_hatDomains hE hR _

end HeegaardRegionSystem

end TauCeti
