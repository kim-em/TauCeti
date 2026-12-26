/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Basic
public import TauCeti.RingTheory.Valuation.Continuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous valuations on the tilt via the sharp map

Let $`B` be a complete Hausdorff uniform Tate ring in which $`p` is topologically nilpotent. Any
continuous valuation $`v` on $`B` pulls back along the multiplicative sharp map
$`\sharp : B^\flat \to B` ($`x \mapsto x^{(0)}`) to a continuous valuation $`v \circ \sharp` on
$`B^\flat`. Although $`\sharp` is not additive, the limit formula
$`(a + b)^\sharp = \lim_m (a^{(m)} + b^{(m)})^{p^m}` together with local constancy of $`v` off its
support ({name}`Valuation.IsContinuous.eventually_eq`) yields the ultrametric inequality
$`v((a + b)^\sharp) \le \max(v(a^\sharp), v(b^\sharp))`.

## Main definitions

* {forward}`Valuation.uniformTilt`: pullback of a continuous valuation on $`B` along
  $`\sharp` : {forward_lean}`TauCeti.Perfectoid.uniformTilt p B → B`.

## Main results

* {forward}`Valuation.uniformTilt_apply`: evaluation formula
  $`\operatorname{uniformTilt}(v, hv)(a) = v(\operatorname{coeff}(p, B, 0, a))`.
* {forward}`Valuation.isContinuous_uniformTilt`: {name}`Valuation.uniformTilt` of $`v` and $`hv` is
  continuous.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §6, proof of Theorem 6.3.
* K. S. Kedlaya, _Nonarchimedean geometry of Witt vectors and the tilting equivalence_, Arizona
  Winter School 2017, Lemma 2.6.12.
-/

public section

open Filter Topology TauCeti.Huber
open TauCeti.Perfectoid.uniformTilt (coeff coeff_add coeff_pow_p_pow continuous_coeff)

namespace Valuation

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- Pulling back a continuous valuation {lean}`v` on {lean}`B` along the sharp map $`\sharp` :
{forward_lean}`TauCeti.Perfectoid.uniformTilt p B → B` yields a valuation on
{lean}`TauCeti.Perfectoid.uniformTilt p B`. -/
noncomputable def uniformTilt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation B Γ₀) (hv : v.IsContinuous) :
    Valuation (TauCeti.Perfectoid.uniformTilt p B) Γ₀ where
  toFun a := v (coeff p B 0 a)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp
  map_add_le_max' a b := by
    rcases eq_or_ne (v (coeff p B 0 (a + b))) 0 with hz | hne
    · simp [hz]
    · obtain ⟨m, hm⟩ := ((coeff_add a b 0).eventually (hv.eventually_eq hne)).exists
      have ha : v (coeff p B m a) ^ p ^ m = v (coeff p B 0 a) := by
        simpa only [← map_pow, zero_add] using congrArg v (coeff_pow_p_pow a 0 m)
      have hb : v (coeff p B m b) ^ p ^ m = v (coeff p B 0 b) := by
        simpa only [← map_pow, zero_add] using congrArg v (coeff_pow_p_pow b 0 m)
      calc
        v (coeff p B 0 (a + b)) = v ((coeff p B m a + coeff p B m b) ^ p ^ m) := by
          simpa only [zero_add] using hm.symm
        _ = v (coeff p B m a + coeff p B m b) ^ p ^ m := map_pow _ _ _
        _ ≤ max (v (coeff p B m a)) (v (coeff p B m b)) ^ p ^ m :=
          pow_le_pow_left (v.map_add _ _) (p ^ m)
        _ = max (v (coeff p B 0 a)) (v (coeff p B 0 b)) := by rw [max_pow, ha, hb]

/-- Evaluating {lean}`v.uniformTilt (p := p) hv` at {lean}`a` applies {lean}`v` to the zeroth
coordinate $`a^\sharp`. -/
@[simp]
theorem uniformTilt_apply {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation B Γ₀) (hv : v.IsContinuous) (a : TauCeti.Perfectoid.uniformTilt p B) :
    v.uniformTilt (p := p) hv a = v (coeff p B 0 a) :=
  (rfl)

/-- The pullback of a continuous valuation {lean}`v` on {lean}`B` along $`\sharp` :
{forward_lean}`TauCeti.Perfectoid.uniformTilt p B → B` is continuous on
{lean}`TauCeti.Perfectoid.uniformTilt p B`. -/
theorem isContinuous_uniformTilt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation B Γ₀) (hv : v.IsContinuous) :
    (v.uniformTilt (p := p) hv).IsContinuous := by
  rw [Valuation.isContinuous_def]
  intro b
  exact ((Valuation.isContinuous_def.mp hv) (coeff p B 0 b)).preimage (continuous_coeff 0)

end Valuation
