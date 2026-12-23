/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.FramedGauge.OrderInclusion
public import TauCeti.Analysis.PDE.Vortex.Moduli.Topology
import TauCeti.Analysis.PDE.Vortex.Dilation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth and the Sobolev moduli spaces of framed plane vortices

Two models of the moduli space of framed degree-$`m` plane vortices are in use.

* *The smooth model.* The smooth framed vortices of the normalized equation, with the topology of
  locally uniform convergence ({forward_lean}`TauCeti.Vortex.framedVortices 1 m`), modulo the smooth
  framed gauge group, the smooth circle-valued maps tending to one at infinity. The zero divisor
  identifies this orbit space with $`\operatorname{Sym} \mathbb{C} m`
  ({name}`TauCeti.Vortex.framedVortexModuliHomeomorph`).
* *The Sobolev model.* For an integer $`k \ge 4`, the continuous vortices of the affine Sobolev
  space $`A_m^k = x_m + H^k(\mathbb{C}; iT^*\mathbb{C} \oplus \mathbb{C})` modulo the Sobolev gauge
  group $`G_{k+1}` ({name}`TauCeti.Vortex.SobolevFieldSpace.vortexModuli`), on which the Fredholm,
  slice and smooth theory is set up. The zero divisor identifies it with
  $`\operatorname{Sym} \mathbb{C} m` as well
  ({name}`TauCeti.Vortex.SobolevFieldSpace.vortexModuliHomeomorph`).

This file compares them. A smooth framed vortex need not lie in $`A_m^k`, since the phase of its
section may approach the winding phase only like $`1 / |z|`. But a smooth framed gauge normalizes it
into $`A_m^s` for every $`s`
({name}`TauCeti.Vortex.exists_framedGaugeGroup_smul_mem_framedFieldSpace`), and two smooth framed
vortices are gauge equivalent exactly when they have the same divisor. The comparison
{forward}`TauCeti.Vortex.SobolevFieldSpace.framedVortexOrbitHomeomorphVortexModuli` is the
homeomorphism

$`\operatorname{framedVortices}(1, m) / \operatorname{framedGaugeGroup} \simeq_{t} \operatorname{vortexModuli}`

that sends the orbit of a smooth framed vortex $`x` to the $`G_{k+1}`-orbit of every smooth framed
gauge transform $`u \cdot x` lying in $`A_m^k`
({forward}`TauCeti.Vortex.SobolevFieldSpace.coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul`).
Such a transform exists, and can be chosen smooth and in every $`A_m^s`
({forward}`TauCeti.Vortex.SobolevFieldSpace.exists_coe_framedVortexOrbitHomeomorphVortexModuli_mk_eq`).
The comparison keeps the zero divisor
({forward}`TauCeti.Vortex.SobolevFieldSpace.vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli`)
and commutes with the maps between the Sobolev moduli spaces of different orders
({forward}`TauCeti.Vortex.SobolevFieldSpace.vortexModuliInclusion_framedVortexOrbitHomeomorphVortexModuli`).
So the orbit space of the smooth framed vortices is identified, as a topological space and
compatibly with the change of order, with the Sobolev moduli space of every order $`k \ge 4`, which
carries the smooth atlas of the Coulomb slices.

## Main definitions

* {forward}`TauCeti.Vortex.SobolevFieldSpace.framedVortexOrbitHomeomorphVortexModuli`: the
  homeomorphism from the orbit space of the smooth framed vortices onto the Sobolev vortex moduli
  space.

## Main results

* {forward}`TauCeti.Vortex.SobolevFieldSpace.coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul`:
  the comparison sends the orbit of a smooth framed vortex to the orbit of any smooth framed gauge
  transform of it lying in $`A_m^k`.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.exists_coe_framedVortexOrbitHomeomorphVortexModuli_mk_eq`:
  such a transform exists, smooth and in every $`A_m^s`.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli`:
  the comparison keeps the zero divisor.
* {forward}`TauCeti.Vortex.SobolevFieldSpace.vortexModuliInclusion_framedVortexOrbitHomeomorphVortexModuli`:
  the comparison commutes with the inclusions of Sobolev orders.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

namespace TauCeti.Vortex

namespace SobolevFieldSpace

open scoped ContDiff

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ} [Fact (1 < k)] {hs : 1 < (k : ℝ) + 1}

variable (f m hs) in
/-- *The smooth and the Sobolev moduli spaces of framed vortices are homeomorphic.* For $`k \ge 4`,
the orbit space of the smooth framed degree-{lean}`m` vortices of the normalized equation, with the
topology of locally uniform convergence, is homeomorphic to the vortex moduli space of
$`A_m^k / G_{k+1}`. The orbit of a smooth framed vortex goes to the orbit of any of its smooth
framed gauge transforms lying in $`A_m^k`
({forward}`coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul`). It is the divisor
homeomorphism of the smooth model onto {lean}`Sym ℂ m` followed by the inverse of that of the
Sobolev model. -/
noncomputable def framedVortexOrbitHomeomorphVortexModuli (hk : 3 < k) :
    MulAction.orbitRel.Quotient framedGaugeGroup (framedVortices 1 m) ≃ₜ vortexModuli f m hs :=
  (TauCeti.Vortex.framedVortexModuliHomeomorph one_pos m).trans
    (vortexModuliHomeomorph f m hs hk).symm

/-- *The comparison keeps the zero divisor*: the divisor of the Sobolev vortex orbit of a smooth
framed vortex orbit is the divisor of its vortices. -/
@[simp]
theorem vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli (hk : 3 < k)
    (q : MulAction.orbitRel.Quotient framedGaugeGroup (framedVortices 1 m)) :
    vortexModuliDivisor hs hk (framedVortexOrbitHomeomorphVortexModuli f m hs hk q) =
      TauCeti.Vortex.framedVortexModuliHomeomorph one_pos m q := by
  rw [← vortexModuliHomeomorph_apply, framedVortexOrbitHomeomorphVortexModuli,
    Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- The inverse of the comparison sends a Sobolev vortex orbit to the smooth framed vortex orbit
with the same divisor. -/
@[simp]
theorem framedVortexModuliHomeomorph_framedVortexOrbitHomeomorphVortexModuli_symm (hk : 3 < k)
    (q : vortexModuli f m hs) :
    TauCeti.Vortex.framedVortexModuliHomeomorph one_pos m
        ((framedVortexOrbitHomeomorphVortexModuli f m hs hk).symm q) =
      vortexModuliDivisor hs hk q := by
  rw [← vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli (f := f) (hs := hs) hk,
    Homeomorph.apply_symm_apply]

/-- A smooth framed gauge transform of a smooth framed vortex of the normalized equation is a
smooth solution of the vortex equation. -/
private theorem contDiff_smul_and_equation_smul_eq_zero (x : framedVortices 1 m)
    (u : framedGaugeGroup) :
    ContDiff ℝ ∞ (u • ⇑(x : C(ℂ, EuclideanSpace ℝ (Fin 4)))) ∧
      ∀ z, equation (u • ⇑(x : C(ℂ, EuclideanSpace ℝ (Fin 4)))) z = 0 := by
  obtain ⟨hc, hsol, -⟩ := mem_framedVortexSubMulAction.1
    ((framedVortexSubMulAction 1 m).smul_mem u (mem_framedVortices.1 x.property))
  exact ⟨hc, fun z ↦ by simpa only [coupledEquation_one] using hsol z⟩

/-- *The comparison is induced by normalizing gauges.* For $`k \ge 4`, if a field {lean}`y` of
$`A_m^k` is a smooth framed gauge transform $`u \cdot x` of a smooth framed vortex {lean}`x`, then
the comparison sends the orbit of {lean}`x` to the $`G_{k+1}`-orbit of {lean}`y`. -/
theorem coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul (hk : 3 < k)
    (x : framedVortices 1 m) {y : SobolevFieldSpace f m k} (u : framedGaugeGroup)
    (hyx : ⇑y = u • ⇑(x : C(ℂ, EuclideanSpace ℝ (Fin 4)))) :
    (framedVortexOrbitHomeomorphVortexModuli f m hs hk (Quotient.mk'' x) :
        MulAction.orbitRel.Quotient (SobolevTopologicalGaugeGroup hs) (SobolevFieldSpace f m k)) =
      Quotient.mk _ y := by
  have hy (z : ℂ) : equation y z = 0 := hyx ▸ (contDiff_smul_and_equation_smul_eq_zero x u).2 z
  suffices h : framedVortexOrbitHomeomorphVortexModuli f m hs hk (Quotient.mk'' x) =
      ⟨Quotient.mk _ y, mk_mem_vortexModuli hy⟩ from congrArg Subtype.val h
  -- Both orbits have the divisor of `x`, which the gauge `u` does not change.
  refine vortexModuliDivisor_injective hk ?_
  rw [vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli, framedVortexModuliHomeomorph_mk,
    vortexModuliDivisor_mk hk hy, eq_comm, sobolevVortexDivisor_eq_iff]
  have h := isZeroMultiplicity_sectionValue_framedGaugeGroup_smul
    (isZeroMultiplicity_sectionValue_framedVortexDivisor ((framedVortexEquiv 1 m).symm x)) u
  rw [coe_framedVortexEquiv_symm, ← hyx] at h
  simpa only [coe_toFramedFieldSpace] using h

/-- *The inverse of the comparison.* For $`k \ge 4`, if a vortex {lean}`y` of $`A_m^k` is a smooth
framed gauge transform $`u \cdot x` of a smooth framed vortex {lean}`x`, the inverse comparison
sends the $`G_{k+1}`-orbit of {lean}`y` to the orbit of {lean}`x`. -/
theorem framedVortexOrbitHomeomorphVortexModuli_symm_mk_of_coe_eq_smul (hk : 3 < k)
    (x : framedVortices 1 m) {y : SobolevFieldSpace f m k} (hy : ∀ z, equation y z = 0)
    (u : framedGaugeGroup) (hyx : ⇑y = u • ⇑(x : C(ℂ, EuclideanSpace ℝ (Fin 4)))) :
    (framedVortexOrbitHomeomorphVortexModuli f m hs hk).symm
        ⟨Quotient.mk _ y, mk_mem_vortexModuli hy⟩ = Quotient.mk'' x :=
  (Homeomorph.symm_apply_eq _).2 <| Subtype.ext <|
    (coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul hk x u hyx).symm

/-- *Normalized representatives.* For $`k \ge 4`, every smooth framed vortex {lean}`x` has a smooth
framed gauge transform $`y = u \cdot x` that is smooth and lies in $`A_m^s` for every $`s`, and the
comparison sends the orbit of {lean}`x` to the $`G_{k+1}`-orbit of $`y`. -/
theorem exists_coe_framedVortexOrbitHomeomorphVortexModuli_mk_eq (hk : 3 < k)
    (x : framedVortices 1 m) :
    ∃ (u : framedGaugeGroup) (y : SobolevFieldSpace f m k),
      ⇑y = u • ⇑(x : C(ℂ, EuclideanSpace ℝ (Fin 4))) ∧ ContDiff ℝ ∞ y ∧
        (∀ s : ℝ, ⇑y ∈ framedFieldSpace f m s) ∧
        (framedVortexOrbitHomeomorphVortexModuli f m hs hk (Quotient.mk'' x) :
            MulAction.orbitRel.Quotient (SobolevTopologicalGaugeGroup hs)
              (SobolevFieldSpace f m k)) = Quotient.mk _ y := by
  obtain ⟨hx, hsol, hfr⟩ := mem_framedVortexSubMulAction.1 (mem_framedVortices.1 x.property)
  obtain ⟨u, -, hmem, -⟩ := exists_framedGaugeGroup_smul_mem_framedFieldSpace hx
    (fun z ↦ by simpa only [coupledEquation_one] using hsol z) hfr
  have hc := (contDiff_smul_and_equation_smul_eq_zero x u).1
  exact ⟨u, ⟨_, hmem f k, hc.continuous⟩, rfl, hc, hmem f,
    coe_framedVortexOrbitHomeomorphVortexModuli_mk_of_coe_eq_smul hk x u rfl⟩

/-- *The comparison does not depend on the Sobolev order*: for $`4 \le k \le k'`, it commutes with
the map of vortex moduli induced by the inclusion $`A_m^{k'} \subseteq A_m^k`. -/
@[simp]
theorem vortexModuliInclusion_framedVortexOrbitHomeomorphVortexModuli {k' : ℕ} [Fact (1 < k')]
    {hs' : 1 < (k' : ℝ) + 1} (hk : 3 < k) (h : k ≤ k')
    (q : MulAction.orbitRel.Quotient framedGaugeGroup (framedVortices 1 m)) :
    vortexModuliInclusion (hs := hs) h
        (framedVortexOrbitHomeomorphVortexModuli f m hs' (hk.trans_le h) q) =
      framedVortexOrbitHomeomorphVortexModuli f m hs hk q := by
  refine vortexModuliDivisor_injective hk ?_
  rw [vortexModuliDivisor_vortexModuliInclusion,
    vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli,
    vortexModuliDivisor_framedVortexOrbitHomeomorphVortexModuli]

end SobolevFieldSpace

end TauCeti.Vortex
