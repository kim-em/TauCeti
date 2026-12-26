/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Group.Action.ScalarAction

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Sah's lemma for one-cocycles

Let a group $`G` act on an abelian group $`M`, and let $`z : G` act on $`M` by a map
$`m \mapsto z \cdot m` that commutes with the action of $`G` and for which
$`m \mapsto z \cdot m - m` is bijective; the typical case is a scalar $`r` of a coefficient ring
with $`r - 1` a unit. *Sah's lemma* says that every $`1`-cocycle is then a coboundary when $`z` is
central. This file proves the cocycle form that the Selmer arguments use, in which $`z` is only
central _modulo the zero locus of the cocycle_: if $`c` vanishes at every element
$`(z \cdot g)^{-1} \cdot (g \cdot z)`, then $`c` is the coboundary of the unique $`m` with
$`z \cdot m - m = c z`.

The computation is the comparison of $`c(g \cdot z) = g \cdot c(z) + c(g)` with
$`c(z \cdot g) = z \cdot c(g) + c(z)`. The two products differ by the factor
$`(z \cdot g)^{-1} \cdot (g \cdot z)` on the right, at which $`c` vanishes, so
$`z \cdot c g - c g = g \cdot c z - c z`
({forward}`groupCohomology.IsCocycle₁.smul_apply_sub_apply_eq`). Writing $`c z = z \cdot m - m` and
using that the action of $`z` commutes with that of $`g` turns the right-hand side into the image of
$`g \cdot m - m` under $`m \mapsto z \cdot m - m`, and injectivity of that map gives
$`c g = g \cdot m - m`.

This is the cocycle core of the restriction statement of
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Sah`: a class whose
restriction to a subgroup $`L` vanishes has a representative vanishing on $`L`, and if every element
$`(z \cdot g)^{-1} \cdot (g \cdot z)` lies in $`L` the lemma applies.

## Main statements

* {forward}`groupCohomology.IsCocycle₁.smul_apply_sub_apply_eq`: the identity
  $`z \cdot c g - c g = g \cdot c z - c z` when $`c` vanishes at
  $`(z \cdot g)^{-1} \cdot (g \cdot z)`.
* {forward}`groupCohomology.IsCocycle₁.isCoboundary₁_of_bijective`: a $`1`-cocycle vanishing at all
  the elements $`(z \cdot g)^{-1} \cdot (g \cdot z)` is a coboundary when the action of $`z`
  commutes with that of $`G` and $`m \mapsto z \cdot m - m` is bijective.
* {forward}`groupCohomology.IsCocycle₁.isCoboundary₁_of_smul_eq`: the same when $`z` acts by a
  scalar $`r` of a ring with $`r - 1` a unit, through {name}`TauCeti.smul_comm_of_smul_eq` and
  {name}`TauCeti.bijective_smul_sub_of_smul_eq`.
* {forward}`groupCohomology.IsCocycle₁.isCoboundary₁_of_commute`: Sah's lemma, for $`z` central in
  $`G`.
* {forward}`groupCohomology.subsingleton_H1_of_commute`: Sah's lemma for a representation $`A`,
  $`H^1(G, A) = 0` when $`z` is central and $`\rho_A(z) - 1` is bijective.

## Provenance

The argument is adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), file src/New/Congruences/Selmer/SelmerData.lean, declarations
New.Selmer.SelmerDatum's commutator lemma for cocycles (at $`\gamma`) and New.Selmer.SelmerDatum's
lemma that cocycles vanish for a Sah group, where it is stated for cocycles normalised to vanish at
$`z`, with values in $`(O / a)^n` under a matrix representation. Here it is stated for an arbitrary
action and an arbitrary bijective $`m \mapsto z \cdot m - m`.

## References

* C.-H. Sah, _Automorphisms of finite groups_, J. Algebra 10 (1968), 47–68: the lemma that a
  central element $`z` kills $`H^n(G, M)` through $`z - 1`.
-/

public section

namespace groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- *The Sah identity.* If a $`1`-cocycle {lean}`c` vanishes at
$`(z \cdot g)^{-1} \cdot (g \cdot z)`, the factor by which $`g \cdot z` differs from $`z \cdot g`,
then {lean}`z • c g - c g = g • c z - c z`. -/
theorem IsCocycle₁.smul_apply_sub_apply_eq (hc : IsCocycle₁ c) {z g : G}
    (h : c ((z * g)⁻¹ * (g * z)) = 0) :
    z • c g - c g = g • c z - c z := by
  have hmul : z * g * ((z * g)⁻¹ * (g * z)) = g * z := by group
  have hgz := hc (z * g) ((z * g)⁻¹ * (g * z))
  rw [hmul, h, smul_zero, zero_add, hc g z, hc z g] at hgz
  rw [sub_eq_sub_iff_add_eq_add]
  exact hgz.symm.trans (add_comm _ _) |>.trans (by abel)

/-- *Sah's lemma, cocycle form.* Let $`z : G` act on {lean}`M` by a map commuting with the action of
{lean}`G`, with $`m \mapsto z \cdot m - m` bijective. A $`1`-cocycle vanishing at every
$`(z \cdot g)^{-1} \cdot (g \cdot z)` is a coboundary: it is $`g \mapsto g \cdot m - m` for the $`m`
with $`z \cdot m - m = c z`. -/
theorem IsCocycle₁.isCoboundary₁_of_bijective (hc : IsCocycle₁ c) {z : G}
    (h : ∀ g, c ((z * g)⁻¹ * (g * z)) = 0) (hz : ∀ (g : G) (m : M), z • g • m = g • z • m)
    (hbij : Function.Bijective fun m : M => z • m - m) :
    IsCoboundary₁ c := by
  obtain ⟨m, hm⟩ := hbij.2 (c z)
  refine ⟨m, fun g => hbij.1 ?_⟩
  simp only at hm ⊢
  rw [hc.smul_apply_sub_apply_eq (h g), ← hm, smul_sub, smul_sub, hz]
  abel

/-- *Sah's lemma for a scalar.* If {lean}`z` acts on {lean}`M` by a scalar {lean}`r` of a ring
{lean}`R` acting compatibly with {lean}`G`, and $`r - 1` is a unit, then a $`1`-cocycle vanishing at
every $`(z \cdot g)^{-1} \cdot (g \cdot z)` is a coboundary. -/
theorem IsCocycle₁.isCoboundary₁_of_smul_eq {R : Type*} [Ring R] [Module R M]
    [SMulCommClass G R M] (hc : IsCocycle₁ c) {z : G} (h : ∀ g, c ((z * g)⁻¹ * (g * z)) = 0)
    {r : R} (hzr : ∀ m : M, z • m = r • m) (hr : IsUnit (r - 1)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_bijective h (TauCeti.smul_comm_of_smul_eq hzr)
    (TauCeti.bijective_smul_sub_of_smul_eq hzr hr)

/-- *Sah's lemma.* If {lean}`z` is central in {lean}`G` and $`m \mapsto z \cdot m - m` is bijective,
every $`1`-cocycle is a coboundary, so $`H^1(G, M) = 0`. -/
theorem IsCocycle₁.isCoboundary₁_of_commute (hc : IsCocycle₁ c) {z : G}
    (hzG : ∀ g, Commute z g) (hbij : Function.Bijective fun m : M => z • m - m) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_bijective
    (fun g => by rw [(hzG g).eq, inv_mul_cancel, map_one_of_isCocycle₁ hc])
    (fun g m => by rw [← mul_smul, (hzG g).eq, mul_smul]) hbij

end groupCohomology

namespace groupCohomology

universe u

/-- *Sah's lemma for a representation.* If {lean}`z` is central in {lean}`G` and {lean}`A.ρ z - 1`
is bijective, then $`H^1(G, A) = 0`. This is {name}`IsCocycle₁.isCoboundary₁_of_commute` for the
action of {lean}`G` on {lean}`A` through {lean}`A.ρ`. -/
theorem subsingleton_H1_of_commute {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)
    {z : G} (hzG : ∀ g, Commute z g) (hbij : Function.Bijective (A.ρ z - 1 : Module.End k A)) :
    Subsingleton (H1 A) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using H1_induction_on with | h f => ?_
  rw [H1π_eq_zero_iff]
  -- view `A` as a `G`-module through `A.ρ`, so that the cocycle form above applies
  let : DistribMulAction G A := DistribMulAction.compHom A A.ρ
  have smul_def (g : G) (m : A) : g • m = A.ρ g m := rfl
  have hc : IsCocycle₁ (f : G → A) := fun g h ↦ by
    simpa [smul_def] using (mem_cocycles₁_iff (f : G → A)).1 f.property g h
  have hbij' : Function.Bijective fun m : A ↦ z • m - m := by
    convert hbij using 1
    ext m
    simp [smul_def]
  obtain ⟨m, hm⟩ := hc.isCoboundary₁_of_commute hzG hbij'
  exact ⟨m, funext fun g ↦ by simpa [smul_def] using hm g⟩

end groupCohomology
