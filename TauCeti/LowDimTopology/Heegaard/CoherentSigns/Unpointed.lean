/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CoherentSigns
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Coherent sign systems through the basepoints

Ozsváth and Szabó orient the moduli spaces of all Whitney disks, not only of those avoiding the
basepoints: the minus, infinity and plus flavors of Heegaard Floer homology count disks through the
basepoint with powers of $`U`, so their integral differentials need orientations of these disks too.
Two orientation systems differ by a sign on every disk, multiplicative under juxtaposition. For the
abstract region incidence data {name}`TauCeti.HeegaardRegionSystem`, with domains in place of
Whitney disks, these changes are the coherent sign systems
{name (full := TauCeti.HeegaardRegionSystem.CoherentSigns)}`CoherentSigns` of the diagram
{name (full := TauCeti.HeegaardRegionSystem.unpointed)}`unpointed` with its basepoints forgotten:
a sign $`s(x, y, D) \in \mathbb{Z}^x` on every domain $`D` from $`x` to $`y`, through the
basepoints or not. The general theory of {module}`TauCeti.LowDimTopology.Heegaard.CoherentSigns`
applies to them as it stands: they form a group, the gauge transformations are the
{name (full := TauCeti.HeegaardRegionSystem.coboundary)}`coboundary` sign systems of that diagram,
and their characters are defined on all the domains from a generator to itself
({name (full := TauCeti.HeegaardRegionSystem.mem_periodicDomains_unpointed_iff)}`mem_periodicDomains_unpointed_iff`).
This file relates them to the coherent sign systems
{name}`TauCeti.HeegaardRegionSystem.CoherentSigns` of $`H` on the domains avoiding the basepoints.

* *Restriction.* Restricting to the domains avoiding the basepoints gives a coherent sign system of
  $`H`
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.restrict)}`CoherentSigns.restrict`),
  and the restriction of a gauge transformation is the gauge transformation of the same signs on the
  generators
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.restrict_coboundary)}`CoherentSigns.restrict_coboundary`).
* *The sign of the surface.* The whole surface $`\Sigma = 1` is a domain from every generator to
  itself through every basepoint. Its sign $`s(x, x, \Sigma)`
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.surfaceSign)}`CoherentSigns.surfaceSign`)
  is the same at two generators joined by a domain, and a gauge transformation gives it the sign
  $`1`.

*Families of domains through the basepoints.* Let $`A(z)`, one for each basepoint $`z`, be domains
from every generator to itself, periodic once the basepoints are forgotten, with multiplicity one at
$`z` and zero at the other basepoints. A domain $`D` from $`x` to $`y` is the domain
$`D - \sum_z n_z(D) A(z)` from $`x` to $`y` avoiding the basepoints, followed by $`n_z(D)` copies of
each $`A(z)` at $`y`. So a coherent sign system through the basepoints is determined by its
restriction and the signs $`s(x, x, A(z))`
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.familySign)}`CoherentSigns.familySign`):

$`s(x, y, D) = s(x, y, D - \sum_z n_z(D) A(z)) \prod_z s(y, y, A(z))^{n_z(D)}`

({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow)}`CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow`,
{forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.eq_of_restrict_eq_of_familySign_eq)}`CoherentSigns.eq_of_restrict_eq_of_familySign_eq`).
Conversely the right-hand side, for a coherent sign system $`s_0` on the domains avoiding the
basepoints and signs $`\varepsilon_z` in place of $`s(y, y, A(z))`, is a coherent sign system
through the basepoints
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.extendFamily)}`CoherentSigns.extendFamily`),
restricting to $`s_0` and giving each $`A(z)` the sign $`\varepsilon_z`. Hence restriction
identifies the systems giving every $`A(z)` the sign $`1` with the coherent sign systems on the
domains avoiding the basepoints
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.kerFamilySignEquiv)}`CoherentSigns.kerFamilySignEquiv`),
the gauge transformations are the systems with trivial characters giving every $`A(z)` the sign $`1`
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_unpointed_iff_familySign)}`CoherentSigns.mem_range_coboundary_unpointed_iff_familySign`),
and when every generator is joined to $`x` by a domain the coherent sign systems through the
basepoints modulo gauge transformations are the pairs of a character of the periodic domains with
values in $`\mathbb{Z}^x` and a sign for each basepoint
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryFamilySignEquiv)}`CoherentSigns.quotientRangeCoboundaryFamilySignEquiv`).
The domains of the components of $`\Sigma - \alpha` containing the basepoints are such a family when
distinct basepoints lie in distinct components
({module -checked}`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed`).

*A single basepoint.* In a diagram with a single basepoint $`z`, the whole surface is such a family:
a domain $`D` from $`x` to $`y` is the domain $`D - n_z(D) \Sigma` from $`x` to $`y` avoiding $`z`,
followed by $`n_z(D)` copies of $`\Sigma` at $`y`. So a coherent sign system through the basepoint
is determined by its restriction and the sign of the surface:

$`s(x, y, D) = s(x, y, D - n_z(D) \Sigma) s(y, y, \Sigma)^{n_z(D)}`

({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_zpow)}`CoherentSigns.sign_eq_sign_restrict_mul_zpow`,
{forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.eq_of_restrict_eq_of_surfaceSign_eq)}`CoherentSigns.eq_of_restrict_eq_of_surfaceSign_eq`).
Conversely the right-hand side, for a coherent sign system $`s_0` on the domains avoiding $`z` and a
sign $`\varepsilon` in place of $`s(y, y, \Sigma)`, is a coherent sign system through the basepoint
({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.extend)}`CoherentSigns.extend`, the
extension along the whole surface), restricting to $`s_0` and giving the surface the sign
$`\varepsilon`. Hence:

* every coherent sign system on the domains avoiding the basepoint extends through it, uniquely if
  the whole surface is to have the sign $`1`: restriction identifies the systems giving the surface
  the sign $`1` with the coherent sign systems on the domains avoiding the basepoint
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.kerSurfaceSignEquiv)}`CoherentSigns.kerSurfaceSignEquiv`);
* a coherent sign system through the basepoint is a gauge transformation exactly when the characters
  of its restriction are trivial and it gives the surface the sign $`1`
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_unpointed_iff)}`CoherentSigns.mem_range_coboundary_unpointed_iff`);
* when every generator is joined to $`x` by a domain, the coherent sign systems through the
  basepoint modulo gauge transformations are the pairs of a character of the periodic domains with
  values in $`\mathbb{Z}^x` and a sign
  ({forward (full := TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryUnpointedEquiv)}`CoherentSigns.quotientRangeCoboundaryUnpointedEquiv`).
  The domains from $`x` to itself are the sums of a periodic domain and a multiple of $`\Sigma`
  ({name}`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains`),
  so these pairs are the characters of the domains from $`x` to itself, which the classification
  {name (full := TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryEquiv)}`CoherentSigns.quotientRangeCoboundaryEquiv`
  of the diagram with its basepoints forgotten gives. On a geometric diagram of $`Y` this is the
  splitting $`\pi_2(x, x) \cong \mathbb{Z} \oplus H^1(Y; \mathbb{Z})` of Ozsváth and Szabó, whose
  identification with the domains is geometric and is not formalized here.

The hat differential counts only domains avoiding the basepoints, so a coherent sign system through
the basepoints changes the signed hat coefficients as its restriction does
({forward}`TauCeti.HeegaardRegionSystem.signedHatCoefficient_mul_sign_restrict`). Diagrams with
several basepoints, where the whole surface is replaced by the components of $`\Sigma - \alpha`, are
treated in {module -checked}`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed`; that every
coherent sign system on the domains avoiding the basepoints extends through them is proved there
({name (scope := "TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed")}`TauCeti.HeegaardRegionSystem.CoherentSigns.restrict_surjective`).

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.restrict`: restriction of a coherent sign
  system through the basepoints to the domains avoiding them.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.surfaceSign`: the sign of the whole surface
  at each generator.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.familySign`: the signs of a family of
  domains, one for each basepoint, at each generator.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.extendFamily`: the extension through the
  basepoints of a coherent sign system on the domains avoiding them, along a family of domains with
  prescribed signs.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.extend`: the extension through a single
  basepoint of a coherent sign system on the domains avoiding it, with a prescribed sign of the
  surface.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow`: the
  sign of a domain from the restriction and the signs of a family of domains through the basepoints.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.kerFamilySignEquiv`: the systems giving every
  domain of the family the sign $`1` are the coherent sign systems on the domains avoiding the
  basepoints.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryFamilySignEquiv`: the
  coherent sign systems through the basepoints modulo gauge transformations are the pairs of a
  character of the periodic domains and a sign for each basepoint.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_zpow`: with a
  single basepoint, the sign of a domain from the restriction and the sign of the surface.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.kerSurfaceSignEquiv`: the systems giving the
  surface the sign $`1` are the coherent sign systems on the domains avoiding the basepoint.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_unpointed_iff`: the
  gauge transformations are the systems with trivial characters giving the surface the sign $`1`.
* {forward}`TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryUnpointedEquiv`: the
  coherent sign systems through the basepoint modulo gauge transformations are the pairs of a
  character of the periodic domains and a sign.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the splitting
  $`\pi_2(x, x) \cong \mathbb{Z} \oplus H^1(Y; \mathbb{Z})`, the factor $`\mathbb{Z}` generated by
  the class of the sphere, whose domain is the whole surface) and §3 (coherent orientation systems
  on all Whitney disks and their classification).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

namespace CoherentSigns

variable (s : H.unpointed.CoherentSigns) {x y : H.Generator} {D : Region → ℤ}

open Classical in
/-- The *restriction* of a coherent sign system through the basepoints, a coherent sign system of
the diagram with its basepoints forgotten, to the domains avoiding the basepoints. -/
noncomputable def restrict : H.unpointed.CoherentSigns →* H.CoherentSigns where
  toFun s :=
    { sign x y D := if ∀ z, D (H.basepoint z) = 0 then s.sign x y D else 1
      sign_add {x y w D E} hD hz hE hz' := by
        rw [ite_eq_left fun z => by simp [hz z, hz' z], ite_eq_left hz, ite_eq_left hz',
          s.sign_add (H.isDomainBetween_unpointed.mpr hD) isEmptyElim
            (H.isDomainBetween_unpointed.mpr hE) isEmptyElim]
      sign_eq_one {x y D} h := by
        split_ifs with hz
        · exact s.sign_eq_one fun hD => h ⟨H.isDomainBetween_unpointed.mp hD.1, hz⟩
        · rfl }
  map_one' := ext_of_forall fun x y D _ hz => by simp [hz]
  map_mul' s t := ext_of_forall fun x y D _ hz => by simp [hz]

open Classical in
/-- The sign of a domain in the restriction: that of the system on the domains avoiding the
basepoints, and $`1` otherwise. -/
theorem sign_restrict (x y : H.Generator) (D : Region → ℤ) :
    (restrict s).sign x y D = if ∀ z, D (H.basepoint z) = 0 then s.sign x y D else 1 :=
  (rfl)

/-- On a domain avoiding the basepoints, the restriction has the sign of the system. -/
theorem sign_restrict_of_forall_apply_basepoint_eq_zero
    (hz : ∀ z, D (H.basepoint z) = 0) : (restrict s).sign x y D = s.sign x y D := by
  rw [sign_restrict, ite_eq_left hz]

/-- The restriction of the gauge transformation of {lean}`g` through the basepoints is the gauge
transformation of {lean}`g` on the domains avoiding the basepoints. -/
@[simp]
theorem restrict_coboundary (g : H.Generator → ℤˣ) :
    restrict (coboundary H.unpointed g) = coboundary H g :=
  ext_of_forall fun x y D hD hz => by
    rw [sign_restrict_of_forall_apply_basepoint_eq_zero _ hz,
      sign_coboundary_of_isDomainBetween (H := H.unpointed) g
        (H.isDomainBetween_unpointed.mpr hD) isEmptyElim,
      sign_coboundary_of_isDomainBetween g hD hz]

/-- The *sign of the whole surface* at each generator, $`x \mapsto s(x, x, \Sigma)` for a coherent
sign system through the basepoints, where the whole surface $`\Sigma = 1` is a domain from every
generator to itself ({name}`isDomainBetween_one`) through every basepoint. -/
def surfaceSign : H.unpointed.CoherentSigns →* (H.Generator → ℤˣ) where
  toFun s x := s.sign x x 1
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem surfaceSign_apply (x : H.Generator) : surfaceSign s x = s.sign x x 1 :=
  (rfl)

/-- The sign of the whole surface is its value under the character. -/
theorem surfaceSign_eq_character (x : H.Generator) :
    surfaceSign s x =
      character (H := H.unpointed) x s ⟨1, H.one_mem_periodicDomains_unpointed⟩ := by
  rw [character_apply, surfaceSign_apply]

/-- The signs of the whole surface at two generators joined by a domain agree. -/
theorem surfaceSign_eq_of_isDomainBetween (hD : H.IsDomainBetween x y D) :
    surfaceSign s x = surfaceSign s y := by
  rw [surfaceSign_eq_character, surfaceSign_eq_character,
    character_eq_of_isDomainBetween s (H.isDomainBetween_unpointed.mpr hD) isEmptyElim]

/-- A gauge transformation gives the whole surface the sign $`g(x) g(x) = 1`. -/
@[simp]
theorem surfaceSign_coboundary (g : H.Generator → ℤˣ) :
    surfaceSign (coboundary H.unpointed g) = 1 :=
  funext fun x => by rw [surfaceSign_apply, sign_coboundary_self, Pi.one_apply]

/-! ### Families of domains through the basepoints -/

section Family

open Finset

variable {A : Basepoint → Region → ℤ}

variable (A) in
/-- The *signs of a family of domains* $`A(z)`, one for each basepoint $`z`, at each generator:
$`(x, z) \mapsto s(x, x, A z)` for a coherent sign system through the basepoints. The families of
interest are periodic in the diagram with its basepoints forgotten, so these are values of the
characters: the whole surface with a single basepoint, and the domains of the components of
$`\Sigma - \alpha` with several
({module -checked}`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Multipointed`). -/
def familySign : H.unpointed.CoherentSigns →* (H.Generator → Basepoint → ℤˣ) where
  toFun s x z := s.sign x x (A z)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem familySign_apply (x : H.Generator) (z : Basepoint) :
    familySign A s x z = s.sign x x (A z) :=
  (rfl)

/-- The sign of the constant family of the whole surface at any basepoint is the sign of the
surface. -/
theorem familySign_one_apply (x : H.Generator) (z : Basepoint) :
    familySign (fun _ => 1) s x z = surfaceSign s x := by
  rw [familySign_apply, surfaceSign_apply]

/-- When the domains of the family are periodic in the diagram with its basepoints forgotten,
their signs at two generators joined by a domain agree. -/
theorem familySign_eq_of_isDomainBetween (hA : ∀ z, A z ∈ H.unpointed.periodicDomains)
    (hD : H.IsDomainBetween x y D) : familySign A s x = familySign A s y :=
  funext fun z => by
    simpa using DFunLike.congr_fun (character_eq_of_isDomainBetween s
      (H.isDomainBetween_unpointed.mpr hD) isEmptyElim) ⟨A z, hA z⟩

/-- A gauge transformation gives every domain of the family the sign $`g(x) g(x) = 1`. -/
@[simp]
theorem familySign_coboundary (g : H.Generator → ℤˣ) :
    familySign A (coboundary H.unpointed g) = 1 :=
  funext fun x => funext fun _ => by
    rw [familySign_apply, sign_coboundary_self, Pi.one_apply, Pi.one_apply]

/-- When {lean}`A z` has multiplicity one at {lean}`z` and zero at the other basepoints, removing
from a domain {lean}`D` the combination $`\sum_z n_z(D) A(z)` leaves a domain with multiplicity zero
at every basepoint. -/
private theorem sub_sum_smul_apply_basepoint_eq_zero [Fintype Basepoint] [DecidableEq Basepoint]
    (hA' : ∀ z z', A z (H.basepoint z') = if z' = z then 1 else 0) (D : Region → ℤ)
    (z : Basepoint) : (D - ∑ z', D (H.basepoint z') • A z') (H.basepoint z) = 0 := by
  simp [hA']

variable [DecidableEq Basepoint] (hA : ∀ z, A z ∈ H.unpointed.periodicDomains)
  (hA' : ∀ z z', A z (H.basepoint z') = if z' = z then 1 else 0)

include hA hA'

variable [Fintype Basepoint]

/-- *Signs through the basepoints.* Let $`A(z)` be periodic domains of the diagram with its
basepoints forgotten, $`A(z)` with multiplicity one at $`z` and zero at the other basepoints. The
sign of a domain {lean}`D` from {lean}`x` to {lean}`y` is that of the domain
$`D - \sum_z n_z(D) A(z)` avoiding the basepoints in the restriction, times the product of the signs
of the $`A(z)` at {lean}`y` to the powers $`n_z(D)`. -/
theorem sign_eq_sign_restrict_mul_prod_zpow (hD : H.IsDomainBetween x y D) :
    s.sign x y D =
      (restrict s).sign x y (D - ∑ z, D (H.basepoint z) • A z) *
        ∏ z, familySign A s y z ^ D (H.basepoint z) := by
  simp only [familySign_apply]
  conv_lhs => rw [← sub_add_cancel D (∑ z, D (H.basepoint z) • A z)]
  rw [s.sign_add (H.isDomainBetween_unpointed.mpr
        (hD.sub_sum_smul_of_mem_periodicDomains_unpointed (fun z _ => hA z) _))
      isEmptyElim
      (isDomainBetween_of_mem_periodicDomains (sum_mem fun z _ => zsmul_mem (hA z) _) y)
      isEmptyElim,
    sign_sum_zsmul s y _ _ hA,
    sign_restrict_of_forall_apply_basepoint_eq_zero _ (sub_sum_smul_apply_basepoint_eq_zero hA' D)]

omit [Fintype Basepoint] in
/-- A coherent sign system through the basepoints is determined by its restriction to the domains
avoiding the basepoints and the signs of a family of periodic domains $`A(z)` of the diagram with
its basepoints forgotten, $`A(z)` with multiplicity one at $`z` and zero at the other basepoints. -/
theorem eq_of_restrict_eq_of_familySign_eq [Finite Basepoint] {s t : H.unpointed.CoherentSigns}
    (h : restrict s = restrict t) (h' : familySign A s = familySign A t) : s = t :=
  have := Fintype.ofFinite Basepoint
  ext_of_forall fun x y D hD _ => by
    replace hD := H.isDomainBetween_unpointed.mp hD
    rw [sign_eq_sign_restrict_mul_prod_zpow s hA hA' hD,
      sign_eq_sign_restrict_mul_prod_zpow t hA hA' hD, h, h']

open Classical in
/-- The *extension through the basepoints* of a coherent sign system $`s_0` on the domains avoiding
them, along periodic domains $`A(z)` of the diagram with its basepoints forgotten, $`A(z)` with
multiplicity one at $`z` and zero at the other basepoints, with the sign $`\varepsilon_z` for each
$`A(z)`: the coherent sign system through the basepoints with
$`s(x, y, D) = s_0(x, y, D - \sum_z n_z(D) A(z)) \prod_z \varepsilon_z^{n_z(D)}`. It restricts to
$`s_0` ({forward}`CoherentSigns.restrict_extendFamily`) and gives each $`A(z)` the sign
$`\varepsilon_z` ({forward}`CoherentSigns.familySign_extendFamily`). -/
noncomputable def extendFamily :
    H.CoherentSigns × (Basepoint → ℤˣ) →* H.unpointed.CoherentSigns where
  toFun p :=
    { sign x y D := if H.IsDomainBetween x y D then
        p.1.sign x y (D - ∑ z, D (H.basepoint z) • A z) * ∏ z, p.2 z ^ D (H.basepoint z) else 1
      sign_add {x y w D E} hD _ hE _ := by
        replace hD := H.isDomainBetween_unpointed.mp hD
        replace hE := H.isDomainBetween_unpointed.mp hE
        have h : D + E - ∑ z, (D + E) (H.basepoint z) • A z =
            D - ∑ z, D (H.basepoint z) • A z + (E - ∑ z, E (H.basepoint z) • A z) := by
          simp only [Pi.add_apply, add_smul, sum_add_distrib]
          abel
        rw [ite_eq_left (hD.add hE), ite_eq_left hD, ite_eq_left hE, h,
          p.1.sign_add (hD.sub_sum_smul_of_mem_periodicDomains_unpointed (fun z _ => hA z) _)
            (sub_sum_smul_apply_basepoint_eq_zero hA' D)
            (hE.sub_sum_smul_of_mem_periodicDomains_unpointed (fun z _ => hA z) _)
            (sub_sum_smul_apply_basepoint_eq_zero hA' E)]
        simp only [Pi.add_apply, zpow_add, prod_mul_distrib]
        exact mul_mul_mul_comm _ _ _ _
      sign_eq_one h := ite_eq_right fun hD => h ⟨H.isDomainBetween_unpointed.mpr hD, isEmptyElim⟩ }
  map_one' := ext_of_forall fun x y D _ _ => by simp
  map_mul' p q := ext_of_forall fun x y D hD _ => by
    simp only [sign_mul, Pi.mul_apply, ite_eq_left (H.isDomainBetween_unpointed.mp hD),
      Prod.fst_mul, Prod.snd_mul, mul_zpow, prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

/-- The sign of a domain in the extension through the basepoints of a coherent sign system $`s_0`
along the family {lean}`A` with the signs $`\varepsilon`. -/
theorem sign_extendFamily_of_isDomainBetween (p : H.CoherentSigns × (Basepoint → ℤˣ))
    (hD : H.IsDomainBetween x y D) :
    (extendFamily hA hA' p).sign x y D =
      p.1.sign x y (D - ∑ z, D (H.basepoint z) • A z) * ∏ z, p.2 z ^ D (H.basepoint z) :=
  ite_eq_left hD

/-- The extension through the basepoints along the family {lean}`A` with the signs $`\varepsilon`
gives each $`A(z)` the sign $`\varepsilon_z` at every generator. -/
@[simp]
theorem familySign_extendFamily (p : H.CoherentSigns × (Basepoint → ℤˣ)) :
    familySign A (extendFamily hA hA' p) = fun _ => p.2 := by
  refine funext fun x => funext fun z => ?_
  rw [familySign_apply, sign_extendFamily_of_isDomainBetween hA hA' p
      ((H.mem_periodicDomains_unpointed_iff x).mp (hA z))]
  simp only [hA', ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, sub_self,
    sign_zero, one_mul]
  rw [prod_eq_single z (fun _ _ h => by rw [ite_eq_right h, zpow_zero]) (by simp),
    ite_eq_left rfl, zpow_one]

/-- The extension through the basepoints of a coherent sign system restricts to it. -/
@[simp]
theorem restrict_extendFamily (p : H.CoherentSigns × (Basepoint → ℤˣ)) :
    restrict (extendFamily hA hA' p) = p.1 :=
  ext_of_forall fun x y D hD hD₀ => by
    rw [sign_restrict_of_forall_apply_basepoint_eq_zero _ hD₀,
      sign_extendFamily_of_isDomainBetween hA hA' p hD]
    simp [hD₀]

/-- *Normalized coherent sign systems.* Restriction identifies the coherent sign systems through
the basepoints giving every domain of the family {lean}`A` the sign $`1` at every generator with the
coherent sign systems on the domains avoiding the basepoints. The inverse is the extension through
the basepoints along {lean}`A` with the sign $`1` for every $`A(z)`. -/
noncomputable def kerFamilySignEquiv : (familySign (H := H) A).ker ≃* H.CoherentSigns where
  toFun s := restrict s.val
  invFun s₀ := ⟨extendFamily hA hA' (s₀, 1), by simp [MonoidHom.mem_ker, Pi.one_def]⟩
  left_inv s := Subtype.ext (eq_of_restrict_eq_of_familySign_eq hA hA'
    (restrict_extendFamily hA hA' _)
    (by simp [MonoidHom.mem_ker.mp s.property, Pi.one_def]))
  right_inv s₀ := restrict_extendFamily hA hA' _
  map_mul' s t := map_mul restrict s.val t.val

@[simp]
theorem kerFamilySignEquiv_apply (s : (familySign (H := H) A).ker) :
    kerFamilySignEquiv hA hA' s = restrict s.val :=
  (rfl)

@[simp]
theorem coe_kerFamilySignEquiv_symm_apply (s₀ : H.CoherentSigns) :
    ((kerFamilySignEquiv hA hA').symm s₀ : H.unpointed.CoherentSigns) =
      extendFamily hA hA' (s₀, 1) :=
  (rfl)

omit [Fintype Basepoint] in
/-- *Coherent sign systems through the basepoints up to gauge.* A coherent sign system through
the basepoints is a gauge transformation exactly when the characters of its restriction are
trivial and it gives every domain of the family {lean}`A` the sign $`1` at every generator. -/
theorem mem_range_coboundary_unpointed_iff_familySign [Finite Basepoint]
    {s : H.unpointed.CoherentSigns} :
    s ∈ (coboundary H.unpointed).range ↔
      (∀ x, character x (restrict s) = 1) ∧ familySign A s = 1 := by
  rw [← mem_range_coboundary_iff]
  refine ⟨?_, fun ⟨⟨g, hg⟩, h⟩ => ⟨g, eq_of_restrict_eq_of_familySign_eq hA hA' ?_ ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, (restrict_coboundary (H := H) g).symm⟩, familySign_coboundary (H := H) g⟩
  · rw [restrict_coboundary, hg]
  · rw [familySign_coboundary, h]

omit [Fintype Basepoint] in
/-- When every generator is joined to {lean}`x` by a domain, the coherent sign systems through the
basepoints whose restriction has trivial character at {lean}`x` and which give every domain of the
family {lean}`A` the sign $`1` at {lean}`x` are the gauge transformations. -/
private theorem ker_prod_eq_range_coboundary_unpointed [Finite Basepoint] (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    (((character x).comp restrict).prod ((Pi.evalMonoidHom _ x).comp (familySign A))).ker =
      (coboundary H.unpointed).range := by
  have := Fintype.ofFinite Basepoint
  ext s
  simp only [MonoidHom.mem_ker, mem_range_coboundary_unpointed_iff_familySign hA hA',
    MonoidHom.prod_apply, Prod.mk_eq_one, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun y => ?_, funext fun y => ?_⟩, fun ⟨h₁, h₂⟩ =>
    ⟨h₁ x, congr_fun h₂ x⟩⟩
  · obtain ⟨D, hD⟩ := hx y
    -- Remove the copies of the domains of the family.
    rw [← character_eq_of_isDomainBetween _
      (hD.sub_sum_smul_of_mem_periodicDomains_unpointed (fun z _ => hA z) _)
      (sub_sum_smul_apply_basepoint_eq_zero hA' D), h₁]
  · obtain ⟨D, hD⟩ := hx y
    rw [← familySign_eq_of_isDomainBetween s hA hD, h₂, Pi.one_apply]

/-- *Classification of coherent sign systems through the basepoints.* Let $`A(z)` be periodic
domains of the diagram with its basepoints forgotten, $`A(z)` with multiplicity one at $`z` and zero
at the other basepoints. When every generator is joined to {lean}`x` by a domain, the character at
{lean}`x` of the restriction and the signs of the $`A(z)` at {lean}`x` identify the coherent sign
systems through the basepoints modulo gauge transformations with the pairs of a character of the
periodic domains with values in $`\mathbb{Z}^x` and a sign for each basepoint. -/
noncomputable def quotientRangeCoboundaryFamilySignEquiv (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    H.unpointed.CoherentSigns ⧸ (coboundary H.unpointed).range ≃*
      AddChar H.periodicDomains ℤˣ × (Basepoint → ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq
    (ker_prod_eq_range_coboundary_unpointed hA hA' x hx).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun p =>
      ⟨extendFamily hA hA' (ofCharacter (Classical.arbitrary _) p.1, p.2), by simp⟩)

@[simp]
theorem quotientRangeCoboundaryFamilySignEquiv_mk (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (s : H.unpointed.CoherentSigns) :
    quotientRangeCoboundaryFamilySignEquiv hA hA' x hx (QuotientGroup.mk s) =
      (character x (restrict s), familySign A s x) := by
  rw [quotientRangeCoboundaryFamilySignEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact (TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ s).trans (by simp)

/-- The inverse of the classification sends a character $`\psi` and signs $`\varepsilon` to the
class of the extension through the basepoints of the coherent sign system
{forward_lean}`ofCharacter r ψ`, for any reference domains {lean}`r`, along the family {lean}`A`
with the signs $`\varepsilon`. -/
theorem quotientRangeCoboundaryFamilySignEquiv_symm_apply (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (r : H.ReferenceDomains)
    (p : AddChar H.periodicDomains ℤˣ × (Basepoint → ℤˣ)) :
    (quotientRangeCoboundaryFamilySignEquiv hA hA' x hx).symm p =
      QuotientGroup.mk (extendFamily hA hA' (ofCharacter r p.1, p.2)) := by
  rw [MulEquiv.symm_apply_eq, quotientRangeCoboundaryFamilySignEquiv_mk]
  simp

end Family


section SingleBasepoint

variable [Subsingleton Basepoint]

/-- In a diagram with a single basepoint, the whole surface has multiplicity one at the basepoint,
so the constant family $`\_ \mapsto \Sigma` satisfies the hypotheses of the results above. -/
private theorem one_apply_basepoint (z z' : Basepoint) :
    (1 : Region → ℤ) (H.basepoint z') = if z' = z then 1 else 0 := by
  simp [Subsingleton.elim z' z]

variable (z : Basepoint)

/-- *Signs through the basepoint.* In a diagram with a single basepoint {lean}`z`, the sign of a
domain {lean}`D` from {lean}`x` to {lean}`y` is that of the domain $`D - n_z(D) \Sigma` avoiding
{lean}`z` in the restriction, times the sign of the whole surface at {lean}`y` to the power
$`n_z(D)`. -/
theorem sign_eq_sign_restrict_mul_zpow (hD : H.IsDomainBetween x y D) :
    s.sign x y D = (restrict s).sign x y (D - D (H.basepoint z) • 1) *
      surfaceSign s y ^ D (H.basepoint z) := by
  let := Fintype.ofSubsingleton z
  simpa only [Fintype.sum_subsingleton _ z, Fintype.prod_subsingleton _ z, familySign_apply,
    surfaceSign_apply] using sign_eq_sign_restrict_mul_prod_zpow (A := fun _ => 1) s
      (fun _ => H.one_mem_periodicDomains_unpointed) one_apply_basepoint hD

omit z in
/-- In a diagram with at most one basepoint, a coherent sign system through the basepoint is
determined by its restriction to the domains avoiding the basepoint and the signs of the whole
surface. -/
theorem eq_of_restrict_eq_of_surfaceSign_eq {s t : H.unpointed.CoherentSigns}
    (h : restrict s = restrict t) (h' : surfaceSign s = surfaceSign t) : s = t :=
  eq_of_restrict_eq_of_familySign_eq (A := fun _ => 1)
    (fun _ => H.one_mem_periodicDomains_unpointed) one_apply_basepoint h
    (funext fun x => funext fun _ => congr_fun h' x)

/-- The *extension through the basepoint* {lean}`z` of a coherent sign system $`s_0` on the domains
avoiding {lean}`z`, with the sign $`\varepsilon` for the whole surface: the coherent sign system
through the basepoint with $`s(x, y, D) = s_0(x, y, D - n_z(D) \Sigma) \varepsilon^{n_z(D)}`, the
extension {name}`CoherentSigns.extendFamily` along the whole surface. It restricts to $`s_0`
({forward}`CoherentSigns.restrict_extend`) and gives the surface the sign $`\varepsilon`
({forward}`CoherentSigns.surfaceSign_extend`). -/
noncomputable def extend : H.CoherentSigns × ℤˣ →* H.unpointed.CoherentSigns :=
  letI := Fintype.ofSubsingleton z
  (extendFamily (A := fun _ => 1) (fun _ => H.one_mem_periodicDomains_unpointed)
    one_apply_basepoint).comp ((MonoidHom.id _).prodMap (Pi.constMonoidHom Basepoint ℤˣ))

/-- The extension through the basepoint {lean}`z` with the sign $`\varepsilon` for the surface is
the extension along the whole surface with the sign $`\varepsilon` for every basepoint; this unfolds
the definition. -/
private theorem extend_apply (p : H.CoherentSigns × ℤˣ) :
    letI := Fintype.ofSubsingleton z
    extend z p = extendFamily (A := fun _ => 1) (fun _ => H.one_mem_periodicDomains_unpointed)
      one_apply_basepoint (p.1, fun _ => p.2) :=
  rfl

/-- The sign of a domain in the extension through the basepoint {lean}`z` of a coherent sign system
$`s_0` with the sign $`\varepsilon` for the surface. -/
theorem sign_extend_of_isDomainBetween (p : H.CoherentSigns × ℤˣ) (hD : H.IsDomainBetween x y D) :
    (extend z p).sign x y D =
      p.1.sign x y (D - D (H.basepoint z) • 1) * p.2 ^ D (H.basepoint z) := by
  let := Fintype.ofSubsingleton z
  rw [extend_apply, sign_extendFamily_of_isDomainBetween _ _ _ hD, Fintype.sum_subsingleton _ z,
    Fintype.prod_subsingleton _ z]

/-- The extension through the basepoint {lean}`z` with the sign $`\varepsilon` for the surface gives
the whole surface the sign $`\varepsilon` at every generator. -/
@[simp]
theorem sign_extend_self_one (p : H.CoherentSigns × ℤˣ) (x : H.Generator) :
    (extend z p).sign x x 1 = p.2 := by
  rw [sign_extend_of_isDomainBetween z p (isDomainBetween_one x)]
  simp

/-- The extension through the basepoint of a coherent sign system restricts to it. -/
@[simp]
theorem restrict_extend (p : H.CoherentSigns × ℤˣ) : restrict (extend z p) = p.1 := by
  let := Fintype.ofSubsingleton z
  rw [extend_apply, restrict_extendFamily]

/-- The extension through the basepoint with the sign $`\varepsilon` for the surface gives the
surface the sign $`\varepsilon` at every generator. -/
@[simp]
theorem surfaceSign_extend (p : H.CoherentSigns × ℤˣ) :
    surfaceSign (extend z p) = fun _ => p.2 :=
  funext fun x => by rw [surfaceSign_apply, sign_extend_self_one]

/-- *Normalized coherent sign systems.* In a diagram with a single basepoint {lean}`z`, restriction
identifies the coherent sign systems through the basepoint giving the whole surface the sign $`1`
at every generator with the coherent sign systems on the domains avoiding the basepoint. The
inverse is the extension through {lean}`z` with the sign $`1` for the surface. -/
noncomputable def kerSurfaceSignEquiv : (surfaceSign (H := H)).ker ≃* H.CoherentSigns where
  toFun s := restrict s.val
  invFun s₀ := ⟨extend z (s₀, 1), by simp [MonoidHom.mem_ker, Pi.one_def]⟩
  left_inv s := Subtype.ext (eq_of_restrict_eq_of_surfaceSign_eq (restrict_extend z _)
    (by rw [surfaceSign_extend, MonoidHom.mem_ker.mp s.property, Pi.one_def]))
  right_inv s₀ := restrict_extend z _
  map_mul' s t := map_mul restrict s.val t.val

@[simp]
theorem kerSurfaceSignEquiv_apply (s : (surfaceSign (H := H)).ker) :
    kerSurfaceSignEquiv z s = restrict s.val :=
  (rfl)

@[simp]
theorem coe_kerSurfaceSignEquiv_symm_apply (s₀ : H.CoherentSigns) :
    ((kerSurfaceSignEquiv z).symm s₀ : H.unpointed.CoherentSigns) = extend z (s₀, 1) :=
  (rfl)

/-- *Coherent sign systems through the basepoint up to gauge.* In a diagram with at most one
basepoint, a coherent sign system through the basepoint is a gauge transformation exactly when the
characters of its restriction are trivial and it gives the whole surface the sign $`1` at every
generator. -/
theorem mem_range_coboundary_unpointed_iff {s : H.unpointed.CoherentSigns} :
    s ∈ (coboundary H.unpointed).range ↔
      (∀ x, character x (restrict s) = 1) ∧ surfaceSign s = 1 := by
  have h := mem_range_coboundary_unpointed_iff_familySign (A := fun _ => 1) (s := s)
    (fun _ => H.one_mem_periodicDomains_unpointed) one_apply_basepoint
  refine ⟨fun hs => ⟨(h.mp hs).1, ?_⟩, fun ⟨h₁, h₂⟩ =>
    h.mpr ⟨h₁, funext fun x => funext fun _ => congr_fun h₂ x⟩⟩
  -- Without a basepoint the family is empty, so the sign of the surface is read off directly.
  obtain ⟨g, rfl⟩ := hs
  exact surfaceSign_coboundary g

/-- *Classification of coherent sign systems through the basepoint.* In a diagram with a single
basepoint {lean}`z` in which every generator is joined to {lean}`x` by a domain, the character at
{lean}`x` of the restriction and the sign of the whole surface identify the coherent sign systems
through the basepoint modulo gauge transformations with the pairs of a character of the periodic
domains with values in $`\mathbb{Z}^x` and a sign. -/
noncomputable def quotientRangeCoboundaryUnpointedEquiv (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    H.unpointed.CoherentSigns ⧸ (coboundary H.unpointed).range ≃*
      AddChar H.periodicDomains ℤˣ × ℤˣ :=
  letI := Fintype.ofSubsingleton z
  letI := uniqueOfSubsingleton z
  (quotientRangeCoboundaryFamilySignEquiv (A := fun _ => 1)
    (fun _ => H.one_mem_periodicDomains_unpointed) one_apply_basepoint x hx).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.piUnique fun _ => ℤˣ))

@[simp]
theorem quotientRangeCoboundaryUnpointedEquiv_mk (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (s : H.unpointed.CoherentSigns) :
    quotientRangeCoboundaryUnpointedEquiv z x hx (QuotientGroup.mk s) =
      (character x (restrict s), surfaceSign s x) := by
  rw [quotientRangeCoboundaryUnpointedEquiv, MulEquiv.trans_apply,
    quotientRangeCoboundaryFamilySignEquiv_mk]
  simp [MulEquiv.prodCongr]

/-- The inverse of the classification sends a character $`\psi` and a sign $`\varepsilon` to the
class of the extension through the basepoint of the coherent sign system
{forward_lean}`ofCharacter r ψ`, for any reference domains {lean}`r`, with the sign $`\varepsilon`
for the surface. -/
theorem quotientRangeCoboundaryUnpointedEquiv_symm_apply (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (r : H.ReferenceDomains)
    (p : AddChar H.periodicDomains ℤˣ × ℤˣ) :
    (quotientRangeCoboundaryUnpointedEquiv z x hx).symm p =
      QuotientGroup.mk (extend z (ofCharacter r p.1, p.2)) := by
  rw [MulEquiv.symm_apply_eq, quotientRangeCoboundaryUnpointedEquiv_mk]
  simp

end SingleBasepoint

end CoherentSigns

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The hat differential counts only domains avoiding the basepoints, so changing the signs
{lean}`ε` of the counted domains by a coherent sign system through the basepoints changes the signed
hat coefficients as its restriction does. -/
theorem signedHatCoefficient_mul_sign_restrict
    (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ) (χ : Region → ℤ)
    (s : H.unpointed.CoherentSigns) (x y : H.Generator) :
    H.signedHatCoefficient (ε * (CoherentSigns.restrict s).sign) χ x y =
      H.signedHatCoefficient (ε * s.sign) χ x y := by
  simp only [signedHatCoefficient_def]
  exact finsum_congr fun D => by
    simp only [Pi.mul_apply,
      CoherentSigns.sign_restrict_of_forall_apply_basepoint_eq_zero s
        (mem_hatDomains_iff.mp D.property).2.1]

end HeegaardRegionSystem

end TauCeti
