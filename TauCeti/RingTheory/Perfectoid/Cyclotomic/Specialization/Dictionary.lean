/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.PreTilt.Residue
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The specialization dictionary of $`A_{\mathrm{inf}}`

The comparison theorems of integral $`p`-adic Hodge theory specialize $`A_{\mathrm{inf}}`-cohomology
along a fixed collection of coefficient maps out of $`A_{\mathrm{inf}} = W(O_C^\flat)`: Fontaine's
map $`\theta : A_{\mathrm{inf}} \to O_C`, its Frobenius twist
$`\theta' = \theta \circ \varphi^{-1}`, the Witt residue specialization
$`w : A_{\mathrm{inf}} \to W(k)` to the crystalline coefficients of the special fibre, and the
period maps $`A_{\mathrm{inf}} \to A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+`. These are normalized by
the cyclotomic elements $`\mu = [\varepsilon] - 1` and
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j`, with $`\xi' = \varphi(\xi)`.

A {forward}`TauCeti.SpecializationDictionary` with parameters $`A`, $`O`, $`W`, $`\mathit{Acrys}`
and $`\mathit{BdRPlus}` bundles these maps and elements for an abstract ring $`A` with a Frobenius
automorphism $`\varphi`. The predicate {forward}`TauCeti.SpecializationDictionary.IsNormalized` of a
dictionary $`d` at $`p` records the equations relating them:

* $`\theta' = \theta \circ \varphi^{-1}`, and the arrow $`A \to B_{\mathrm{dR}}^+` factors through
  $`A_{\mathrm{cris}}`;
* $`\ker \theta = (\xi)`;
* $`w(\xi) = p`, $`w(\mu) = 0`, and $`w \circ \varphi = F \circ w` for the Frobenius $`F` of $`W`;
* $`\mu = \xi \cdot \varphi^{-1}(\mu)`, the meaning of $`\xi = \mu / \varphi^{-1}(\mu)` without
  division.

From these follow $`\theta(\xi) = \theta(\mu) = 0`, $`\ker \theta' = (\xi')`, $`\theta'(\xi') = 0`
and $`w(\xi') = p`. The two maps $`\theta` and $`w` are told apart by $`\xi`: $`\theta(\xi) = 0`
while $`w(\xi) = p`.

The standard dictionary {forward}`TauCeti.SpecializationDictionary.standard` of a local
$`p`-adically complete ring $`O` and $`\varepsilon \in O^\flat` takes $`A = W(O^\flat)` with its
Witt vector Frobenius, Fontaine's map {name}`WittVector.fontaineTheta`, the shifted map
{name}`TauCeti.WittVector.fontaineThetaShifted` for $`O`, $`p` and shift $`1`, the Witt residue
specialization {name}`WittVector.map` of {name}`PreTilt.residue` for $`O` and $`p` with the
Frobenius of $`W(k)`, the canonical map
$`A_{\mathrm{inf}} \to A_{\mathrm{inf}}[1/p] \to \operatorname{BDeRhamPlus}(O, p)`, and the periods
$`\operatorname{cyclotomicXi}(p, \varepsilon)` and $`\operatorname{cyclotomicMu}(p, \varepsilon)`.
The ring $`A_{\mathrm{cris}}` and its two maps are parameters. When $`O` is a local domain that is a
ring of integral elements of a perfectoid Tate ring, for instance $`O = O_C`, the system
$`\varepsilon` is primitive ({name}`PreTilt.IsPrimitiveRootSystem`), and
$`A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+` restricts on $`A_{\mathrm{inf}}` to the canonical map,
the standard dictionary is normalized
({forward}`TauCeti.SpecializationDictionary.standard_isNormalized`).

## Main definitions

* {forward}`TauCeti.SpecializationDictionary`: the coefficient maps and periods.
* {forward}`TauCeti.SpecializationDictionary.xiTilde`: $`\xi' = \varphi(\xi)`.
* {forward}`TauCeti.SpecializationDictionary.IsNormalized`: the normalization equations.
* {forward}`TauCeti.SpecializationDictionary.standard`: the dictionary of
  $`A_{\mathrm{inf}} = W(O^\flat)`.

## Main results

* {forward}`TauCeti.SpecializationDictionary.IsNormalized.theta_xi`,
  {forward}`TauCeti.SpecializationDictionary.IsNormalized.theta_mu`,
  {forward}`TauCeti.SpecializationDictionary.IsNormalized.ker_thetaTilde`,
  {forward}`TauCeti.SpecializationDictionary.IsNormalized.thetaTilde_xiTilde`,
  {forward}`TauCeti.SpecializationDictionary.IsNormalized.witt_xiTilde`: the derived normalizations.
* {forward}`TauCeti.SpecializationDictionary.standard_isNormalized`: the standard dictionary is
  normalized.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, §1.2, §3.1, Lemma 3.12,
  Example 3.16, Definition 3.22 and §4.3.
-/

public section

open Ideal

namespace TauCeti

/-- The coefficient maps along which $`A_{\mathrm{inf}}`-cohomology is specialized, with the
cyclotomic periods normalizing them. For $`A = A_{\mathrm{inf}}` these are a Frobenius automorphism
{forward (full := TauCeti.SpecializationDictionary.phi)}`phi` of {lean}`A`, Fontaine's map
{forward (full := TauCeti.SpecializationDictionary.theta)}`theta`, from $`A` to $`O` and its twist
{forward (full := TauCeti.SpecializationDictionary.thetaTilde)}`thetaTilde`, the Witt residue
specialization {forward (full := TauCeti.SpecializationDictionary.witt)}`witt`, from $`A` to $`W`
with the Frobenius {forward (full := TauCeti.SpecializationDictionary.phiW)}`phiW` of {lean}`W`, the
period maps $`A \to A_{\mathrm{cris}}`, $`A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+` and
$`A \to B_{\mathrm{dR}}^+`, and the periods
{forward (full := TauCeti.SpecializationDictionary.xi)}`xi` and
{forward (full := TauCeti.SpecializationDictionary.mu)}`mu`. Their relations are recorded by
{forward}`SpecializationDictionary.IsNormalized`. -/
@[ext]
structure SpecializationDictionary (A O W Acrys BdRPlus : Type*) [CommRing A] [CommRing O]
    [CommRing W] [CommRing Acrys] [CommRing BdRPlus] where
  /-- The Frobenius automorphism $`\varphi` of {lean}`A`. -/
  phi : A ≃+* A
  /-- Fontaine's map $`\theta : A \to O`. -/
  theta : A →+* O
  /-- The Frobenius-twisted Fontaine map $`\theta' : A \to O`. -/
  thetaTilde : A →+* O
  /-- The Witt residue specialization $`w : A \to W`. -/
  witt : A →+* W
  /-- The Frobenius $`F` of {lean}`W`. -/
  phiW : W →+* W
  /-- The map $`A \to A_{\mathrm{cris}}`. -/
  toAcrys : A →+* Acrys
  /-- The map $`A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+`. -/
  acrysToBdRPlus : Acrys →+* BdRPlus
  /-- The map $`A \to B_{\mathrm{dR}}^+`. -/
  toBdRPlus : A →+* BdRPlus
  /-- The period $`\xi`. -/
  xi : A
  /-- The period $`\mu`. -/
  mu : A

namespace SpecializationDictionary

variable {A O W Acrys BdRPlus : Type*} [CommRing A] [CommRing O] [CommRing W] [CommRing Acrys]
  [CommRing BdRPlus] (d : SpecializationDictionary A O W Acrys BdRPlus)

/-- The Frobenius twist $`\xi' = \varphi(\xi)` of the period $`\xi`. -/
def xiTilde : A := d.phi d.xi

theorem xiTilde_def : d.xiTilde = d.phi d.xi := (rfl)

@[simp]
theorem phi_xi : d.phi d.xi = d.xiTilde := (rfl)

@[simp]
theorem phi_symm_xiTilde : d.phi.symm d.xiTilde = d.xi :=
  d.phi.symm_apply_apply d.xi

/-- A specialization dictionary is _normalized_ at the prime {lean}`p` when its maps and periods
satisfy the equations of integral {lean}`p`-adic Hodge theory:
$`\theta' = \theta \circ \varphi^{-1}`, the arrow $`A \to B_{\mathrm{dR}}^+` factors through
$`A_{\mathrm{cris}}`, $`\ker \theta = (\xi)`, $`w(\xi) = p`, $`w(\mu) = 0`,
$`w \circ \varphi = F \circ w` and $`\mu = \xi \cdot \varphi^{-1}(\mu)`. The equations
$`\theta(\xi) = 0` and $`\ker \theta' = (\xi')` follow ({forward}`IsNormalized.theta_xi`,
{forward}`IsNormalized.ker_thetaTilde`). -/
structure IsNormalized (p : ℕ) : Prop where
  /-- $`\theta' = \theta \circ \varphi^{-1}`. -/
  thetaTilde_apply (x : A) : d.thetaTilde x = d.theta (d.phi.symm x)
  /-- The map $`A \to B_{\mathrm{dR}}^+` is the composite
  $`A \to A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+`. -/
  acrysToBdRPlus_toAcrys (x : A) : d.acrysToBdRPlus (d.toAcrys x) = d.toBdRPlus x
  /-- The kernel of $`\theta` is generated by $`\xi`. -/
  ker_theta : RingHom.ker d.theta = span {d.xi}
  /-- $`w(\xi) = p`. -/
  witt_xi : d.witt d.xi = p
  /-- $`w(\mu) = 0`. -/
  witt_mu : d.witt d.mu = 0
  /-- Residue reduction intertwines the two Frobenii: $`w \circ \varphi = F \circ w`. -/
  witt_phi (x : A) : d.witt (d.phi x) = d.phiW (d.witt x)
  /-- $`\mu = \xi \cdot \varphi^{-1}(\mu)`. -/
  mu_eq_xi_mul : d.mu = d.xi * d.phi.symm d.mu

namespace IsNormalized

variable {d} {p : ℕ} (h : d.IsNormalized p)
include h

/-- $`\theta(\xi) = 0`. -/
theorem theta_xi : d.theta d.xi = 0 :=
  RingHom.mem_ker.mp (h.ker_theta ▸ mem_span_singleton_self d.xi)

/-- $`\theta(\mu) = 0`, since $`\xi` divides $`\mu`. -/
theorem theta_mu : d.theta d.mu = 0 := by
  rw [h.mu_eq_xi_mul, map_mul, h.theta_xi, zero_mul]

/-- The kernel of $`\theta' = \theta \circ \varphi^{-1}` is generated by $`\xi' = \varphi(\xi)`. -/
theorem ker_thetaTilde : RingHom.ker d.thetaTilde = span {d.xiTilde} := by
  ext x
  rw [RingHom.mem_ker, h.thetaTilde_apply, ← RingHom.mem_ker, h.ker_theta,
    mem_span_singleton, mem_span_singleton, ← map_dvd_iff d.phi, phi_xi,
    RingEquiv.apply_symm_apply]

/-- $`\theta'(\xi') = 0`. -/
theorem thetaTilde_xiTilde : d.thetaTilde d.xiTilde = 0 := by
  rw [h.thetaTilde_apply, phi_symm_xiTilde, h.theta_xi]

/-- $`w(\xi') = p`. -/
theorem witt_xiTilde : d.witt d.xiTilde = p := by
  rw [← phi_xi, h.witt_phi, h.witt_xi, map_natCast]

end IsNormalized

section Standard

open _root_.WittVector

variable (O : Type*) [CommRing O] [IsLocalRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- The standard specialization dictionary of $`A_{\mathrm{inf}} = W(O^\flat)` for a local
{lean}`p`-adically complete ring {lean}`O` with residue field $`k` and $`\varepsilon \in O^\flat`:
the Witt vector Frobenius of $`W(O^\flat)`, Fontaine's map $`\theta`, its twist
$`\theta \circ \varphi^{-1}`, the Witt residue specialization $`W(O^\flat) \to W(k)` with the
Frobenius of $`W(k)`, the canonical map $`W(O^\flat) \to W(O^\flat)[1/p] \to B_{\mathrm{dR}}^+`, and
the cyclotomic periods $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` and $`\mu = [\varepsilon] - 1`.
The ring {lean}`Acrys` and the maps {lean}`toAcrys`, from $`W(O^\flat)` to {lean}`Acrys` and
$`\mathit{acrysToBdRPlus} : \mathit{Acrys} \to B_{\mathrm{dR}}^+` are parameters. -/
noncomputable def standard (Acrys : Type*) [CommRing Acrys]
    (toAcrys : WittVector p (PreTilt O p) →+* Acrys) (acrysToBdRPlus : Acrys →+* BDeRhamPlus O p)
    (ε : PreTilt O p) :
    SpecializationDictionary (WittVector p (PreTilt O p)) O
      (WittVector p (IsLocalRing.ResidueField O)) Acrys (BDeRhamPlus O p) where
  phi := frobeniusEquiv p (PreTilt O p)
  theta := fontaineTheta O p
  thetaTilde := TauCeti.WittVector.fontaineThetaShifted O p 1
  witt := map (PreTilt.residue O p)
  phiW := frobenius
  toAcrys := toAcrys
  acrysToBdRPlus := acrysToBdRPlus
  toBdRPlus := toBDeRhamPlus O p
  xi := TauCeti.WittVector.cyclotomicXi p ε
  mu := TauCeti.WittVector.cyclotomicMu p ε

variable {O p} {Acrys : Type*} [CommRing Acrys] (toAcrys : WittVector p (PreTilt O p) →+* Acrys)
  (acrysToBdRPlus : Acrys →+* BDeRhamPlus O p) (ε : PreTilt O p)

/-- The Frobenius of the standard dictionary is the Witt vector Frobenius of $`W(O^\flat)`. -/
@[simp]
theorem standard_phi :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).phi = frobeniusEquiv p (PreTilt O p) := (rfl)

/-- The map $`\theta` of the standard dictionary is Fontaine's map. -/
@[simp]
theorem standard_theta :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).theta = fontaineTheta O p := (rfl)

/-- The map $`\theta'` of the standard dictionary is the Frobenius-shifted Fontaine map. -/
@[simp]
theorem standard_thetaTilde :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).thetaTilde =
      TauCeti.WittVector.fontaineThetaShifted O p 1 := (rfl)

/-- The map $`w` of the standard dictionary is the Witt residue specialization. -/
@[simp]
theorem standard_witt :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).witt =
      _root_.WittVector.map (PreTilt.residue O p) := (rfl)

/-- The Frobenius $`F` of the standard dictionary is the Witt vector Frobenius of $`W(k)`. -/
@[simp]
theorem standard_phiW :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).phiW = _root_.WittVector.frobenius := (rfl)

@[simp]
theorem standard_toAcrys :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).toAcrys = toAcrys := (rfl)

@[simp]
theorem standard_acrysToBdRPlus :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).acrysToBdRPlus = acrysToBdRPlus := (rfl)

/-- The map $`A_{\mathrm{inf}} \to B_{\mathrm{dR}}^+` of the standard dictionary is the canonical
map $`W(O^\flat) \to W(O^\flat)[1/p] \to B_{\mathrm{dR}}^+` into the completion. -/
@[simp]
theorem standard_toBdRPlus :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).toBdRPlus = toBDeRhamPlus O p := (rfl)

/-- The period $`\xi` of the standard dictionary is the cyclotomic period
{lean}`TauCeti.WittVector.cyclotomicXi p ε` $`= \sum_{j < p} [\varepsilon^{1/p}]^j`. -/
@[simp]
theorem standard_xi :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).xi = TauCeti.WittVector.cyclotomicXi p ε :=
  (rfl)

/-- The period $`\mu` of the standard dictionary is the cyclotomic period
{lean}`TauCeti.WittVector.cyclotomicMu p ε` $`= [\varepsilon] - 1`. -/
@[simp]
theorem standard_mu :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).mu = TauCeti.WittVector.cyclotomicMu p ε :=
  (rfl)

/-- The period $`\xi'` of the standard dictionary is the cyclotomic period
{lean}`TauCeti.WittVector.cyclotomicXiTilde p ε` $`= \sum_{j < p} [\varepsilon]^j`. -/
@[simp]
theorem standard_xiTilde :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).xiTilde =
      TauCeti.WittVector.cyclotomicXiTilde p ε := by
  rw [xiTilde_def, standard_phi, standard_xi, _root_.WittVector.frobeniusEquiv_apply,
    TauCeti.WittVector.frobenius_cyclotomicXi]

end Standard

section Normalized

open _root_.WittVector TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

/-- *The standard dictionary is normalized.* Let {lean}`O` be a local domain which is a ring of
integral elements of a complete perfectoid Tate ring, for instance the ring of integers $`O_C` of a
complete algebraically closed extension $`C` of $`\mathbb{Q}_p`, and let $`\varepsilon \in O^\flat`
be a primitive root system. If $`A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+` restricts on
$`A_{\mathrm{inf}} = W(O^\flat)` to the canonical map, then the standard dictionary is normalized
(Bhatt–Morrow–Scholze, Example 3.16 and Proposition 3.17). -/
theorem standard_isNormalized {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] {O : Subring R} [IsDomain O] [IsLocalRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (span {(p : O)}) O] (hO : IsRingOfIntegralElements O) {Acrys : Type*}
    [CommRing Acrys] {toAcrys : WittVector p (PreTilt O p) →+* Acrys}
    {acrysToBdRPlus : Acrys →+* BDeRhamPlus O p}
    (hcomp : acrysToBdRPlus.comp toAcrys = toBDeRhamPlus O p)
    {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem) :
    (standard O p Acrys toAcrys acrysToBdRPlus ε).IsNormalized p where
  thetaTilde_apply x := TauCeti.WittVector.fontaineThetaShifted_one_apply x
  acrysToBdRPlus_toAcrys x := RingHom.congr_fun hcomp x
  ker_theta := hO.ker_fontaineTheta_eq_span_cyclotomicXi
    (hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.geom_sum_eq_zero (Fact.out : p.Prime).one_lt)
  witt_xi := TauCeti.WittVector.map_residue_cyclotomicXi_eq_natCast hε.untilt_eq_one
  witt_mu := TauCeti.WittVector.map_residue_cyclotomicMu_eq_zero hε.untilt_eq_one
  witt_phi x := map_frobenius _ x
  mu_eq_xi_mul := TauCeti.WittVector.cyclotomicMu_eq_cyclotomicXi_mul p ε

end Normalized

end SpecializationDictionary

end TauCeti
