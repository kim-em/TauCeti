/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on tilts and on Fontaine's map

Let a monoid $`G` act on a commutative ring $`A` by ring endomorphisms, and let $`p` be a prime that
is not a unit of $`A`. By functoriality of the tilt ({name}`PreTilt.map`), $`G` acts on the tilt
$`A^\flat = \operatorname{PreTilt}(A, p)` by ring endomorphisms, $`g` acting by {name}`PreTilt.map`
of $`p` and $`g`, that is on every coordinate of a compatible system of $`p`-th roots in $`A / p`.
Then $`G` acts on the Witt vectors $`W(A^\flat)` ({name}`WittVector.mulSemiringAction`), and when
$`G` is a group and $`A^\flat` a domain (for instance when $`A` is a $`p`-adically complete domain),
on the fraction field $`\operatorname{Frac}(A^\flat)` and on $`W(\operatorname{Frac}(A^\flat))`,
compatibly with $`W(A^\flat) \to W(\operatorname{Frac}(A^\flat))`. In the main example the absolute
Galois group $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` of $`\mathbb{Q}_p`
acts on the valuation ring $`A = O_C` of $`C = \mathbb{C}_p`, and these are its actions on
$`O_C^\flat`, on $`C^\flat = \operatorname{Frac}(O_C^\flat)`, on $`A_{\mathrm{inf}} = W(O_C^\flat)`
and on $`W(C^\flat)`.

By naturality, when $`A` is $`p`-adically complete the sharp map $`x \mapsto x^\sharp` and
Fontaine's map $`\theta : W(A^\flat) \to A` are $`G`-equivariant. As for any action on a perfect
ring, the action commutes with the inverse of the Frobenius of $`A^\flat`
({name (scope := "TauCeti.RingTheory.Perfect.Action")}`MulSemiringAction.frobeniusEquiv_symm_smul`).

## Main definitions

* {forward}`PreTilt.mapMonoidHom`: $`g \mapsto` {name}`PreTilt.map` of $`p` and $`g`, a monoid
  homomorphism from $`G` to the ring endomorphisms of $`A^\flat`.
* {forward}`PreTilt.instMulSemiringAction`: the action of $`G` on $`A^\flat`.
* {forward}`PreTilt.instMulSemiringActionFractionRing`: for a group $`G` and a domain $`A^\flat`,
  the action of $`G` on $`\operatorname{Frac}(A^\flat)`.

## Main results

* {forward}`PreTilt.coeff_smul`: $`G` acts on the coordinates of $`A^\flat` through the reduction
  modulo $`p` of its action on $`A`.
* {forward}`PreTilt.map_smul_of_map_smul`: an equivariant ring homomorphism $`f` induces an
  equivariant map of tilts.
* {forward}`PreTilt.untilt_smul`: the sharp map is equivariant,
  $`(g \cdot x)^\sharp = g \cdot x^\sharp`.
* {forward}`WittVector.fontaineTheta_smul`: Fontaine's map is equivariant,
  $`\theta (g \cdot w) = g \cdot \theta w`.
* {forward}`WittVector.map_algebraMap_fractionRing_smul`: the inclusion
  $`W(A^\flat) \to W(\operatorname{Frac}(A^\flat))` is equivariant (that
  $`A^\flat \to \operatorname{Frac}(A^\flat)` is equivariant is Mathlib's
  {name}`algebraMap.coe_smul'`).

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, §3.
* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).
-/

public section

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {G A : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [Fact ¬IsUnit (p : A)]

variable (p G A) in
/-- A monoid acting on {lean}`A` by ring endomorphisms maps to the ring endomorphisms of the tilt
$`A^\flat = \operatorname{PreTilt}(A, p)`: $`g` goes to the map of tilts {name}`PreTilt.map` of $`p`
and $`g` induced by $`g`. -/
noncomputable def mapMonoidHom : G →* (PreTilt A p →+* PreTilt A p) where
  toFun g := map p (MulSemiringAction.toRingHom G A g)
  map_one' := by
    rw [RingHom.one_def, ← map_id]
    exact congrArg (map p) (RingHom.ext (one_smul G))
  map_mul' g h := by
    rw [RingHom.mul_def, ← map_comp]
    exact congrArg (map p) (RingHom.ext (mul_smul g h))

@[simp]
theorem mapMonoidHom_apply (g : G) :
    mapMonoidHom p G A g = map p (MulSemiringAction.toRingHom G A g) :=
  (rfl)

/-- A monoid acting on {lean}`A` by ring endomorphisms acts on the tilt
$`A^\flat = \operatorname{PreTilt}(A, p)` by ring endomorphisms: $`g` acts by the map of tilts
{name}`PreTilt.map` of $`p` and $`g` induced by $`g`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (PreTilt A p) :=
  MulSemiringAction.compHom (PreTilt A p) (mapMonoidHom p G A)

theorem smul_def (g : G) (x : PreTilt A p) :
    g • x = map p (MulSemiringAction.toRingHom G A g) x :=
  (rfl)

/-- The ring endomorphism of $`A^\flat` by which {lean}`g` acts is the map of tilts induced by
{lean}`g`.
-/
theorem toRingHom_eq_map (g : G) :
    MulSemiringAction.toRingHom G (PreTilt A p) g = map p (MulSemiringAction.toRingHom G A g) :=
  RingHom.ext fun _ ↦ (rfl)

/-- {lean}`G` acts on the coordinates of $`A^\flat` by the reduction modulo {lean}`p` of its action
on {lean}`A`. -/
@[simp]
theorem coeff_smul (g : G) (x : PreTilt A p) (n : ℕ) :
    coeff n (g • x) = ModP.map p (MulSemiringAction.toRingHom G A g) (coeff n x) :=
  coeff_map _ x n

/-- The map of tilts {lean}`PreTilt.map p f` intertwines the actions of {lean}`G` on $`A^\flat` and
$`B^\flat` when the ring homomorphism {lean}`f` intertwines its actions on {lean}`A` and {lean}`B`.
-/
theorem map_smul_of_map_smul {B : Type*} [CommRing B] [MulSemiringAction G B]
    [Fact ¬IsUnit (p : B)] {f : A →+* B} (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (g : G)
    (x : PreTilt A p) : map p f (g • x) = g • map p f x := by
  rw [smul_def, smul_def, ← RingHom.comp_apply, ← RingHom.comp_apply, ← map_comp, ← map_comp]
  exact congrArg (fun φ ↦ map p φ x) (RingHom.ext (hf g))

/-- *The sharp map is equivariant*: $`(g \cdot x)^\sharp = g \cdot x^\sharp` for a
{lean}`p`-adically complete ring {lean}`A`. -/
@[simp]
theorem untilt_smul [IsAdicComplete (Ideal.span {(p : A)}) A] (g : G) (x : PreTilt A p) :
    (g • x).untilt = g • x.untilt :=
  untilt_natural _ x

section FractionRing

variable {G : Type*} [Group G] [MulSemiringAction G A] [IsDomain (PreTilt A p)]

/-- A group acting on {lean}`A` by ring automorphisms acts on the fraction field
$`\operatorname{Frac}(A^\flat)` of its tilt by field automorphisms, extending its action on
$`A^\flat` (Mathlib's {name}`IsFractionRing.mulSemiringAction`), when $`A^\flat` is a domain, for
instance when {lean}`A` is a {lean}`p`-adically complete domain ({name}`PreTilt.instIsDomain`). -/
noncomputable instance instMulSemiringActionFractionRing :
    MulSemiringAction G (FractionRing (PreTilt A p)) :=
  IsFractionRing.mulSemiringAction G (PreTilt A p) (FractionRing (PreTilt A p))

end FractionRing

end PreTilt

namespace WittVector

section FractionRing

variable {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : A)] [IsDomain (PreTilt A p)]

/-- The inclusion $`W(A^\flat) \to W(\operatorname{Frac}(A^\flat))` is equivariant. -/
theorem map_algebraMap_fractionRing_smul (g : G) (x : WittVector p (PreTilt A p)) :
    map (algebraMap (PreTilt A p) (FractionRing (PreTilt A p))) (g • x) =
      g • map (algebraMap (PreTilt A p) (FractionRing (PreTilt A p))) x :=
  map_smul_of_map_smul (fun g x ↦ algebraMap.coe_smul' g x _) g x

end FractionRing

variable {G A : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- *Fontaine's map is equivariant*: $`\theta (g \cdot w) = g \cdot \theta w` for
$`w \in W(A^\flat)`, where {lean}`G` acts on the {lean}`p`-adically complete ring {lean}`A` by ring
endomorphisms. -/
@[simp]
theorem fontaineTheta_smul (g : G) (w : WittVector p (PreTilt A p)) :
    fontaineTheta A p (g • w) = g • fontaineTheta A p w := by
  rw [smul_def, PreTilt.toRingHom_eq_map, theta_natural, MulSemiringAction.toRingHom_apply]

end WittVector
