/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.Huber.Pair.Complete
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Fontaine's map for the tilt of a complete uniform Tate ring

Let $`B` be a nonzero complete Hausdorff uniform Tate ring in which $`p` is topologically nilpotent,
with tilt $`B^\flat = \operatorname{uniformTilt}(p, B)`, and let $`B^+ \subseteq B^\circ` be a ring
of integral elements, with integral tilt $`B^{\flat+} = \lim_{x \mapsto x^p} B^+`. Then $`p` is not
a unit of $`B^+` and $`B^+` is $`p`-adically complete, so Mathlib's tilt
$`\operatorname{PreTilt}(B^+, p) = \lim_{x \mapsto x^p} B^+ / p` and Fontaine's map
$`\operatorname{fontaineTheta}(B^+, p) : W(\operatorname{PreTilt}(B^+, p)) \to B^+`
({name}`WittVector.fontaineTheta`) are defined. Reducing every coordinate modulo $`p` identifies
$`B^{\flat+}` with $`\operatorname{PreTilt}(B^+, p)` as rings, and under this identification the
sharp map $`x \mapsto x^\sharp = x^{(0)}` of $`B^{\flat+}` is Mathlib's {name}`PreTilt.untilt`.
Transporting {name (full := WittVector.fontaineTheta)}`fontaineTheta` along it gives _Fontaine's
map_ $`\theta_B : W(B^{\flat+}) \to B^+`, $`\sum_n [x_n] p^n \mapsto \sum_n x_n^\sharp p^n`.

The map $`\theta_B` is the unique ring homomorphism $`W(B^{\flat+}) \to B^+` sending each
Teichmüller representative $`[x]` to $`x^\sharp`, it is natural in $`B` for continuous
plus-preserving ring homomorphisms, and it is surjective when Frobenius is surjective on $`B^+ / p`,
for instance when $`B` is perfectoid. Perfectoidness is not assumed anywhere else.

## Main definitions

* {forward}`TauCeti.Perfectoid.uniformTilt.plusEquivPreTilt` applied to $`p` and $`h`: the ring
  isomorphism $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`,
  $`x \mapsto (x^{(n)} \bmod p)_n`.
* {forward}`TauCeti.Perfectoid.uniformTilt.theta` applied to $`p` and $`h`: Fontaine's map
  $`\theta_B`, a ring homomorphism $`W(B^{\flat+}) \to B^+`.

## Main results

* {forward}`TauCeti.Perfectoid.uniformTilt.untilt_plusEquivPreTilt`: {name}`PreTilt.untilt`
  corresponds to the sharp map of $`B^{\flat+}`.
* {forward}`TauCeti.Perfectoid.uniformTilt.theta_eq_fontaineTheta`: $`\theta_B` is Mathlib's
  {name (full := WittVector.fontaineTheta)}`fontaineTheta` under
  $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`.
* {forward}`TauCeti.Perfectoid.uniformTilt.theta_teichmuller`: $`\theta_B([x]) = x^\sharp`.
* {forward}`TauCeti.Perfectoid.uniformTilt.theta_unique`: $`\theta_B` is the only ring homomorphism
  with this property.
* {forward}`TauCeti.Perfectoid.uniformTilt.theta_map`: naturality,
  $`\theta_C \circ W(g^\flat) = g \circ \theta_B`.
* {forward}`TauCeti.Perfectoid.uniformTilt.surjective_theta`: $`\theta_B` is surjective when
  Frobenius is surjective modulo $`p`.

## References

* K. S. Kedlaya, _Nonarchimedean geometry of Witt vectors and the tilting equivalence_, in
  _Perfectoid Spaces: Lectures from the 2017 Arizona Winter School_, Lemma 2.7.1 and
  Definition 2.7.3.
* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Lemma 3.2 and Definition 3.5.
-/

public section

open TauCeti.Huber
open WittVector (teichmuller)

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} {B : Type*} [CommRing B] [Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [hpn : Fact (IsTopologicallyNilpotent (p : B))]
  {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)

local notation "𝕎" => WittVector p

section PreTilt

variable [Fact (¬IsUnit (p : Bplus))]

variable (p) in
/-- *The integral tilt is Mathlib's {name}`PreTilt`*: reducing every coordinate modulo {lean}`p` is
a ring isomorphism
$`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p) = \lim_{x \mapsto x^p} B^+ / p`. This is
{name}`plusEquiv` for the ideal $`(p)`, with Mathlib's {name}`PreTilt` as target. -/
noncomputable def plusEquivPreTilt : plusSubring p h ≃+* PreTilt Bplus p :=
  have := h.isAdicComplete_span_natCast p hpn.out
  plusEquiv h (Ideal.span {(p : Bplus)})

/-- {name}`plusEquivPreTilt` is {name}`plusEquiv` for the ideal $`(p)`; this holds by definition, as
$`\operatorname{PreTilt}(B^+, p)` is defined to be $`\operatorname{Perfection}(B^+ / p, p)`. -/
theorem plusEquivPreTilt_apply [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (x : plusSubring p h) : plusEquivPreTilt p h x = plusEquiv h (Ideal.span {(p : Bplus)}) x :=
  (rfl)

/-- The inverse of {name}`plusEquivPreTilt` is the inverse of {name}`plusEquiv` for the ideal
$`(p)`. -/
theorem plusEquivPreTilt_symm_apply [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (y : PreTilt Bplus p) :
    (plusEquivPreTilt p h).symm y = (plusEquiv h (Ideal.span {(p : Bplus)})).symm y :=
  (rfl)

/-- {name}`plusEquivPreTilt` reduces every coordinate modulo {lean}`p`. -/
@[simp]
theorem coeff_plusEquivPreTilt (x : plusSubring p h) (n : ℕ) :
    PreTilt.coeff n (plusEquivPreTilt p h x) =
      Ideal.Quotient.mk _ ⟨coeff p B n x, mem_plusSubring_iff.mp x.property n⟩ := by
  have := h.isAdicComplete_span_natCast p hpn.out
  rw [PreTilt.coeff_def, plusEquivPreTilt_apply, coeff_plusEquiv]

variable [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]

/-- The sharp map of the inverse of {name}`plusEquivPreTilt` is Mathlib's {name}`PreTilt.untilt`. -/
@[simp]
theorem plusSharp_plusEquivPreTilt_symm (y : PreTilt Bplus p) :
    plusSharp p h ((plusEquivPreTilt p h).symm y) = PreTilt.untilt y :=
  Subtype.ext <| by
    rw [coe_plusSharp, plusEquivPreTilt_symm_apply]
    refine (coeff_zero_plusEquiv_symm h _ y).trans ?_
    -- `PreTilt.untilt` is the Teichmüller map of `PreTilt B⁺ p = Perfection (B⁺ ⧸ p) p`
    unfold PreTilt.untilt
    exact congrArg Subtype.val (congrFun Perfection.coe_teichmuller_eq_teichmuller₀ y).symm

/-- *The sharp map is {name}`PreTilt.untilt`*: under
$`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`, Mathlib's untilt
$`\operatorname{PreTilt}(B^+, p) \to B^+` is the sharp map $`x \mapsto x^\sharp = x^{(0)}`. -/
@[simp]
theorem untilt_plusEquivPreTilt (x : plusSubring p h) :
    PreTilt.untilt (plusEquivPreTilt p h x) = plusSharp p h x := by
  rw [← plusSharp_plusEquivPreTilt_symm h, RingEquiv.symm_apply_apply]

end PreTilt

/-- Ring homomorphisms from $`W(B^{\flat+})` to a {lean}`p`-adically separated ring agree once they
agree on Teichmüller representatives, as $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)` is
perfect of characteristic {lean}`p`. -/
private theorem ringHom_ext_teichmuller [Nontrivial B] {S : Type*} [CommRing S]
    [IsHausdorff (Ideal.span {(p : S)}) S] {f g : 𝕎 (plusSubring p h) →+* S}
    (hfg : ∀ x, f (teichmuller p x) = g (teichmuller p x)) : f = g := by
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  let e := plusEquivPreTilt p h
  -- compare `f` and `g` on `W(PreTilt B⁺ p)`, where the Teichmüller expansion applies
  have he : f.comp (WittVector.map e.symm.toRingHom) = g.comp (WittVector.map e.symm.toRingHom) :=
    WittVector.ringHom_ext_teichmuller fun y ↦ by simpa using hfg (e.symm y)
  ext x
  have hx : WittVector.map e.symm.toRingHom (WittVector.map e.toRingHom x) = x :=
    WittVector.ext fun n ↦ by simp
  have hfg' := RingHom.congr_fun he (WittVector.map e.toRingHom x)
  rwa [RingHom.comp_apply, RingHom.comp_apply, hx] at hfg'

section Theta

variable [Nontrivial B]

variable (p) in
/-- *Fontaine's map* $`\theta_B : W(B^{\flat+}) \to B^+` of the tilt of a nonzero complete uniform
Tate ring in which {lean}`p` is topologically nilpotent,
$`\sum_n [x_n] p^n \mapsto \sum_n x_n^\sharp p^n`. It is Mathlib's {name}`WittVector.fontaineTheta`
transported along $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`
({forward}`theta_eq_fontaineTheta`), and it is characterised by $`\theta_B([x]) = x^\sharp`
({forward}`theta_teichmuller`, {forward}`theta_unique`). -/
noncomputable def theta : 𝕎 (plusSubring p h) →+* Bplus :=
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  (WittVector.fontaineTheta Bplus p).comp (WittVector.map (plusEquivPreTilt p h).toRingHom)

/-- $`\theta_B` is Mathlib's {name (full := WittVector.fontaineTheta)}`fontaineTheta` under the
identification $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`. -/
theorem theta_eq_fontaineTheta [Fact (¬IsUnit (p : Bplus))]
    [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus] :
    theta p h = (WittVector.fontaineTheta Bplus p).comp
      (WittVector.map (plusEquivPreTilt p h).toRingHom) :=
  (rfl)

/-- *$`\theta_B([x]) = x^\sharp`*: Fontaine's map sends the Teichmüller representative of
$`x \in B^{\flat+}` to its sharp. -/
@[simp]
theorem theta_teichmuller (x : plusSubring p h) :
    theta p h (teichmuller p x) = plusSharp p h x := by
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  simp [theta_eq_fontaineTheta, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]

/-- *Uniqueness of Fontaine's map*: $`\theta_B` is the only ring homomorphism
$`W(B^{\flat+}) \to B^+` sending the Teichmüller representative $`[x]` to $`x^\sharp` for every
$`x \in B^{\flat+}`. -/
theorem theta_unique (f : 𝕎 (plusSubring p h) →+* Bplus)
    (hf : ∀ x, f (teichmuller p x) = plusSharp p h x) : f = theta p h :=
  have := h.isAdicComplete_span_natCast p hpn.out
  ringHom_ext_teichmuller h fun x ↦ by rw [hf, theta_teichmuller]

/-- Fontaine's map is surjective when every element of $`B^+` is a {lean}`p`-th power modulo
{lean}`p`, that is, when Frobenius is surjective on $`B^+ / p`; this holds when {lean}`B` is
perfectoid. -/
theorem surjective_theta (hF : ∀ x : Bplus, ∃ y, (p : Bplus) ∣ x - y ^ p) :
    Function.Surjective (theta p h) := by
  have : Fact (¬IsUnit (p : Bplus)) :=
    ⟨h.not_isUnit_natCast_of_isTopologicallyNilpotent p hpn.out⟩
  have := h.isAdicComplete_span_natCast p hpn.out
  rw [theta_eq_fontaineTheta, RingHom.coe_comp]
  exact (surjective_fontaineTheta ((surjective_frobenius_modP_iff (p := p) Bplus).mpr hF)).comp
    (WittVector.map_surjective _ (plusEquivPreTilt p h).surjective)

variable {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))] [Nontrivial C]
  {Cplus : Subring C} (hC : IsRingOfIntegralElements Cplus)
  (g : B →+* C) (hg : Continuous g) (hgplus : ∀ x ∈ Bplus, g x ∈ Cplus)

/-- *Naturality of Fontaine's map*: for a continuous ring homomorphism $`g : B \to C` carrying
$`B^+` into $`C^+`, $`\theta_C \circ W(g^\flat) = g \circ \theta_B` on $`W(B^{\flat+})`. -/
theorem theta_map (x : 𝕎 (plusSubring p h)) :
    (theta p hC (WittVector.map ((map (p := p) g hg).restrict _ _
      fun _ hy ↦ map_mem_plusSubring g hg hgplus hy) x) : C) = g (theta p h x) := by
  have := hC.isAdicComplete_span_natCast p Fact.out
  have hext : (theta p hC).comp (WittVector.map ((map (p := p) g hg).restrict _ _
      fun _ hy ↦ map_mem_plusSubring g hg hgplus hy)) =
      (g.restrict Bplus Cplus hgplus).comp (theta p h) :=
    ringHom_ext_teichmuller h fun y ↦ Subtype.ext <| by simp [WittVector.map_teichmuller]
  simpa using congrArg Subtype.val (RingHom.congr_fun hext x)

end Theta

end TauCeti.Perfectoid.uniformTilt
