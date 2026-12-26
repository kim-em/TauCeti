/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kisin map $`W(k)[\![u]\!] \to W(R)`, $`u \mapsto [\varpi]`

Let $`R` be a perfect ring of characteristic $`p`, complete for the $`\varpi`-adic filtration of
some $`\varpi \in R`, and let $`\sigma : k \to R` be a ring homomorphism. Then $`W(R)` is complete
for the ideal $`(p, [\varpi])` ({name}`WittVector.isAdicComplete_span_p_teichmuller`), so power
series over $`W(k)` can be evaluated at the Teichmüller representative $`[\varpi]`. This gives the
_Kisin map_

$`\iota_0` = {forward_lean (ns := TauCeti.WittVector)}`kisinMap p σ ϖ`, a ring homomorphism from
$`W(k)[\![u]\!]` to $`W(R)`, $`\sum a_n u^n \mapsto \sum W(\sigma)(a_n) [\varpi]^n`.

The main case is that of a complete discretely valued field $`K` of mixed characteristic with
perfect residue field $`k`, a uniformizer $`\pi` and a compatible system
$`\pi^\flat = (\pi, \pi^{1/p}, \dots)` of $`p`-power roots of $`\pi` in the tilt $`O_{C^\flat}` of
the completion $`C` of an algebraic closure of $`K`: then $`R = O_{C^\flat}`, $`\varpi = \pi^\flat`,
$`\sigma : k \to O_{C^\flat}` lifts the inclusion of $`k` into the residue field of $`O_{C^\flat}`,
and $`\iota_0` is Kisin's map from the Breuil–Kisin ring $`\mathfrak{S} = W(k)[\![u]\!]` to
$`A_{\inf} = W(O_{C^\flat})`. Breuil–Kisin modules and Breuil–Kisin cohomology are compared with
$`A_{\inf}`-modules and $`A_{\inf}`-cohomology by base change along this map and its Frobenius
twist.

The map $`\iota_0` is the only ring homomorphism with $`C a \mapsto W(\sigma)(a)` and
$`u \mapsto [\varpi]`, continuous or not ({forward}`TauCeti.WittVector.eq_kisinMap`). It intertwines
the Frobenius $`\varphi` of $`W(R)` with the Frobenius $`\varphi_{\mathfrak{S}}` of $`W(k)[\![u]\!]`
that is the Witt vector Frobenius on coefficients and sends $`u` to $`u^p`
({forward}`TauCeti.WittVector.frobenius_kisinMap`). The common composite
$`\iota_1 = \varphi \circ \iota_0 = \iota_0 \circ \varphi_{\mathfrak{S}}` sends $`u` to
$`[\varpi]^p` and uses the Witt vector Frobenius on coefficients; it is the map along which
Bhatt–Morrow–Scholze compare Breuil–Kisin modules with $`A_{\inf}`-modules.

Two specializations are recorded. Reducing coefficients along any ring homomorphism
$`\rho : R \to R'` killing $`\varpi`, for instance the residue map of $`O_{C^\flat}`, turns
$`\iota_0` into evaluation at $`u = 0` followed by $`W(\rho \circ \sigma)`
({forward}`TauCeti.WittVector.map_kisinMap`); composing with the Witt vector Frobenius, the same
holds for $`\iota_1` with evaluation at $`u = 0` followed by the Frobenius of $`W(k)`. For
$`R = A^\flat` the tilt of a $`p`-adically complete ring $`A`, Fontaine's map
$`\theta : W(A^\flat) \to A` turns $`\iota_0` into evaluation at the untilt $`\varpi^\sharp` of
$`\varpi` along $`\theta \circ W(\sigma)`, in any ring complete for an ideal containing
$`\varpi^\sharp` ({forward}`TauCeti.WittVector.fontaineTheta_comp_kisinMap`); in the main case this
is the evaluation $`\mathfrak{S} \to O_K`, $`u \mapsto \pi`. Since
$`\theta \circ \varphi^{-1} \circ \varphi = \theta`, the twisted Fontaine map
$`\theta' = \theta \circ \varphi^{-1}` turns $`\iota_1` into the same evaluation.

## Main definitions

* {forward}`TauCeti.WittVector.kisinMap` applied to $`p`, $`\sigma` and $`\varpi`: the ring
  homomorphism from $`W(k)[\![u]\!]` to $`W(R)` with $`C a \mapsto W(\sigma)(a)` and
  $`u \mapsto [\varpi]`.

## Main results

* {forward}`TauCeti.WittVector.kisinMap_C`, {forward}`TauCeti.WittVector.kisinMap_X`: its values on
  generators.
* {forward}`TauCeti.WittVector.eq_kisinMap`: it is the only ring homomorphism with these values.
* {forward}`TauCeti.WittVector.frobenius_kisinMap`:
  $`\varphi \circ \iota_0 = \iota_0 \circ \varphi_{\mathfrak{S}}`.
* {forward}`TauCeti.WittVector.map_kisinMap`: reduction along $`\rho` with $`\rho \varpi = 0` is
  evaluation at $`u = 0`.
* {forward}`TauCeti.WittVector.kisinMap_comp`,
  {forward}`TauCeti.WittVector.range_kisinMap_comp_of_surjective`: functoriality of
  {forward (full := TauCeti.WittVector.kisinMap)}`kisinMap` under precomposition with ring
  homomorphism $`\tau : k \to k'` and range invariance under a surjective ring homomorphism
  $`\tau : k \to k'`.
* {forward}`TauCeti.WittVector.fontaineTheta_comp_kisinMap`: $`\theta \circ \iota_0` is evaluation
  at $`\varpi^\sharp`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.4.
-/

public section

open PowerSeries Ideal
open _root_.WittVector (teichmuller frobenius fontaineTheta fontaineTheta_teichmuller)

namespace TauCeti.WittVector

variable (p : ℕ) [hp : Fact p.Prime] {k : Type*} [CommRing k]

section General

variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- The _Kisin map_ from $`W(k)[\![u]\!]` to $`W(R)` of a ring homomorphism {lean}`σ : k →+* R` into
a perfect ring of characteristic {lean}`p` which is {lean}`ϖ`-adically complete: it sends
$`\sum a_n u^n` to the $`(p, [\varpi])`-adically convergent sum $`\sum W(\sigma)(a_n) [\varpi]^n`.
For a complete discretely valued field $`K` of mixed characteristic with perfect residue field
{lean}`k`, a lift $`\sigma : k \to O_{C^\flat}` of the inclusion of {lean}`k` into the residue field
of $`O_{C^\flat}` and a compatible system $`\pi^\flat` of {lean}`p`-power roots of a uniformizer
$`\pi`, this is Kisin's map $`u \mapsto [\pi^\flat]` from the Breuil–Kisin ring $`W(k)[\![u]\!]` to
$`A_{\inf} = W(O_{C^\flat})`. -/
noncomputable def kisinMap (σ : k →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    (_root_.WittVector p k)⟦X⟧ →+* _root_.WittVector p R :=
  adicEval₂Hom (_root_.WittVector.map σ) (span {(p : _root_.WittVector p R), teichmuller p ϖ})
    (a := teichmuller p ϖ) (subset_span (by simp))

variable {p} (σ : k →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R]

/-- The Kisin map sends a constant $`a \in W(k)` to $`W(\sigma)(a)`. -/
@[simp]
theorem kisinMap_C {a : _root_.WittVector p k} :
    kisinMap p σ ϖ (C a) = _root_.WittVector.map σ a :=
  adicEval₂Hom_C _ _ _ a

/-- The Kisin map restricts to $`W(\sigma)` on the constants. -/
theorem kisinMap_comp_C : (kisinMap p σ ϖ).comp C = _root_.WittVector.map σ :=
  adicEval₂Hom_comp_C _ _ _

/-- The Kisin map sends $`u` to the Teichmüller representative $`[\varpi]`. -/
@[simp]
theorem kisinMap_X : kisinMap p σ ϖ X = teichmuller p ϖ :=
  adicEval₂Hom_X _ _ _

/-- On polynomials, the Kisin map is evaluation at $`[\varpi]` along $`W(\sigma)`. -/
@[simp]
theorem kisinMap_coe (f : Polynomial (_root_.WittVector p k)) :
    kisinMap p σ ϖ (f : (_root_.WittVector p k)⟦X⟧) =
      f.eval₂ (_root_.WittVector.map σ) (teichmuller p ϖ) :=
  adicEval₂Hom_coe _ _ _ f

/-- *Uniqueness of the Kisin map.* A ring homomorphism from $`W(k)[\![u]\!]` to $`W(R)` restricting
to $`W(\sigma)` on the constants and sending $`u` to $`[\varpi]` is the Kisin map. No continuity is
assumed. -/
theorem eq_kisinMap {ψ : (_root_.WittVector p k)⟦X⟧ →+* _root_.WittVector p R}
    (hC : ψ.comp C = _root_.WittVector.map σ) (hX : ψ X = teichmuller p ϖ) :
    ψ = kisinMap p σ ϖ :=
  eq_adicEval₂Hom _ _ _ hC hX

/-- *The Kisin map is Frobenius-equivariant.* The Witt vector Frobenius of $`W(R)` composed with the
Kisin map is the Kisin map composed with the Frobenius of $`W(k)[\![u]\!]`, which applies the Witt
vector Frobenius to the coefficients and sends $`u` to $`u^p`. The common composite sends $`u` to
$`[\varpi]^p`. -/
theorem frobenius_kisinMap (f : (_root_.WittVector p k)⟦X⟧) :
    frobenius (kisinMap p σ ϖ f) =
      kisinMap p σ ϖ (PowerSeries.map frobenius (expand p hp.out.ne_zero f)) := by
  have h := ringHom_ext_of_mem (I := span {(p : _root_.WittVector p R), teichmuller p ϖ})
    (ψ := frobenius.comp (kisinMap p σ ϖ))
    (χ := (kisinMap p σ ϖ).comp ((PowerSeries.map frobenius).comp
      (expand p hp.out.ne_zero : (_root_.WittVector p k)⟦X⟧ →ₐ[_] _).toRingHom))
    (RingHom.ext fun a ↦ by simp [expand_C, _root_.WittVector.map_frobenius])
    (by simp) (by
      rw [RingHom.comp_apply, kisinMap_X, _root_.WittVector.frobenius_teichmuller]
      exact pow_mem_of_mem _ (subset_span (by simp)) p hp.out.pos)
  exact DFunLike.congr_fun h f

/-- *Reduction of the Kisin map.* For a ring homomorphism {lean}`ρ : R →+* R'` killing {lean}`ϖ`,
such as the residue map of $`O_{C^\flat}`, reducing the Witt coordinates of the Kisin map along
{lean}`ρ` is evaluation at $`u = 0` followed by $`W(\rho \circ \sigma)`. -/
theorem map_kisinMap {R' : Type*} [CommRing R'] (ρ : R →+* R') (hρ : ρ ϖ = 0)
    (f : (_root_.WittVector p k)⟦X⟧) :
    _root_.WittVector.map ρ (kisinMap p σ ϖ f) =
      _root_.WittVector.map (ρ.comp σ) (constantCoeff f) := by
  have hX : _root_.WittVector.map ρ (teichmuller p ϖ) = 0 := by
    rw [_root_.WittVector.map_teichmuller, hρ, _root_.WittVector.teichmuller_zero]
  have h := ringHom_ext_of_mem (I := (⊥ : Ideal (_root_.WittVector p R')))
    (ψ := (_root_.WittVector.map ρ).comp (kisinMap p σ ϖ))
    (χ := (_root_.WittVector.map (ρ.comp σ)).comp constantCoeff)
    (RingHom.ext fun a ↦ by simp [_root_.WittVector.map_comp])
    (by simp [hX]) (by simp [hX])
  exact DFunLike.congr_fun h f

/-- Functoriality of {name}`kisinMap` under precomposition with a ring homomorphism
{lean}`τ : k →+* k'`. -/
theorem kisinMap_comp {k' : Type*} [CommRing k'] (τ : k →+* k') (σ' : k' →+* R)
    (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    kisinMap p (σ'.comp τ) ϖ =
      (kisinMap p σ' ϖ).comp (PowerSeries.map (_root_.WittVector.map τ)) := by
  refine (eq_kisinMap (σ'.comp τ) ϖ ?_ ?_).symm
  · ext a
    simp [kisinMap_C, _root_.WittVector.map_comp]
  · simp [kisinMap_X]

/-- Precomposing with a surjective ring homomorphism {lean}`τ : k →+* k'` preserves the range of
{name}`kisinMap`. -/
theorem range_kisinMap_comp_of_surjective {k' : Type*} [CommRing k'] {τ : k →+* k'}
    (hτ : Function.Surjective τ) (σ' : k' →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    Set.range (kisinMap p (σ'.comp τ) ϖ) = Set.range (kisinMap p σ' ϖ) := by
  rw [kisinMap_comp]
  exact (PowerSeries.map_surjective _
    (_root_.WittVector.map_surjective _ hτ)).range_comp (kisinMap p σ' ϖ)

end General

section FontaineTheta

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]
  (σ : k →+* PreTilt A p) (ϖ : PreTilt A p) [IsAdicComplete (span {ϖ}) (PreTilt A p)]
  (J : Ideal A) [IsAdicComplete J A] (hϖ : ϖ.untilt ∈ J)

/-- *Fontaine's map on the image of the Kisin map.* For the tilt $`A^\flat` of a {lean}`p`-adically
complete ring {lean}`A` and any ideal {lean}`J` of {lean}`A` containing the untilt $`\varpi^\sharp`
of {lean}`ϖ` for which {lean}`A` is complete, Fontaine's map $`\theta : W(A^\flat) \to A` turns the
Kisin map into evaluation at $`\varpi^\sharp` along $`\theta \circ W(\sigma)`. In the Breuil–Kisin
case this is the evaluation $`W(k)[\![u]\!] \to O_K`, $`u \mapsto \pi`. -/
theorem fontaineTheta_comp_kisinMap :
    (fontaineTheta A p).comp (kisinMap p σ ϖ) =
      adicEval₂Hom ((fontaineTheta A p).comp (_root_.WittVector.map σ)) J hϖ :=
  eq_adicEval₂Hom _ J hϖ (by rw [RingHom.comp_assoc, kisinMap_comp_C])
    (by rw [RingHom.comp_apply, kisinMap_X, fontaineTheta_teichmuller])

end FontaineTheta

end TauCeti.WittVector
