/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Quotient.Pullback
public import TauCeti.RingTheory.Perfectoid.Integral.Pullback
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfectoid.Integral.RadicalQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Glueing an integral perfectoid ring along a reduced quotient

If $`A` is integral perfectoid and $`p \in \sqrt{I}`, the reduced quotient $`A / \sqrt{I}` is
perfect. For an integral perfectoid ring $`B` with a map to that quotient, the fibre product
$`A \times_{A / \sqrt{I}} B` is therefore integral perfectoid
({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.pullback_quotient_radical)}`IsIntegralPerfectoid.pullback_quotient_radical`).
In particular, one can take $`I = (\varpi)` for a divisor $`\varpi` of $`p`, and $`B` a perfect ring
of characteristic $`p`.

Conversely, every integral perfectoid ring $`A` is glued in this way from a $`\varpi`-torsion-free
one and a perfect one. Let $`A` be $`\varpi`-adically complete with $`\varpi^p \mid p`, and let
$`A_{\mathrm{tf}} = A / A[\varpi^{\infty}]` be its $`\varpi`-torsion-free quotient, which is
integral perfectoid ({name}`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`). Then

```
A ≃ A_tf ×_{(A_tf ⧸ ϖ)_red} (A ⧸ ϖ)_red
```

({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.quotientTorsion'PullbackEquiv)}`IsIntegralPerfectoid.quotientTorsion'PullbackEquiv`),
where $`(B / \varpi)_{\mathrm{red}} = B / \sqrt{\varpi}`. The two facts behind it are the following.

* *$`A[\varpi^{\infty}] \cap \sqrt{\varpi} = 0`.* This holds in every reduced ring
  ({name}`Submodule.torsion'_powers_inf_radical_span_singleton_eq_bot`), and integral perfectoid
  rings are reduced.
* *$`A[\varpi^{\infty}] + \sqrt{\varpi}` is radical*
  ({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.isRadical_radical_sup_torsion'_powers)}`IsIntegralPerfectoid.isRadical_radical_sup_torsion'_powers`),
  so it is the preimage of $`\sqrt{\varpi}` from $`A_{\mathrm{tf}}`. If $`y^p = r + w` with
  $`r \in \sqrt{\varpi}` and $`\varpi w = 0`, write $`w = v^p` with $`\varpi v = 0` and $`p v = 0`
  ({name (full := TauCeti.Perfectoid.IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero_of_pow_dvd)}`IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero_of_pow_dvd`).
  As $`p` kills $`v`, $`(y - v)^p = y^p - v^p = r`, so $`y - v \in \sqrt{\varpi}` and
  $`y \in A[\varpi^{\infty}] + \sqrt{\varpi}`.

The first fact makes $`A \to A_{\mathrm{tf}} \times A / \sqrt{\varpi}` injective, and the second
makes it onto the fibre product ({name}`RingHom.quotientPullbackEquiv`).

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.pullback_quotient_radical`: glueing integral
  perfectoid rings along a reduced quotient containing $`p` gives an integral perfectoid ring.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isRadical_radical_sup_torsion'_powers`: the
  ideal $`\sqrt{\varpi} + A[\varpi^{\infty}]` is radical.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.comap_radical_span_singleton_mk_torsion'_powers`:
  the preimage in $`A` of $`\sqrt{\varpi}` from $`A_{\mathrm{tf}}` is
  $`\sqrt{\varpi} + A[\varpi^{\infty}]`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.quotientTorsion'PullbackEquiv`: the
  decomposition
  $`A \simeq A_{\mathrm{tf}} \times_{(A_{\mathrm{tf}} / \varpi)_{\mathrm{red}}} (A / \varpi)_{\mathrm{red}}`.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, §2.1.3 and Example 2.1.5.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B]

/-- Glueing an integral perfectoid ring {lean}`A` to an integral perfectoid ring {lean}`B` along the
reduced quotient $`A / \sqrt{I}` gives an integral perfectoid ring when $`p \in \sqrt{I}`. -/
theorem pullback_quotient_radical {I : Ideal A} (hpI : (p : A) ∈ I.radical)
    (g : B →+* A ⧸ I.radical) : IsIntegralPerfectoid p ((Ideal.Quotient.mk I.radical).pullback g) :=
  have : IsIntegralPerfectoid p (A ⧸ I.radical) := isIntegralPerfectoid_quotient_radical_of_mem hpI
  pullback Ideal.Quotient.mk_surjective g

/-! ### The torsion-free decomposition -/

variable {ϖ : A}

/-- In an integral perfectoid ring {lean}`A` that is {lean}`ϖ`-adically complete with
$`\varpi^p \mid p`, the sum $`\sqrt{\varpi} + A[\varpi^{\infty}]` of the radical of {lean}`ϖ` and
the {lean}`ϖ`-power torsion is a radical ideal. Equivalently
({forward}`comap_radical_span_singleton_mk_torsion'_powers`), it is the preimage of $`\sqrt{\varpi}`
from the {lean}`ϖ`-torsion-free quotient $`A / A[\varpi^{\infty}]`. -/
theorem isRadical_radical_sup_torsion'_powers (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    ((span {ϖ}).radical ⊔ Submodule.torsion' A A (Submonoid.powers ϖ)).IsRadical := by
  have := isReduced p (A := A)
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced,
    Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt]
  intro y hy
  obtain ⟨r, hr, w, hw, hrw⟩ := Submodule.mem_sup.mp hy
  -- Write the `ϖ`-torsion part `w` of `y ^ p` as `v ^ p` with `ϖ v = 0` and `p v = 0`.
  obtain ⟨v, hv, hpv, rfl⟩ :=
    exists_pow_eq_of_mul_eq_zero_of_pow_dvd hϖ (Submodule.mem_torsionBy_self_iff.mp hw)
  -- As `p` kills `v`, `(y - v) ^ p = y ^ p - v ^ p = r` lies in `√(ϖ)`.
  have hyv : y - v ∈ (span {ϖ}).radical := mem_radical_of_pow_mem (m := p) <| by
    rwa [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hpv, ← hrw, add_sub_cancel_right]
  rw [← sub_add_cancel y v]
  exact Submodule.add_mem_sup hyv (Submodule.mem_torsionBy_self_iff.mpr hv)

/-- In an integral perfectoid ring {lean}`A` that is {lean}`ϖ`-adically complete with
$`\varpi^p \mid p`, the preimage of $`\sqrt{\varpi}` under the quotient map
$`A \to A / A[\varpi^{\infty}]` is $`\sqrt{\varpi} + A[\varpi^{\infty}]`. Thus the reduced special
fibre $`(A / A[\varpi^{\infty}]) / \sqrt{\varpi}` of the {lean}`ϖ`-torsion-free quotient is
$`A / (\sqrt{\varpi} + A[\varpi^{\infty}])`. -/
theorem comap_radical_span_singleton_mk_torsion'_powers (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    (span {Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)) ϖ}).radical.comap
        (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ))) =
      (span {ϖ}).radical ⊔ Submodule.torsion' A A (Submonoid.powers ϖ) := by
  set T := Submodule.torsion' A A (Submonoid.powers ϖ)
  have hcomap : (span {Ideal.Quotient.mk T ϖ}).comap (Ideal.Quotient.mk T) = span {ϖ} ⊔ T := by
    rw [← Set.image_singleton, ← map_span, comap_map_of_surjective _ Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, mk_ker]
  rw [comap_radical, hcomap]
  refine le_antisymm ?_ (sup_le (radical_mono le_sup_left) (le_sup_right.trans le_radical))
  exact (radical_mono (sup_le_sup_right le_radical T)).trans
    (isRadical_radical_sup_torsion'_powers hϖ)

variable (p) in
/-- *The torsion-free decomposition of an integral perfectoid ring* (Česnavičius–Scholze, _Purity
for flat cohomology_, §2.1.3). Let {lean}`A` be integral perfectoid and {lean}`ϖ`-adically complete
with $`\varpi^p \mid p`, and let $`A_{\mathrm{tf}} = A / A[\varpi^{\infty}]` be its
{lean}`ϖ`-torsion-free quotient. Then $`a \mapsto ([a], [a])` identifies {lean}`A` with the fibre
product $`A_{\mathrm{tf}} \times_{A_{\mathrm{tf}} / \sqrt{\varpi}} A / \sqrt{\varpi}` of the
{lean}`ϖ`-torsion-free quotient and the reduced special fibre $`(A / \varpi)_{\mathrm{red}}`, over
the reduced special fibre $`(A_{\mathrm{tf}} / \varpi)_{\mathrm{red}}` of $`A_{\mathrm{tf}}`. -/
noncomputable def quotientTorsion'PullbackEquiv (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    A ≃+* (Ideal.Quotient.mk
        (span {Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)) ϖ}).radical).pullback
      (quotientMap _ (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)))
        ((comap_radical_span_singleton_mk_torsion'_powers hϖ).symm ▸ le_sup_left)) :=
  RingHom.quotientPullbackEquiv _ _ _
    (by
      have := isReduced p (A := A)
      rw [mk_ker, Submodule.torsion'_powers_inf_radical_span_singleton_eq_bot])
    (by
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp
        ((comap_radical_span_singleton_mk_torsion'_powers hϖ).le hx)
      exact ⟨r, hr, Ideal.Quotient.eq.mpr (by rw [sub_add_cancel_left]; exact neg_mem hw)⟩)

/-- The class in $`A / A[\varpi^{\infty}]` of the preimage of a point of the fibre product under
{name}`quotientTorsion'PullbackEquiv` is its first coordinate. -/
@[simp]
theorem mk_quotientTorsion'PullbackEquiv_symm_torsion' (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (x) :
    Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ))
        ((quotientTorsion'PullbackEquiv p hϖ).symm x) =
      (x : (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)).1 :=
  RingHom.apply_quotientPullbackEquiv_symm _ _ x

/-- The class in $`A / \sqrt{\varpi}` of the preimage of a point of the fibre product under
{name}`quotientTorsion'PullbackEquiv` is its second coordinate. -/
@[simp]
theorem mk_quotientTorsion'PullbackEquiv_symm_radical (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (x) :
    Ideal.Quotient.mk (span {ϖ}).radical ((quotientTorsion'PullbackEquiv p hϖ).symm x) =
      (x : (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)).2 :=
  RingHom.mk_quotientPullbackEquiv_symm _ _ x

/-- {name}`quotientTorsion'PullbackEquiv` sends {lean}`a` to its classes in
$`A / A[\varpi^{\infty}]` and $`A / \sqrt{\varpi}`. -/
@[simp]
theorem coe_quotientTorsion'PullbackEquiv_apply (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (a : A) :
    (quotientTorsion'PullbackEquiv p hϖ a :
        (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)) =
      (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a) :=
  (congrArg Subtype.val (congrFun (RingHom.coe_quotientPullbackEquiv _ _) a)).trans
    (RingHom.coe_toQuotientPullback_apply _ _ _ a)

end TauCeti.Perfectoid.IsIntegralPerfectoid
