/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary collar of a Liouville domain

Let $`W \subseteq M` be a Liouville domain ({name}`TauCeti.IsLiouvilleDomain`) in a
finite-dimensional manifold without boundary, for the symplectic form $`\omega` with primitive
$`\alpha`, $`d\alpha = \omega`, whose Liouville field $`Z`, $`\iota_Z \omega = \alpha`, crosses the
boundary $`\partial W` outwards. Let $`\iota : S \to M` parametrize part of the boundary: a smooth
injective immersion into $`\partial W` of a nonempty compact boundaryless manifold of one dimension
less, such as the inclusion of the regular level $`\{f = c\}` of a defining function
$`W = \{f \le c\}` ({name}`TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`). Then
$`\iota^* \alpha` is a contact form ({name}`TauCeti.IsLiouvilleDomain.isContactForm_mpullback`), and
this file proves that a neighbourhood of $`\iota(S)` is a collar in the symplectization of
$`(S, \iota^* \alpha)` that lies on the correct side of the boundary. For some $`\varepsilon > 0`
the local Liouville flow map $`\Phi(t, s) = \varphi_t(\iota s)` is a diffeomorphism from
$`(-\varepsilon, \varepsilon) \times S` onto an open neighbourhood of $`\iota(S)` with

* $`\Phi(0, s) = \iota s`, $`\Phi^* \alpha = e^t \iota^* \alpha` and
  $`\Phi^* \omega = d(e^t \iota^* \alpha)`;
* the trajectory of each $`\iota s` is defined on $`(-\varepsilon, \varepsilon)`;
* $`\Phi(t, s) \in W` exactly when $`t \le 0`, and $`\Phi(t, s)` lies in the interior of $`W`
  exactly when $`t < 0`

({forward}`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`).
So $`\Phi` identifies $`(-\varepsilon, 0] \times S` with the part of $`W` near $`\iota(S)`, and
$`(0, \varepsilon) \times S` with the part of the complement of $`W` near $`\iota(S)`. The Liouville
field need not be complete. The sides of the collar come from the outward crossing alone: a
trajectory through a boundary point is in the interior of $`W` at every negative time and outside
$`W` at every positive time at which it is defined
({name}`TauCeti.IsLiouvilleDomain.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain`,
{name}`TauCeti.IsLiouvilleDomain.flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain`).

## Sign conventions

These are the conventions $`\omega = d\alpha` and $`\iota_Z \omega = \alpha` of Liouville domains in
Floer theory, as in Barraud, Damian, Humilière and Oancea. In the convention $`\omega = -d\lambda`
of an exact symplectic manifold, used for the canonical form of a cotangent bundle, the Liouville
field satisfies $`\iota_Z \omega = -\lambda`. The primitive of the Liouville domain is then
$`\alpha = -\lambda`, its boundary contact form is $`-\lambda|_{\partial W}`, with the same Reeb
field, since it is the same form, and the collar identity reads
$`\Phi^* (-\lambda) = e^t (-\lambda)|_{\partial W}`. For the unit codisc bundle $`D\cdot Q` of a
compact Riemannian manifold $`Q`, which is a Liouville domain for the primitive $`-\lambda`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`),
the boundary form is $`\alpha_b = -\lambda|_{S^*Q}`. Its collar is the radial diffeomorphism
$`(t, z) \mapsto e^t z`, defined for all $`t`, which pulls $`-\lambda` back to $`e^t \alpha_b`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization")}`TauCeti.CotangentBundle.mpullback_cosphereSymplectizationDiffeomorph_neg_liouvilleForm`)
and lands in $`D\cdot Q` exactly at the times $`t \le 0`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization")}`TauCeti.CotangentBundle.coe_cosphereSymplectizationDiffeomorph_mem_codiscBundle_iff`).
The opposite form $`\lambda|_{S^*Q}` is also a contact form, but with the opposite Reeb field
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic")}`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle`),
and no set is a Liouville domain for the primitive $`\lambda`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain")}`TauCeti.CotangentBundle.not_isLiouvilleDomain_liouvilleForm`).

## Main results

* {forward}`TauCeti.IsLiouvilleDomain.exists_pos_partialDiffeomorph_mpullback_eq_symplectization`:
  the boundary collar of a Liouville domain, a diffeomorphism from
  $`(-\varepsilon, \varepsilon) \times S` onto a neighbourhood of the boundary pulling the primitive
  back to the symplectization form, with $`(-\varepsilon, 0] \times S` mapped into the domain and
  $`(0, \varepsilon) \times S` out of it.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their collars).
* P. Seidel, _A biased view of symplectic cohomology_, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains).
-/

public section

open Function Module Set
open scoped Manifold

namespace TauCeti

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J (⊤ : ℕ∞) S] {ι : S → M}

/-- *The boundary collar of a Liouville domain.* Let {lean}`W` be a Liouville domain for the form
{lean}`ω` with primitive {lean}`α`, $`d\alpha = \omega` and Liouville field {lean}`Z`,
$`\iota_Z \omega = \alpha`, and let $`\iota : S \to M` be a smooth injective immersion into the
boundary of {lean}`W` of a nonempty compact boundaryless manifold of one dimension less. Then for
some $`\varepsilon > 0` the local flow map $`\Phi(t, s) = \varphi_t(\iota s)` of {lean}`Z`, so with
$`\Phi(0, s) = \iota s`, is a diffeomorphism from $`(-\varepsilon, \varepsilon) \times S` onto an
open subset of {lean}`M`, which pulls {lean}`α` back to the symplectization form
$`e^t \iota^* \alpha` of the contact form $`\iota^* \alpha` and {lean}`ω` back to
$`d(e^t \iota^* \alpha)`. The trajectory of each $`\iota s` is defined on
$`(-\varepsilon, \varepsilon)`. The point $`\Phi(t, s)` lies in {lean}`W` exactly when $`t \le 0`,
and in the interior of {lean}`W` exactly when $`t < 0`.

In the convention $`\omega = -d\lambda`, where the Liouville field satisfies
$`\iota_Z \omega = -\lambda`, the primitive is $`\alpha = -\lambda`, and $`\Phi` pulls $`-\lambda`
back to $`e^t (-\lambda)|_S`. -/
theorem exists_pos_partialDiffeomorph_mpullback_eq_symplectization [Nonempty S] [CompactSpace S]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε > 0, ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M (⊤ : ℕ∞),
      Φ.source = Ioo (-ε) ε ×ˢ univ ∧ (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, (p.1, ι p.2) ∈ flowDomain Z) ∧
      (∀ p ∈ Φ.source, Φ p ∈ W ↔ p.1 ≤ 0) ∧ (∀ p ∈ Φ.source, Φ p ∈ interior W ↔ p.1 < 0) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ α.val p =
        (SmoothForm.mpullback ι hι α).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ ω.val p =
        mextDeriv (SmoothForm.mpullback ι hι α).symplectization.val p := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hZα : (mextDeriv α.val).interior Z = α.val := by rw [h.mextDeriv_eq, hZ]
  obtain ⟨ε, hε, hD, hinj, hloc⟩ := exists_pos_injOn_flowOf_comp hZs hι hdim hZα
    (h.isContactForm_mpullback hι hιW hιs hdim) hιi
  obtain ⟨Φ, hs, hΦ, hΦα, hΦdα⟩ := exists_partialDiffeomorph_flowOf_comp_of_injOn hZs hι hZα
    (isOpen_Ioo.prod isOpen_univ) hD hinj hloc
  -- On the collar the trajectory of `ι s` is defined, and it crosses the boundary only at `t = 0`.
  have hDs : ∀ p ∈ Φ.source, (p.1, ι p.2) ∈ flowDomain Z := fun p hp ↦ hD (hs ▸ hp)
  refine ⟨ε, hε, Φ, hs, hΦ, hDs, fun p hp ↦ ?_, fun p hp ↦ ?_, hΦα, ?_⟩
  · rw [hΦ]
    exact h.flowOf_mem_iff_of_mem_frontier_of_mem_flowDomain hZ (hιW p.2) (hDs p hp)
  · rw [hΦ]
    exact h.flowOf_mem_interior_iff_of_mem_frontier_of_mem_flowDomain hZ (hιW p.2) (hDs p hp)
  · rwa [← h.mextDeriv_eq]

end IsLiouvilleDomain

end TauCeti
