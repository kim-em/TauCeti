/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.GraphClass
public import TauCeti.ModelTheory.RelationalConfiguration.NotBorel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Friedman–Stanley obstruction to Borel completeness

Let $`K` be a set of codes of countable structures in a countable relational language, not assumed
Borel or isomorphism invariant, and let $`\rho` assign an ordinal to every code. Write
$`K_{\alpha} = K \cap \{c \mid \rho(c) \le \alpha\}`. If isomorphism on each $`K_{\alpha}` with
$`\alpha < \omega_1` is Borel (for the product of the subtype σ-algebras), and $`\rho` is bounded
below $`\omega_1` on every analytic subset of $`K`, then $`K` is not Borel complete
({forward}`TauCeti.RelationalConfiguration.not_borelComplete_of_rank_bounded`).

The proof follows Friedman and Stanley: a Borel reduction of isomorphism of countable graphs to
isomorphism on $`K` has analytic image, contained in some $`K_{\alpha}`, so it reduces isomorphism
of countable graphs to isomorphism on $`K_{\alpha}`, which would make the former Borel
({name}`TauCeti.RelationalConfiguration.not_measurableSet_classIso_of_borelComplete` for
{name}`TauCeti.RelationalConfiguration.graphClass`).

## Main results

* {forward}`TauCeti.RelationalConfiguration.not_borelComplete_of_rank_bounded`: a class with a rank
  bounded on analytic subsets and Borel isomorphism on each level is not Borel complete.

## References

* H. Friedman and L. Stanley, *A Borel reducibility theory for classes of countable
  structures*, J. Symbolic Logic 54 (1989), §4.
* G. Hjorth and A. S. Kechris, *Borel equivalence relations and classifications of countable
  models*, Ann. Pure Appl. Logic 82 (1996), §§4–5.
-/

public section

open FirstOrder Language MeasureTheory Ordinal Set

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- *The Friedman–Stanley obstruction.* Let {lean}`K` be any set of codes and {lean}`ρ` any
ordinal-valued function on codes, and write $`K_{\alpha} = K \cap \{c \mid \rho(c) \le \alpha\}`. If
(a) for every $`\alpha < \omega_1` the set of pairs of $`K_{\alpha} \times K_{\alpha}` with
isomorphic entries is measurable for the product of the subtype σ-algebras, and (b) {lean}`ρ` is
bounded by some $`\alpha < \omega_1` on every analytic subset of {lean}`K`, then {lean}`K` is not
Borel complete. -/
theorem not_borelComplete_of_rank_bounded {K : Set (RelationalConfiguration L ℕ)}
    (ρ : RelationalConfiguration L ℕ → Ordinal.{0})
    (ha : ∀ α < ω₁, MeasurableSet {p : ↥(K ∩ {c | ρ c ≤ α}) × ↥(K ∩ {c | ρ c ≤ α}) |
      classIso (K ∩ {c | ρ c ≤ α}) p.1 p.2})
    (hb : ∀ A ⊆ K, AnalyticSet A → ∃ α < ω₁, ∀ c ∈ A, ρ c ≤ α) :
    ¬ BorelComplete K := by
  intro hK
  obtain ⟨f, hf, hfiso⟩ := Setoid.borelReducible_iff.1 <|
    hK.borelReducible measurableSet_graphClass isomorphismInvariant_graphClass
  -- the image of the reduction is analytic, as the image of the Polish space `graphClass`
  have : PolishSpace graphClass := isClosed_graphClass.polishSpace
  have hA : AnalyticSet (range fun x ↦ (f x : RelationalConfiguration L ℕ)) := by
    rw [← image_univ]
    exact MeasurableSet.univ.analyticSet_image (measurable_subtypeVal.comp hf)
  obtain ⟨α, hα, hρ⟩ := hb _ (by rintro _ ⟨x, rfl⟩; exact (f x).property) hA
  -- so the reduction lands in the level `K_α`, whose isomorphism relation is Borel
  let f' : graphClass → ↥(K ∩ {c | ρ c ≤ α}) := fun x ↦ ⟨f x, (f x).property, hρ _ ⟨x, rfl⟩⟩
  refine not_borelReducible_classIso_of_borelComplete borelComplete_graphClass (ha α hα)
    (Setoid.borelReducible_iff.2 ⟨f', (measurable_subtypeVal.comp hf).subtype_mk, fun x y ↦ ?_⟩)
  -- isomorphism on `K_α` and on `K` are both isomorphism of the underlying codes
  simpa only [classIso_apply] using hfiso x y

end TauCeti.RelationalConfiguration
