/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclically monotone sets are subdifferentials of convex functions

Let $`E` and $`F` be real vector spaces paired by $`B`, an $`\mathbb{R}`-linear map from $`E` to the
$`\mathbb{R}`-linear maps from $`F` to $`\mathbb{R}`, written $`\langle x, y\rangle = B(x, y)`. A
set $`\Gamma \subseteq E \times F` is _cyclically monotone_ when for all finitely many points
$`(x_i, y_i)` of $`\Gamma` and every permutation $`\sigma`,

$`\sum_i \langle x_i, y_{\sigma(i)}\rangle \le \sum_i \langle x_i, y_i\rangle`.

Rockafellar's theorem says that these are exactly the subsets of the graph of the subdifferential
$`\partial f` of a proper lower-semicontinuous convex function $`f : E \to \operatorname{EReal}`.
This file proves the algebraic form of that statement on a bare dual pair: a set is cyclically
monotone exactly when it lies in the subdifferential graph of a Legendre–Fenchel conjugate
$`f = g^\star`. Such a conjugate is convex, and it is lower semicontinuous for every topology on
$`E` compatible with the pairing. When the set is nonempty, $`f` is moreover proper: it is never
{lean}`(⊥ : EReal)` ({name}`TauCeti.apply_ne_bot_of_mem_subdifferential`) and it is finite at the
first coordinate of every point of the set
({name}`TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq`). The converse description of
closed proper convex functions as conjugates is the Fenchel–Moreau theorem, which needs a separation
theorem and is not part of this file.

Cyclical monotonicity for the pairing is $`c`-cyclical monotonicity for the transport cost
$`c(x, y) = -\langle x, y\rangle` ({module}`TauCeti.MeasureTheory.OptimalTransport.Cost.Pairing`),
whose $`c`-transform dictionary in
{module}`TauCeti.MeasureTheory.OptimalTransport.CTransform.Pairing` is the Legendre–Fenchel
vocabulary with the signs reversed.

## Main statements

* {forward}`TauCeti.isCyclicallyMonotone_pairingCost_subdifferential` — the graph of the
  subdifferential of any extended-real function is cyclically monotone;
* {forward}`TauCeti.IsCyclicallyMonotone.exists_fenchelConjugate_subset_subdifferential` —
  *Rockafellar's theorem*: a cyclically monotone set lies in the graph of the subdifferential
  of a Legendre–Fenchel conjugate, and
  {forward}`TauCeti.isCyclicallyMonotone_pairingCost_iff_exists_fenchelConjugate`, the resulting
  characterisation.

## References

* R. T. Rockafellar, _Characterization of the subdifferentials of convex functions_, Pacific J.
  Math. 17 (1966), 497--510, Theorem 1.
* R. T. Rockafellar, _Convex Analysis_, Princeton Mathematical Series 28, 1970, Theorem 24.8.
* C. Villani, _Topics in Optimal Transportation_, Graduate Studies in Mathematics 58, 2003,
  Theorem 2.27.
-/

public section

noncomputable section

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The graph of the subdifferential of any extended-real function is cyclically monotone. -/
theorem isCyclicallyMonotone_pairingCost_subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (f : E → EReal) :
    IsCyclicallyMonotone (pairingCost B) {p | p.2 ∈ subdifferential B f p.1} := by
  simpa only [cSuperdifferential_pairingCost, neg_neg] using
    isCyclicallyMonotone_cSuperdifferential (pairingCost B) fun x => -f x

variable {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {Γ : Set (E × F)}

/-- *Rockafellar's theorem.* A cyclically monotone set lies in the graph of the subdifferential of a
Legendre–Fenchel conjugate $`g^\star`, hence of a convex function that is lower semicontinuous for
every topology compatible with the pairing, and is never {lean}`(⊥ : EReal)` as soon as the set is
nonempty ({name}`TauCeti.apply_ne_bot_of_mem_subdifferential`). -/
theorem IsCyclicallyMonotone.exists_fenchelConjugate_subset_subdifferential
    (hΓ : IsCyclicallyMonotone (pairingCost B) Γ) :
    ∃ g : F → EReal, Γ ⊆ {p | p.2 ∈ subdifferential B (fenchelConjugate B.flip g) p.1} := by
  obtain ⟨φ, hφ, hsub⟩ := hΓ.exists_isCConcave_subset_cSuperdifferential
  obtain ⟨g, hg⟩ := (isCConcave_pairingCost_iff B φ).1 hφ
  refine ⟨g, ?_⟩
  rwa [cSuperdifferential_pairingCost, hg] at hsub

/-- *Cyclically monotone sets are exactly the subsets of subdifferential graphs of
Legendre–Fenchel conjugates.* Every such conjugate is convex and lower semicontinuous for every
topology on {lean}`E` compatible with the pairing. -/
theorem isCyclicallyMonotone_pairingCost_iff_exists_fenchelConjugate
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Γ : Set (E × F)) :
    IsCyclicallyMonotone (pairingCost B) Γ ↔
      ∃ g : F → EReal, Γ ⊆ {p | p.2 ∈ subdifferential B (fenchelConjugate B.flip g) p.1} :=
  ⟨fun hΓ => hΓ.exists_fenchelConjugate_subset_subdifferential,
    fun ⟨_, h⟩ => (isCyclicallyMonotone_pairingCost_subdifferential B _).mono h⟩

end TauCeti

end

end
