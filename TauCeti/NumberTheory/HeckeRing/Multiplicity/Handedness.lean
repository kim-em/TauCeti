/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Inv
public import TauCeti.NumberTheory.HeckeRing.Associativity
import scripts.DocRoles

set_option doc.verso true

/-!
# Right-coset collisions and the handedness of Shimura's multiplicity

{name}`DoubleCoset.multiplicity` applied to Γ₁, Γ₂, Γ₃, g, h, d counts the pairs of representatives
of the _left_-coset decompositions $`\Gamma_1 g \Gamma_2 = \bigsqcup_i \sigma_i g \Gamma_2` and
$`\Gamma_2 h \Gamma_3 = \bigsqcup_j \tau_j h \Gamma_3` whose product lies in the left coset
$`d \Gamma_3`. A slash sum runs instead over the _right_-coset decomposition
$`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 (\delta \tau_v^{-1})`, so composing two slash sums
produces a count of pairs whose product lies in a _right_ coset $`\Gamma_1 d`. This file identifies
the two counts.

Inversion is an anti-automorphism carrying $`\Gamma_1 \delta \Gamma_2` to
$`\Gamma_2 \delta^{-1} \Gamma_1` and right cosets to left cosets, and it carries the product
$`(\delta_1 \tau_v^{-1}) (\delta_2 \sigma_w^{-1})` of two right-coset representatives to
$`(\sigma_w \delta_2^{-1}) (\tau_v \delta_1^{-1})`, which is exactly the product
{name (full := DoubleCoset.multiplicity)}`multiplicity` counts — with the two factors _exchanged_.
So

$`\#\{(v, w) \mid (\delta_1 \tau_v^{-1}) (\delta_2 \sigma_w^{-1}) \in \Gamma_1 d\} = m_{\Gamma_3 \Gamma_2 \Gamma_1}(\delta_2^{-1}, \delta_1^{-1}; d^{-1})`.

The exchange of factors is not an artefact of the proof: it is the same order reversal that makes
the action of a Hecke ring on modular forms an _anti_-homomorphism.

Nothing here mentions a slash action, a weight or
$`\operatorname{GL}(\operatorname{Fin} 2, \mathbb{Q})`: which right cosets the products of
representatives meet is a question about the group alone, so it is answered alongside the rest of
the multiplicity API rather than in a file about modular forms.

## Main results

* {forward}`DoubleCoset.card_pairs_mem_rightCoset_eq_multiplicity`: the right-coset collision count
  of a pair of right-coset decompositions is Shimura's multiplicity, with the factors exchanged and
  the arguments inverted.
* {forward}`DoubleCoset.card_pairs_mem_rightCoset_congr`: that count depends on the target only
  through its double coset — each right coset of a fixed double coset is hit the same number of
  times.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1 (the multiplicity) and §3.4 (the slash sum).
-/

public section

open Subgroup MulOpposite

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- *The right-coset collision count is Shimura's multiplicity.*

$`\delta_1 \tau_v^{-1}` runs over the representatives of the right cosets of
$`\Gamma_1 \delta_1 \Gamma_2` and $`\delta_2 \sigma_w^{-1}` over those of
$`\Gamma_2 \delta_2 \Gamma_3`; the number of pairs whose product lands in the right coset
$`\Gamma_1 d` is the multiplicity of $`d^{-1}` for the _reversed_ triple.

Both the exchange of the two factors and the inversion of all three arguments come from the same
source: inversion is an anti-automorphism, and it is what turns the right-coset index a slash sum
uses into the left-coset index {name}`multiplicity` is defined with. -/
theorem card_pairs_mem_rightCoset_eq_multiplicity (Γ₁ Γ₂ Γ₃ : Subgroup G) (δ₁ δ₂ d : G) :
    Nat.card {p : DecompQuotient Γ₂ Γ₁ δ₁⁻¹ × DecompQuotient Γ₃ Γ₂ δ₂⁻¹ |
        δ₁ * (p.1.out : G)⁻¹ * (δ₂ * (p.2.out : G)⁻¹) ∈ op d • (Γ₁ : Set G)} =
      multiplicity Γ₃ Γ₂ Γ₁ δ₂⁻¹ δ₁⁻¹ d⁻¹ := by
  rw [multiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun p ↦ ?_)
  -- The two predicates say the same thing about `p`: lying in the right coset `Γ₁ d` is, after
  -- inverting, lying in the left coset `d⁻¹ Γ₁`, and `Equiv.prodComm` supplies the exchange of
  -- factors that the same inversion has already performed on the product.
  simp only [mul_assoc, mem_rightCoset_iff, SetLike.mem_coe, Set.mem_ofPred_eq, QuotientGroup.eq,
    mul_inv_rev, inv_inv, Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap]

/-- *Each right coset of a fixed double coset is hit the same number of times.* The right-coset
collision count of {name}`card_pairs_mem_rightCoset_eq_multiplicity` depends on the target {lean}`d`
only through the double coset $`\Gamma_1 d \Gamma_3`.

This is the uniformity that turns the composite of two slash sums into a multiplicity-weighted
sum of slash sums: within one double coset every right coset contributes the same count, so that
count factors out. -/
theorem card_pairs_mem_rightCoset_congr (Γ₁ Γ₂ Γ₃ : Subgroup G) (δ₁ δ₂ : G) {d d' : G}
    (hd : d' ∈ doubleCoset d (Γ₁ : Set G) Γ₃) :
    Nat.card {p : DecompQuotient Γ₂ Γ₁ δ₁⁻¹ × DecompQuotient Γ₃ Γ₂ δ₂⁻¹ |
        δ₁ * (p.1.out : G)⁻¹ * (δ₂ * (p.2.out : G)⁻¹) ∈ op d' • (Γ₁ : Set G)} =
      Nat.card {p : DecompQuotient Γ₂ Γ₁ δ₁⁻¹ × DecompQuotient Γ₃ Γ₂ δ₂⁻¹ |
        δ₁ * (p.1.out : G)⁻¹ * (δ₂ * (p.2.out : G)⁻¹) ∈ op d • (Γ₁ : Set G)} := by
  rw [card_pairs_mem_rightCoset_eq_multiplicity, card_pairs_mem_rightCoset_eq_multiplicity]
  exact multiplicity_doubleCoset_congr _ _ (inv_mem_doubleCoset_inv_iff.mpr hd)

end DoubleCoset
