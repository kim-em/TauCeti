/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Matrix
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Subalgebra
public import TauCeti.Analysis.CStarAlgebra.NuclearlyEmbeddable

set_option doc.verso true

/-!
# Nuclearly embeddable C\*-algebras are exact

A nuclearly embeddable C\*-algebra ({name}`TauCeti.CStarAlgebra.IsNuclearlyEmbeddable`) is
exact ({forward}`TauCeti.CStarAlgebra.IsNuclearlyEmbeddable.isExact`); this is one direction of
the equivalence of exactness and nuclear embeddability (Blackadar IV.3.4.16).

*Proof.* Let $`\pi : A \to B(H)` be a faithful representation that is a point-norm limit of
composites $`\beta_i \circ \alpha_i : A \to M_{n_i} \to B(H)` of completely positive
contractions, let $`J` be a closed ideal of $`B` and let $`x \in A \otimes_{\min} B` lie in the
kernel of $`A \otimes_{\min} B \to A \otimes_{\min} (B/J)`. Tensoring with $`B` preserves the
point-norm convergence ({name}`TauCeti.MinTensorProduct.tendsto_rTensorCP_apply`), so
$`(\beta_i \otimes \mathrm{id})(\alpha_i \otimes \mathrm{id})(x) \to (\pi \otimes \mathrm{id})(x)`.
Each $`(\alpha_i \otimes \mathrm{id})(x)` lies in the kernel of
$`M_{n_i} \otimes_{\min} B \to M_{n_i} \otimes_{\min} (B/J)`, hence in
$`M_{n_i} \otimes_{\min} J` since matrix algebras are exact, and so each
$`(\beta_i \otimes \mathrm{id})(\alpha_i \otimes \mathrm{id})(x)` lies in the closed subspace
$`B(H) \otimes_{\min} J` of $`B(H) \otimes_{\min} B`. Thus
$`(\pi \otimes \mathrm{id})(x) \in B(H) \otimes_{\min} J`, and $`x \in A \otimes_{\min} J` by
{name}`TauCeti.MinTensorProduct.mem_range_map_starAlgHom_of_map_mem`, which identifies
$`(A \otimes_{\min} B) \cap (B(H) \otimes_{\min} J)` with $`A \otimes_{\min} J` for injective
$`\pi`.

## Main statements

* {forward}`TauCeti.CStarAlgebra.IsNuclearlyEmbeddable.isExact`: nuclearly embeddable
  C\*-algebras are exact.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  IV.3.4.16.
-/

public section

open Filter
open scoped CStarAlgebra ComplexOrder Topology

universe w

namespace TauCeti.CStarAlgebra

open CompletelyPositiveMap MinTensorProduct TwoSidedIdeal.Quotient

/-- *Nuclearly embeddable C\*-algebras are exact* (one direction of Blackadar IV.3.4.16). -/
theorem IsNuclearlyEmbeddable.isExact {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [IsNuclearlyEmbeddable A] : IsExact.{w} A := by
  classical
  obtain ⟨H, _, _, _, π, hπ, hnuc⟩ :=
    IsNuclearlyEmbeddable.exists_injective_isNuclearContraction (A := A)
  obtain ⟨n, α, β, hα, hβ, ht⟩ := hnuc.exists_tendsto
  refine isExact_iff.2 fun B _ J _ x hx ↦ mem_range_map_starAlgHom_of_map_mem J hπ ?_
  have hlim : Tendsto (fun i ↦ rTensorCP B ((β i).comp (α i)) x) atTop
      (𝓝 (map π (.id ℂ B) x)) := by
    rw [← rTensorCP_toCompletelyPositiveLinearMap_apply]
    exact tendsto_rTensorCP_apply (fun i a ↦ by simpa [comp_apply] using (hβ i _).trans (hα i a))
      (by simpa using ht) x
  refine (NonUnitalStarAlgHom.isClosed_setRange _).mem_of_tendsto hlim
    (Eventually.of_forall fun i ↦ ?_)
  let M := CStarMatrix (Fin (n i)) (Fin (n i)) ℂ
  have hker : map (.id ℂ M) (mkStarAlgHom J) (rTensorCP B (α i) x) = 0 := by
    rw [map_rTensorCP_apply, hx, map_zero]
  obtain ⟨z, hz⟩ := (IsExact.exact_map (A := M) B J _).1 hker
  refine ⟨rTensorCP J (β i) z, ?_⟩
  rw [map_rTensorCP_apply, hz, rTensorCP_comp, ContinuousLinearMap.comp_apply]

end TauCeti.CStarAlgebra
