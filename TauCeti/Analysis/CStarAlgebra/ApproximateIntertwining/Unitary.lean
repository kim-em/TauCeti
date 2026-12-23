/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateIntertwining.Basic
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Sequential
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliott's approximate intertwining from approximate unitary equivalence

Given sequential inductive systems of separable unital C⋆-algebras
$`A_0 \xrightarrow{\alpha_0} A_1 \xrightarrow{\alpha_1} \cdots` and
$`B_0 \xrightarrow{\beta_0} B_1 \xrightarrow{\beta_1} \cdots` together with (possibly non-unital)
stage maps $`\varphi_0(n) : A(n) \to B(n + 1)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) and $`\psi_0(n) : B(n) \to A(n)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) whose triangles $`\psi_0(n + 1) \circ \varphi_0(n)` and
$`\varphi_0(n) \circ \psi_0(n)` are approximately unitarily equivalent to $`\alpha n` and
$`\beta n`, a recursive zig-zag of inner automorphisms replaces $`\varphi_0 n` and $`\psi_0 n` by
unitarily conjugate maps $`\varphi n` and $`\psi n` that form an honest norm-approximate
intertwining ({name (full := TauCeti.IsApproximateIntertwining)}`IsApproximateIntertwining`) on
propagating finite subsets with geometric tolerances $`(1 / 2)^n`. Because postcomposition with any
(even non-unital) $`\star`-homomorphism $`\rho` between unital C⋆-algebras preserves approximate
unitary equivalence via the corner unitization $`\rho u + (1 - \rho 1)`, neither the connecting maps
$`\alpha n`, $`\beta n` nor the stage maps $`\varphi_0 n`, $`\psi_0 n` need be unital.

Passing to sequential colimit cocones into unital C⋆-algebras $`C` and $`D` and using closure of
approximate unitary equivalence under point-norm limits
({name (full := TauCeti.ApproximatelyUnitarilyEquivalent.of_tendsto_left)}`ApproximatelyUnitarilyEquivalent.of_tendsto_left`)
yields
{forward (full := TauCeti.IsApproximateCocone.approximatelyUnitarilyEquivalent_hom_comp)}`IsApproximateCocone.approximatelyUnitarilyEquivalent_hom_comp`
and hence a $`\star`-isomorphism $`\theta : C \simeq_{\star\mathrm{a}[\mathbb{C}]} D` whose stage
restrictions are approximately unitarily equivalent to $`\iota_B(n + 1) \circ \varphi_0(n)` in the
forward direction and $`\iota_A(n) \circ \psi_0(n)` in the backward direction
({forward (full := TauCeti.elliott_intertwining_of_isSeqColimitCocone)}`elliott_intertwining_of_isSeqColimitCocone`),
generalizing the two-algebra theorem {forward}`TauCeti.elliott_intertwining` to sequential colimit
cocones without unitality assumptions on the connecting or stage maps.

## Main results

* {forward}`TauCeti.IsApproximateCocone.approximatelyUnitarilyEquivalent_hom_comp`: when an
  approximate cocone $`\xi` into a unital C⋆-algebra $`D` commutes with $`\alpha` up to approximate
  unitary equivalence, its induced colimit homomorphism satisfies
  $`\operatorname{hom}(hc, h\iota) \circ \iota(n) \approx_u \xi(n)`.
* {forward}`TauCeti.IsApproximateIntertwining.exists_of_approximatelyUnitarilyEquivalent`: recursive
  zig-zag unitary conjugation turning an approximately unitarily commuting diagram of separable
  unital C⋆-systems into an
  {name (full := TauCeti.IsApproximateIntertwining)}`IsApproximateIntertwining` on finite sets with
  geometric tolerances $`(1 / 2)^n`.
* {forward}`TauCeti.elliott_intertwining_of_isSeqColimitCocone`: sequential colimit
  $`\star`-isomorphism $`C \simeq_{\star\mathrm{a}[\mathbb{C}]} D` preserving stagewise approximate
  unitary equivalence in both directions.
* {forward}`TauCeti.elliott_intertwining`: constant-system specialization to a $`\star`-isomorphism
  $`A \simeq_{\star\mathrm{a}[\mathbb{C}]} B` approximately unitarily equivalent to $`\varphi`.

## References

* G. A. Elliott, _On the classification of C⋆-algebras of real rank zero_, J. Reine Angew. Math.
  443 (1993), Theorem 2.2.
* E. Kirchberg and N. C. Phillips, _Embedding of exact C⋆-algebras in the Cuntz algebra O₂_,
  J. Reine Angew. Math. 525 (2000), Lemma 0.6.
* M. Rørdam, _Classification of Nuclear C⋆-Algebras_, Encyclopaedia of Mathematical Sciences 126,
  Springer (2002), §2.3, Theorem 2.3.3 and Corollary 2.3.4.
-/

public section

open Filter Topology
open scoped CStarAlgebra

namespace TauCeti

/-- If an approximate cocone {lean}`ξ` from a sequential C⋆-system $`(A, \alpha)` into a unital
C⋆-algebra {lean}`D` commutes with each connecting map {lean}`α n` up to approximate unitary
equivalence, then the induced colimit $`\star`-homomorphism {lean}`hc.hom hι` restricts on stage
{lean}`n` to a map approximately unitarily equivalent to {lean}`ξ n`. Neither the stages {lean}`A n`
nor the colimit {lean}`C` need be unital or separable. -/
theorem IsApproximateCocone.approximatelyUnitarilyEquivalent_hom_comp
    {A : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)]
    {C D : Type*} [NonUnitalCStarAlgebra C] [CStarAlgebra D]
    {α : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)} {ι : ∀ n, A n →⋆ₙₐ[ℂ] C}
    {ξ : ∀ n, A n →⋆ₙₐ[ℂ] D} {F : ∀ n, Set (A n)} {τ : ℕ → ℝ}
    (hc : IsApproximateCocone α ξ F τ) (hι : IsSeqColimitCocone α ι)
    (hstep : ∀ n, ApproximatelyUnitarilyEquivalent ((ξ (n + 1)).comp (α n)) (ξ n)) (n : ℕ) :
    ApproximatelyUnitarilyEquivalent ((hc.hom hι).comp (ι n)) (ξ n) := by
  have hiter (k : ℕ) : ApproximatelyUnitarilyEquivalent
      ((ξ (n + k)).comp (seqTransHom α (Nat.le_add_right n k))) (ξ n) := by
    induction k with
    | zero =>
      rw [seqTransHom_self, NonUnitalStarAlgHom.comp_id]
      exact .refl _
    | succ k ih =>
      rw [seqTransHom_succ α (Nat.le_add_right n k), ← NonUnitalStarAlgHom.comp_assoc]
      exact ((hstep (n + k)).precomp _).trans ih
  exact ApproximatelyUnitarilyEquivalent.of_tendsto_left
    (Φ := fun k ↦ (ξ (n + k)).comp (seqTransHom α (Nat.le_add_right n k)))
    (Eventually.of_forall hiter) (fun a ↦ hc.tendsto_hom hι n a)

/-- Given sequential systems $`(A, \alpha)` and $`(B, \beta)` of separable unital C⋆-algebras and
stage maps $`\varphi_0(n) : A(n) \to B(n + 1)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) and $`\psi_0(n) : B(n) \to A(n)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) whose triangles commute up to approximate unitary equivalence, a recursive zig-zag of
target unitaries $`u(n) : \operatorname{unitary}(A(n))` and
$`v(n) : \operatorname{unitary}(B(n + 1))` conjugates {lean}`φ₀` and {lean}`ψ₀` into an
{name}`IsApproximateIntertwining` on finite subsets $`F(n)` and $`G(n)` with geometric tolerances
$`(1 / 2)^n` (Rørdam, Theorem 2.3.3). -/
theorem IsApproximateIntertwining.exists_of_approximatelyUnitarilyEquivalent
    {A B : ℕ → Type*} [∀ n, CStarAlgebra (A n)] [∀ n, CStarAlgebra (B n)]
    [∀ n, TopologicalSpace.SeparableSpace (A n)] [∀ n, TopologicalSpace.SeparableSpace (B n)]
    {α : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)} {β : ∀ n, B n →⋆ₙₐ[ℂ] B (n + 1)}
    (φ₀ : ∀ n, A n →⋆ₙₐ[ℂ] B (n + 1)) (ψ₀ : ∀ n, B n →⋆ₙₐ[ℂ] A n)
    (hψφ : ∀ n, ApproximatelyUnitarilyEquivalent ((ψ₀ (n + 1)).comp (φ₀ n)) (α n))
    (hφψ : ∀ n, ApproximatelyUnitarilyEquivalent ((φ₀ n).comp (ψ₀ n)) (β n)) :
    ∃ (u : ∀ n, unitary (A n)) (v : ∀ n, unitary (B (n + 1)))
      (F : ∀ n, Finset (A n)) (G : ∀ n, Finset (B n)),
      IsApproximateIntertwining α β
        (fun n ↦ (Unitary.conjStarAlgAut ℂ (B (n + 1)) (v n)).toNonUnitalStarAlgHom.comp (φ₀ n))
        (fun n ↦ (Unitary.conjStarAlgAut ℂ (A n) (u n)).toNonUnitalStarAlgHom.comp (ψ₀ n))
        (fun n ↦ (F n : Set (A n))) (fun n ↦ (G n : Set (B n)))
        (fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ (1 / 2 : ℝ) ^ n) := by
  obtain ⟨v, u, F, G, hinter⟩ := IsApproximateIntertwining.exists_of_forall_finset_approx
    (A := A) (B := B) (α := α) (β := β)
    (I := fun n ↦ unitary (B (n + 1))) (J := fun n ↦ unitary (A n)) (1 : unitary (A 0))
    (fun n w ↦ (Unitary.conjStarAlgAut ℂ (B (n + 1)) w).toNonUnitalStarAlgHom.comp (φ₀ n))
    (fun n w ↦ (Unitary.conjStarAlgAut ℂ (A n) w).toNonUnitalStarAlgHom.comp (ψ₀ n))
    summable_geometric_two summable_geometric_two
    (fun n w F ↦ by
      obtain ⟨u, hu⟩ := (hψφ n).exists_norm_conjStarAlgAut_comp_sub_lt w F
        (ε := (1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨u, fun a ha ↦ (hu a ha).le⟩)
    (fun n w G ↦ by
      obtain ⟨v, hv⟩ := (hφψ n).exists_norm_conjStarAlgAut_comp_sub_lt w G
        (ε := (1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨v, fun b hb ↦ (hv b hb).le⟩)
  exact ⟨u, v, F, G, hinter⟩

section ColimitIntertwining

/-- Elliott's approximate-intertwining theorem for sequential colimit cocones of separable unital
C⋆-algebras into unital C⋆-algebras {lean}`C` and {lean}`D` (Rørdam, Theorem 2.3.3 and Corollary
2.3.4): if stage maps $`\varphi_0(n) : A(n) \to B(n + 1)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) and $`\psi_0(n) : B(n) \to A(n)` (a non-unital $`\star`-homomorphism over
$`\mathbb{C}`) satisfy $`\psi_0(n + 1) \circ \varphi_0(n) \approx_u \alpha(n)` and
$`\varphi_0(n) \circ \psi_0(n) \approx_u \beta(n)`, then there exists a $`\star`-isomorphism
$`\theta : C \simeq_{\star\mathrm{a}[\mathbb{C}]} D` whose stage restrictions are approximately
unitarily equivalent to $`\iota_B(n + 1) \circ \varphi_0(n)` and $`\iota_A(n) \circ \psi_0(n)` for
every $`n`. -/
theorem elliott_intertwining_of_isSeqColimitCocone
    {A B : ℕ → Type*} [∀ n, CStarAlgebra (A n)] [∀ n, CStarAlgebra (B n)]
    [∀ n, TopologicalSpace.SeparableSpace (A n)] [∀ n, TopologicalSpace.SeparableSpace (B n)]
    {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    {α : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)} {β : ∀ n, B n →⋆ₙₐ[ℂ] B (n + 1)}
    {ιA : ∀ n, A n →⋆ₙₐ[ℂ] C} {ιB : ∀ n, B n →⋆ₙₐ[ℂ] D}
    (hιA : IsSeqColimitCocone α ιA) (hιB : IsSeqColimitCocone β ιB)
    (φ₀ : ∀ n, A n →⋆ₙₐ[ℂ] B (n + 1)) (ψ₀ : ∀ n, B n →⋆ₙₐ[ℂ] A n)
    (hψφ : ∀ n, ApproximatelyUnitarilyEquivalent ((ψ₀ (n + 1)).comp (φ₀ n)) (α n))
    (hφψ : ∀ n, ApproximatelyUnitarilyEquivalent ((φ₀ n).comp (ψ₀ n)) (β n)) :
    ∃ θ : C ≃⋆ₐ[ℂ] D,
      (∀ n, ApproximatelyUnitarilyEquivalent
        (θ.toNonUnitalStarAlgHom.comp (ιA n)) ((ιB (n + 1)).comp (φ₀ n))) ∧
      (∀ n, ApproximatelyUnitarilyEquivalent
        (θ.symm.toNonUnitalStarAlgHom.comp (ιB n)) ((ιA n).comp (ψ₀ n))) := by
  obtain ⟨u, v, F, G, hinter⟩ :=
    IsApproximateIntertwining.exists_of_approximatelyUnitarilyEquivalent φ₀ ψ₀ hψφ hφψ
  let θ := hinter.equiv hιA hιB
  have hconj (m : ℕ) : ApproximatelyUnitarilyEquivalent
      ((ιB (m + 1)).comp
        ((Unitary.conjStarAlgAut ℂ (B (m + 1)) (v m)).toNonUnitalStarAlgHom.comp (φ₀ m)))
      ((ιB (m + 1)).comp (φ₀ m)) :=
    (ApproximatelyUnitarilyEquivalent.conjStarAlgAut_comp (v m) (φ₀ m)).postcomp
      (ιB (m + 1))
  have hstep₀ (m : ℕ) : ApproximatelyUnitarilyEquivalent
      (((ιB (m + 2)).comp (φ₀ (m + 1))).comp (α m)) ((ιB (m + 1)).comp (φ₀ m)) := by
    have h₁ := (hψφ m).symm.postcomp (φ₀ (m + 1))
    have h₂ := (hφψ (m + 1)).precomp (φ₀ m)
    rw [NonUnitalStarAlgHom.comp_assoc] at h₂
    have h₃ := (h₁.trans h₂).postcomp (ιB (m + 2))
    rwa [← NonUnitalStarAlgHom.comp_assoc, ← NonUnitalStarAlgHom.comp_assoc,
      hιB.comp_eq (m + 1)] at h₃
  have hθ (n : ℕ) : ApproximatelyUnitarilyEquivalent
      (θ.toNonUnitalStarAlgHom.comp (ιA n)) ((ιB (n + 1)).comp (φ₀ n)) := by
    rw [hinter.toNonUnitalStarAlgHom_equiv]
    refine ((hinter.isApproximateCocone_forward hιB).approximatelyUnitarilyEquivalent_hom_comp
      hιA (fun m ↦ ?_) n).trans (hconj n)
    exact ((hconj (m + 1)).precomp (α m)).trans ((hstep₀ m).trans (hconj m).symm)
  refine ⟨θ, hθ, fun n ↦ θ.approximatelyUnitarilyEquivalent_symm_comp_iff.mpr ?_⟩
  rw [← NonUnitalStarAlgHom.comp_assoc, ← hιB.comp_eq n]
  exact ((hθ n).precomp (ψ₀ n)).trans ((hφψ n).postcomp (ιB (n + 1)))

/-- *Elliott's approximate intertwining theorem.* Let {lean}`A` and {lean}`B` be separable unital
C⋆-algebras and $`\varphi : A \to B`, $`\psi : B \to A` be $`\star`-homomorphisms such that
$`\psi \circ \varphi` is approximately unitarily equivalent to the identity of {lean}`A` and
$`\varphi \circ \psi` to the identity of {lean}`B`, with implementing unitaries in {lean}`A` and in
{lean}`B` respectively. Then there is a $`\star`-isomorphism $`A \simeq B` approximately unitarily
equivalent to {lean}`φ`. The hypotheses force {lean}`φ` and {lean}`ψ` to be unital
({name}`ApproximatelyUnitarilyEquivalent.map_one_of_comp`). -/
theorem elliott_intertwining {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace B]
    {φ : A →⋆ₙₐ[ℂ] B} {ψ : B →⋆ₙₐ[ℂ] A}
    (hψφ : ApproximatelyUnitarilyEquivalent (ψ.comp φ) (NonUnitalStarAlgHom.id ℂ A))
    (hφψ : ApproximatelyUnitarilyEquivalent (φ.comp ψ) (NonUnitalStarAlgHom.id ℂ B)) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, ApproximatelyUnitarilyEquivalent θ.toNonUnitalStarAlgHom φ := by
  obtain ⟨θ, hθ, -⟩ := elliott_intertwining_of_isSeqColimitCocone
    (IsSeqColimitCocone.const A) (IsSeqColimitCocone.const B)
    (fun _ ↦ φ) (fun _ ↦ ψ) (fun _ ↦ hψφ) (fun _ ↦ hφψ)
  refine ⟨θ, ?_⟩
  simpa only [NonUnitalStarAlgHom.comp_id, NonUnitalStarAlgHom.id_comp] using hθ 0

end ColimitIntertwining

end TauCeti
