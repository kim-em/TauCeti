/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.Operator
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.PrincipalLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators of $`\operatorname{GL}_n(E_w)` on the vectors fixed by a principal level of
similitudes

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, $`G_f = U(1_n)(\mathbb{A}_f)` the finite
adelic unitary group, $`GU \subseteq \operatorname{GL}_n(\mathbb{A}_f)` the unitary similitudes with
rational multipliers and
$`K(\mathfrak{N}) = GU \cap \{g \in \operatorname{GL}_n(\hat{\mathcal{O}}) : g \equiv 1 \bmod \mathfrak{N}\hat{\mathcal{O}}\}`
the principal level of an ideal $`\mathfrak{N}` of $`\mathcal{O} E`
({name}`TauCeti.similitudePrincipalLevel`). Let $`w` be a split finite place of $`E`,
$`\operatorname{conj}(w) \ne w`, and $`j_w : \operatorname{GL}_n(E_w) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`) the homomorphism with component
$`(h^T)^{-1}` at $`w`, the conjugate of $`h` at $`\operatorname{conj}(w)` and $`1` elsewhere; it is
$`j_w(h) = \iota_w((h^T)^{-1})` for the embedding $`\iota_w`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) with component $`g` at $`w`.

* If $`\mathfrak{N}` lies in neither $`w` nor $`\operatorname{conj}(w)`, then $`j_w` maps
  $`\operatorname{GL}_n(\mathcal{O}_w)` into $`K(\mathfrak{N})`, since the spherical subgroup at
  $`w` lies in the principal level of $`\mathfrak{N}`
  ({name}`TauCeti.sphericalSubgroup_le_principalUnitaryLevel`).
* Hence the $`K(\mathfrak{N})`-fixed vectors of a representation $`\rho` of
  $`\operatorname{GL}_n(\mathbb{A}_f)` are fixed by $`j_w(\operatorname{GL}_n(\mathcal{O}_w))`, and
  on them the Hecke operator
  $`[\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)]` of
  $`\operatorname{GL}_n(E_w)`, $`\eta_j = \operatorname{diag}(\varpi_w(1_j), 1_{n - j})`, acting
  through $`j_w`, is the action of the element $`\sum_{\dim U = j} [j_w(\gamma_U^T)]` of the group
  ring $`S[\operatorname{GL}_n(\mathbb{A}_f)]` over a coefficient semiring $`S`, where
  $`\gamma_U \in \operatorname{GL}_n(E_w)` is the image of an integral matrix $`A` with
  $`A B = \varpi_w 1` for an integral $`B` and with $`\ker \bar{A} = U \subseteq k_w^n`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_mem_similitudePrincipalLevel`:
  $`j_w(\operatorname{GL}_n(\mathcal{O}_w)) \subseteq K(\mathfrak{N})` when
  $`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`.
* {forward}`Representation.mem_weightSpace_comp_dualOfSplitPlace`: when
  $`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`,
  $`K(\mathfrak{N})`-fixed vectors are fixed by $`j_w(\operatorname{GL}_n(\mathcal{O}_w))`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.asAlgebraHom_sum_dualOfSplitPlace_apply`: when
  $`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`, on
  $`K(\mathfrak{N})`-fixed vectors $`\sum_{\dim U = j} [j_w(\gamma_U^T)]` acts as the Hecke operator
  of $`\eta_j` through $`j_w`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from the source's lemma that level-space vectors are fixed by the split-place conjugate
embedding at a safe place, the source's lemma on the algebra-homomorphism action of the Hecke sum
and the source's lemma on the dual component of the split-place conjugate embedding in
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField HeckeRing.GLn Module
  IsLocalRing
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

namespace TauCeti.finiteAdelicUnitaryGroup

variable (hw : w.conjPlace ≠ w)

/-- *$`j_w(\operatorname{GL}_n(\mathcal{O}_w)) \subseteq K(\mathfrak{N})`* for an ideal {lean}`𝔑`
contained in neither {lean}`w` nor $`\operatorname{conj}(w)`. -/
theorem dualOfSplitPlace_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {h : GL ι (w.adicCompletion E)}
    (hh : h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι 𝔑 := by
  have hK : dualOfSplitPlace E ι w hw h ∈ principalUnitaryLevel E ι 𝔑 :=
    sphericalSubgroup_le_principalUnitaryLevel hw h𝔑 h𝔑'
      ((dualOfSplitPlace_mem_sphericalSubgroup_iff hw).2 hh)
  rwa [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf] at hK

end TauCeti.finiteAdelicUnitaryGroup

namespace Representation

open TauCeti TauCeti.finiteAdelicUnitaryGroup

/-- *$`K(\mathfrak{N})`-fixed vectors are fixed by $`j_w(\operatorname{GL}_n(\mathcal{O}_w))`* when
$`\mathfrak{N} \not\subseteq w` and $`\mathfrak{N} \not\subseteq \operatorname{conj}(w)`: in a
representation {lean}`ρ` of $`\operatorname{GL}_n(\mathbb{A}_f)`, a vector fixed by
$`K(\mathfrak{N})` is fixed by $`\operatorname{GL}_n(\mathcal{O}_w)` acting through $`j_w`. -/
theorem mem_weightSpace_comp_dualOfSplitPlace {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] (ρ : Representation S (GL ι 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E ι 𝔑).subtype) 1) :
    v ∈ weightSpace
      ((ρ.comp ((finiteAdelicUnitaryGroup E ι).subtype.comp (dualOfSplitPlace E ι w hw))).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).subtype) 1 := by
  rw [mem_weightSpace]
  intro k
  simpa using mem_weightSpace.1 hv
    ⟨_, dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' k.property⟩

end Representation

namespace TauCeti.finiteAdelicUnitaryGroup

variable (hw : w.conjPlace ≠ w)

/-- *The Hecke operators of $`\operatorname{GL}_n(E_w)` on $`K(\mathfrak{N})`-fixed vectors, through
the group ring.* Let {lean}`𝔑` be contained in neither {lean}`w` nor $`\operatorname{conj}(w)`,
{lean}`ϖ` a uniformizer of $`\mathcal{O}_w` with image {lean}`π`, $`j \le n`, {lean}`s` the set of
{lean}`j`-dimensional subspaces $`U` of $`k_w^n`, and for $`U \in s` let
$`\gamma_U \in \operatorname{GL}_n(E_w)` be the image of an integral matrix $`A` with
$`A B = \varpi 1` for an integral $`B`, such that the reduction of $`A` has kernel $`U`. On a
$`K(\mathfrak{N})`-fixed vector {lean}`v` of a representation {lean}`ρ` of
$`\operatorname{GL}_n(\mathbb{A}_f)` over a coefficient semiring {lean}`S`, the element
$`\sum_{U \in s} [j_w(\gamma_U^T)]` of the group ring acts as the Hecke operator
$`[\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)]` of
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n - j})` for $`\rho \circ j_w`. -/
theorem asAlgebraHom_sum_dualOfSplitPlace_apply {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] {n : ℕ} (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (∑ U ∈ s, MonoidAlgebra.of S _ (dualOfSplitPlace E (Fin n) w hw
        (GeneralLinearGroup.transposeMulEquiv _ (γ U)).unop : GL (Fin n) 𝔸ᶠ[E])) v =
      Representation.doubleCosetOperator
        (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
          (dualOfSplitPlace E (Fin n) w hw)))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j) v := by
  rw [doubleCosetOperator_minusculeDiag_apply_eq_sum hϖ hπ hj s hs γ hγ _
    (ρ.mem_weightSpace_comp_dualOfSplitPlace hw h𝔑 h𝔑' hv), map_sum, LinearMap.sum_apply]
  simp

end TauCeti.finiteAdelicUnitaryGroup
