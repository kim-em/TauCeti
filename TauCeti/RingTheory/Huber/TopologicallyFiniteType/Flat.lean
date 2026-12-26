/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Coherent

import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Flat.Jacobson
import TauCeti.RingTheory.Flat.LocalCriterion
import scripts.DocRoles

set_option doc.verso true

/-!
# Flatness over algebras topologically of finite presentation

Let $`O` be a complete valuation ring of rank one with pseudouniformiser $`\varpi`
({name}`TauCeti.Huber.IsCompleteRankOneBase` of $`O` and $`\varpi`), not necessarily noetherian.
Let $`A` and $`B` be $`O`-algebras topologically of finite presentation, with $`B` an
$`A`-algebra, and let $`M` be a finitely presented $`B`-module. Bosch–Lütkebohmert's flatness
criterion says that $`M` is flat over $`A` if and only if every reduction $`M / \varpi^n M` is
flat over $`A / \varpi^n A`, and likewise for faithful flatness. It reduces flatness over $`A` to
flatness over the rings $`A / \varpi^n A`, which are finitely presented over $`O / \varpi^n`.
This is how one proves, for instance, that the formal localisations $`A\langle f^{-1}\rangle`,
whose reductions are the ordinary localisations of the rings $`A / \varpi^n A`, are flat over $`A`.

## Main results

* {forward}`TauCeti.Huber.IsTopologicallyFinitePresentation.flat_iff_forall_flat_quotient`: the
  flatness criterion.
* {forward (full := TauCeti.Huber.IsTopologicallyFinitePresentation.faithfullyFlat_iff_forall_faithfullyFlat_quotient)}`IsTopologicallyFinitePresentation.faithfullyFlat_iff_forall_faithfullyFlat_quotient`:
  the faithful-flatness criterion.

## Implementation notes

The flatness criterion is the infinitesimal local flatness criterion
{name}`Module.flat_iff_forall_flat_quotient_pow_of_isHausdorff`, whose two hypotheses replace the
Artin–Rees lemma and Krull's intersection theorem of the noetherian case. The first, that the
$`\varpi`-adic topology of $`A` induces the $`\varpi`-adic topology on each ideal, is Artin–Rees for
algebras topologically of finite presentation
({name}`TauCeti.Huber.IsTopologicallyFinitePresentation.exists_inf_pow_smul_le`). The second asks
that $`J \otimes_{A} M` be $`\varpi`-adically separated for every finitely generated ideal $`J` of
$`A`. Since $`A` is coherent, $`J` is finitely presented; since $`B` is coherent,
$`M \otimes_{A} J \cong M \otimes_{B} (B \otimes_{A} J)` is then a finitely presented $`B`-module
({name}`Module.IsCoherent.tensorProduct_of_left`), and such modules are $`\varpi`-adically complete
({name}`TauCeti.Huber.IsTopologicallyFinitePresentation.isAdicComplete_of_finitePresentation`).
Faithful flatness then follows from faithful flatness modulo $`\varpi`, because $`\varpi` lies in
the Jacobson radical of the $`\varpi`-adically complete ring $`A`
({name}`Module.FaithfullyFlat.of_faithfullyFlat_quotient_smul_top`).

## References

* S. Bosch and W. Lütkebohmert, _Formal and rigid geometry. I. Rigid spaces_, Math. Ann. 295
  (1993), §1, Lemma 1.6, pp. 295–296.
* N. Bourbaki, _Commutative Algebra_, Ch. III, §5, no. 2, Theorem 1.
-/

public section

open TensorProduct

namespace TauCeti.Huber

variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [TopologicalSpace O]
  [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]
  {A : Type*} [CommRing A] [Algebra O A]
  {B : Type*} [CommRing B] [Algebra O B] [Algebra A B] [IsScalarTower O A B]
  {M : Type*} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

include ϖ in
/-- If {lean}`B` is topologically of finite presentation over {lean}`O`, then the tensor product
$`N \otimes_{A} M` of a finitely presented {lean}`A`-module {lean}`N` with a finitely presented
{lean}`B`-module {lean}`M` is {lean}`ϖ`-adically separated. -/
private theorem isHausdorff_tensorProduct (hB : IsTopologicallyFinitePresentation O B)
    [Module.FinitePresentation B M] (N : Type*) [AddCommGroup N] [Module A N]
    [Module.FinitePresentation A N] :
    IsHausdorff (Ideal.span {algebraMap O A ϖ}) (N ⊗[A] M) := by
  -- `B` is coherent, so `M ⊗[A] N ≅ M ⊗[B] (B ⊗[A] N)` is a coherent, hence finitely
  -- presented, `B`-module
  have := hB.isCoherentRing ϖ
  have : Module.IsCoherent B M := IsCoherentRing.isCoherent_of_finitePresentation
  have : Module.IsCoherent B (M ⊗[B] (B ⊗[A] N)) := Module.IsCoherent.tensorProduct_of_left
  have : Module.FinitePresentation B (M ⊗[A] N) :=
    .of_equiv (AlgebraTensorModule.cancelBaseChange A B B M N)
  have hM : IsHausdorff ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A B)) (M ⊗[A] N) := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
    exact (hB.isAdicComplete_of_finitePresentation ϖ).toIsHausdorff
  have := IsHausdorff.map_algebraMap_iff.mp hM
  exact IsHausdorff.of_injective _ (TensorProduct.comm A N M).toLinearMap
    (TensorProduct.comm A N M).injective

include ϖ in
/-- *Bosch–Lütkebohmert's flatness criterion.* Let {lean}`A` and {lean}`B` be algebras topologically
of finite presentation over {lean}`O`, with {lean}`B` an {lean}`A`-algebra, and let {lean}`M` be a
finitely presented {lean}`B`-module. Then {lean}`M` is flat over {lean}`A` if and only if
$`M / \varpi^n M` is flat over $`A / \varpi^n A` for every $`n`. -/
theorem IsTopologicallyFinitePresentation.flat_iff_forall_flat_quotient
    (hA : IsTopologicallyFinitePresentation O A) (hB : IsTopologicallyFinitePresentation O B)
    [Module.FinitePresentation B M] :
    Module.Flat A M ↔ ∀ n, Module.Flat (A ⧸ Ideal.span {algebraMap O A ϖ} ^ n)
      (M ⧸ Ideal.span {algebraMap O A ϖ} ^ n • (⊤ : Submodule A M)) := by
  refine Module.flat_iff_forall_flat_quotient_pow_of_isHausdorff (fun J _ n ↦ ?_) fun J hJ ↦ ?_
  · obtain ⟨k, hk⟩ := hA.exists_inf_pow_smul_le ϖ J
    exact ⟨n + k, by simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hk n⟩
  · have := hA.finitePresentation_of_fg ϖ J hJ
    exact isHausdorff_tensorProduct ϖ hB J

include ϖ in
/-- *Bosch–Lütkebohmert's flatness criterion, faithfully flat form.* Let {lean}`A` and {lean}`B` be
algebras topologically of finite presentation over {lean}`O`, with {lean}`B` an {lean}`A`-algebra,
and let {lean}`M` be a finitely presented {lean}`B`-module. Then {lean}`M` is faithfully flat over
{lean}`A` if and only if $`M / \varpi^n M` is faithfully flat over $`A / \varpi^n A` for every $`n`.
-/
theorem IsTopologicallyFinitePresentation.faithfullyFlat_iff_forall_faithfullyFlat_quotient
    (hA : IsTopologicallyFinitePresentation O A) (hB : IsTopologicallyFinitePresentation O B)
    [Module.FinitePresentation B M] :
    Module.FaithfullyFlat A M ↔ ∀ n, Module.FaithfullyFlat (A ⧸ Ideal.span {algebraMap O A ϖ} ^ n)
      (M ⧸ Ideal.span {algebraMap O A ϖ} ^ n • (⊤ : Submodule A M)) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have : Module.Flat A M :=
    (hA.flat_iff_forall_flat_quotient ϖ hB).mpr fun n ↦ (h n).toFlat
  have := hA.isAdicComplete ϖ
  have := h 1
  rw [pow_one] at this
  exact Module.FaithfullyFlat.of_faithfullyFlat_quotient_smul_top
    ((IsAdicComplete.le_jacobson (Ideal.span {algebraMap O A ϖ})).trans Ideal.jacobson_bot.ge)

end TauCeti.Huber
