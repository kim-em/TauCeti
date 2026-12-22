/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Homology
public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn
import scripts.DocRoles

set_option doc.verso true

/-!
# The component at a generator of top index under a continuation map through a bimodule

Let $`\nu` be a continuation cocycle through a DG $`(\mathcal{A}, \mathcal{B})`-bimodule $`N`
({name}`TauCeti.BimoduleContinuationCocycle`) from a twisting cocycle $`m_P` over $`\mathcal{A}` to
a twisting cocycle $`m_Q` over $`\mathcal{B}`, whose generators all have index at most $`q + 1`. For
a DG right module $`\mathcal{M}` over $`\mathcal{A}`, its continuation map goes from the twisted
complex $`\mathcal{M} \otimes \langle P\rangle` to the twisted complex
$`(\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q\rangle`, so the coefficients change. This
file computes the component at a generator of top index
({name}`TauCeti.TwistingCocycle.topComponentCohomology`) of the image of a class.

Suppose that $`\nu` has no entries strictly increasing the index, as every continuation cocycle
through a bimodule concentrated in cohomological degrees $`\le 0` between twisting cocycles on the
same generators with the same index does
({name (scope := "TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.QuasiIso")}`TauCeti.BimoduleContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`).
Then the entries of $`\nu` between generators of equal index are cycles of $`N`
({name}`TauCeti.BimoduleContinuationCocycle.differential_ν_eq_zero_of_eq`), so that tensoring with
such an entry, $`m \mapsto m \otimes \nu x y`, induces a map
$`H(\mathcal{M}) \to H(\mathcal{M} \otimes_{\mathcal{A}} N)` on cohomology, read on the homology of
the differentials ({name}`TauCeti.BalancedTensorProduct.mk_flip_comp_differential`,
{name}`LinearMap.homologyMap`). The component at a generator $`y` of top index of the image of a
class is the sum, over the generators $`x` of top index, of its component at $`x` tensored with
$`\nu x y`
({forward (full := TauCeti.BimoduleContinuationCocycle.cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom)}`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom`,
in the namespace {name}`TauCeti.BimoduleContinuationCocycle`): the entries from generators of lower
index raise the index and vanish. When a single generator $`x` has a nonzero entry into $`y`, the
component at $`y` is the component at $`x` tensored with $`\nu x y`
({forward (full := TauCeti.BimoduleContinuationCocycle.cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne)}`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne`,
in the namespace {name}`TauCeti.BimoduleContinuationCocycle`). For the chain bimodule of Moore paths
and the point chain $`[\delta]` of a Moore path $`\delta`, the map induced by
$`m \mapsto m \otimes [\delta]` is the change of basepoint isomorphism
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.Monodromy")}`TauCeti.tensorPathChainPointCohomologyEquiv`.

## Main results

In the namespace {name}`TauCeti.BimoduleContinuationCocycle`:

* {forward (full := TauCeti.BimoduleContinuationCocycle.cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom)}`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom`:
  under a continuation map through $`N`, the components at the generators of top index transform by
  tensoring with the entries between them.
* {forward (full := TauCeti.BimoduleContinuationCocycle.cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne)}`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne`:
  the component at $`y` when a single generator has a nonzero entry into $`y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (continuation maps).
-/

public section

open CategoryTheory HomologicalComplex

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

/-! ### The component at a generator of top index -/

namespace BimoduleContinuationCocycle

variable {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {ν : BimoduleContinuationCocycle mP mQ N}

variable {q : ℤ} (hq : ∀ x, ind x ≤ q + 1)
  (hqQ : ∀ y, indQ y ≤ q + 1) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)
  (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

include hq hν in
/-- *The component at a generator of top index under a continuation map through {lean}`N`.* Let
{name}`ν` be a continuation cocycle through {lean}`N` with no entries strictly increasing the index,
between twisting cocycles whose generators have index at most $`q + 1`. Then the component at a
generator {lean}`y` of top index of the image of a class under the continuation map, in
$`H(\mathcal{M} \otimes_{\mathcal{A}} N)`, is the sum, over the generators $`x` of top index, of its
component at $`x` tensored with the cycle $`\nu x y`. Both sides are read in the homology of the
differentials ({name}`TauCeti.IsDGRightModule.cohomologyEquivHomology`), since
$`m \mapsto m \otimes \nu x y` is only linear over the ground ring. -/
theorem cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom
    (y : {y // indQ y = q + 1}) {k : ℤ}
    (α : (mP.twistedCochainComplex M.differential M.isDGRightModule).homology k) :
    (tensorBimoduleObj M N).isDGRightModule.cohomologyEquivHomology
        (mQ.topComponentCohomology (tensorBimoduleObj M N).differential
          (tensorBimoduleObj M N).isDGRightModule hqQ y k
          ((homologyMap (ν.continuationHom M) k).hom α)) =
      ∑ x : {x // ind x = q + 1},
        LinearMap.homologyMap ((BalancedTensorProduct.mk R A).flip (ν.ν x y))
          M.isDGRightModule.comp_self_eq_zero
          (tensorBimoduleObj M N).isDGRightModule.comp_self_eq_zero
          (mk_flip_comp_differential
            (ν.differential_ν_eq_zero_of_eq hν (x.property.trans y.property.symm)))
          (M.isDGRightModule.cohomologyEquivHomology
            (mP.topComponentCohomology M.differential M.isDGRightModule hq x k α)) := by
  obtain ⟨g, hg, rfl⟩ := (mP.twistedCochainComplex M.differential
    M.isDGRightModule).exists_homologyπ_moduleCatCyclesMk_eq (k + 1) (by simp) α
  rw [homologyMap_homologyπ_moduleCatCyclesMk, TwistingCocycle.topComponentCohomology_homologyπ,
    IsDGRightModule.cohomologyEquivHomology_mk]
  simp only [TwistingCocycle.topComponentCohomology_homologyπ,
    IsDGRightModule.cohomologyEquivHomology_mk, LinearMap.homologyMap_mk]
  simp only [← Submodule.mkQ_apply, ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  simp only [LinearMap.flip_apply, mk_apply]
  rw [congrFun (continuationHom_f_apply M ν k g) y, bimoduleContinuationMap_apply]
  -- Only the generators of top index contribute: below it, `ν x y` raises the index.
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ ind x = q + 1), add_eq_left]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hν x.val y.val ((lt_of_le_of_ne (hq x.val) x.property).trans_eq y.property.symm),
    tmul_zero]

include hq hν in
/-- *The component at a generator of top index under a continuation map through {lean}`N`, from a
single generator.* If {lean}`x` is the only generator of top index of {lean}`mP` with a nonzero
entry $`\nu x y`, the component at {lean}`y` of the image of a class under the continuation map is
its component at {lean}`x` tensored with the cycle $`\nu x y`, read in the homology of the
differentials. -/
theorem cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    (x : {x // ind x = q + 1}) (y : {y // indQ y = q + 1})
    (hx : ∀ x' : {x // ind x = q + 1}, x' ≠ x → ν.ν x' y = 0) {k : ℤ}
    (α : (mP.twistedCochainComplex M.differential M.isDGRightModule).homology k) :
    (tensorBimoduleObj M N).isDGRightModule.cohomologyEquivHomology
        (mQ.topComponentCohomology (tensorBimoduleObj M N).differential
          (tensorBimoduleObj M N).isDGRightModule hqQ y k
          ((homologyMap (ν.continuationHom M) k).hom α)) =
      LinearMap.homologyMap ((BalancedTensorProduct.mk R A).flip (ν.ν x y))
        M.isDGRightModule.comp_self_eq_zero
        (tensorBimoduleObj M N).isDGRightModule.comp_self_eq_zero
        (mk_flip_comp_differential
          (ν.differential_ν_eq_zero_of_eq hν (x.property.trans y.property.symm)))
        (M.isDGRightModule.cohomologyEquivHomology
          (mP.topComponentCohomology M.differential M.isDGRightModule hq x k α)) := by
  rw [cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom hq hqQ hν,
    Finset.sum_eq_single x _ (by simp)]
  intro x' _ hne
  -- Tensoring with the zero entry induces zero.
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (M.isDGRightModule.cohomologyEquivHomology
      (mP.topComponentCohomology M.differential M.isDGRightModule hq x' k α))
  rw [← hz, LinearMap.homologyMap_mk, ← Submodule.Quotient.mk_zero]
  congr 1
  refine Subtype.ext ?_
  simp [hx x' hne]

end BimoduleContinuationCocycle

end TauCeti
