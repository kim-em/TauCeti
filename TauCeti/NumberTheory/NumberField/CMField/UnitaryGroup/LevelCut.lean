/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import Mathlib.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting a level at one finite place

For a compact open subgroup $`K` of the finite adelic unitary group and an open local
subgroup $`J` at $`w`, impose the additional condition $`g_w \in J` by intersecting $`K` with the
preimage of $`J`. Removing the components on a conjugation-stable set $`S` containing $`w`
then changes the test function at this cut level into the original test function restricted
to $`g_w \in J`, provided the removed components of its support belong to $`K`.

The removal uses the existing {forward_lean (ns := TauCeti.finiteAdelicUnitaryGroup)}`cut` along
$`S^c`; the usual application takes $`S = \{w, \operatorname{conjPlace}(w)\}`. No injectivity on
group-algebra supports is required, so coincident images of distinct supported elements are combined
correctly. This identity is used to compare traces after imposing an auxiliary local level.

## Attribution

The statement follows the source's off-place convolution-indicator lemma in
[grh/src/Lib/Adelic/TraceFormula/OffPlace.lean][OffPlace] of \[ShortProof\], grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0). The proofs use the existing adelic
cut homomorphisms and the abstract convolution-indicator identity.

[OffPlace]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/OffPlace.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField MonoidAlgebra
open scoped NumberField.AdeleRing

open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Removing a place cuts the test function at the auxiliary level.* Remove the components on a
conjugation-stable set {lean}`S` containing {lean}`w` from every group element occurring in
{lean}`a`. If these removed components lie in {lean}`K`, the test function at
$`K \cap \operatorname{proj}_w^{-1}(J)` is the test function at {lean}`K` restricted to
$`g_w \in J`. One may take {lean}`S = {w, conjPlace w}`, also when {lean}`w` is fixed by
conjugation. -/
theorem convIndicator_mapDomain_cut_compl {R : Type*} [Semiring R]
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (w : HeightOneSpectrum (𝓞 E)) (J : OpenSubgroup (GL ι (w.adicCompletion E)))
    (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) (hw : w ∈ S)
    (a : R[finiteAdelicUnitaryGroup E ι])
    (ha : ∀ b ∈ a.coeff.support, cut E ι S hS b ∈ K) :
    ⇑(convIndicator R (K ⊓ J.comap (proj E ι w) (continuous_proj w))
      (hK.inter_right (J.comap (proj E ι w) (continuous_proj w)).isClosed)
      (MonoidAlgebra.mapDomain (cut E ι Sᶜ
        (by rw [Set.preimage_compl, hS])) a) : LocallyConstant _ R) =
      ((proj E ι w) ⁻¹' (J : Set (GL ι (w.adicCompletion E)))).indicator
        (convIndicator R K hK a : LocallyConstant _ R) := by
  have hSc : conjPlace ⁻¹' (Sᶜ : Set (HeightOneSpectrum (𝓞 E))) =
      Sᶜ := by rw [Set.preimage_compl, hS]
  apply convIndicator_mapDomain_eq_indicator K (J.comap (proj E ι w) (continuous_proj w)) hK
  · intro b hb
    have hcoset : b⁻¹ * cut E ι Sᶜ hSc b = (cut E ι S hS b)⁻¹ :=
      inv_mul_eq_of_eq_mul (eq_mul_inv_of_mul_eq (cut_compl_mul_cut hS b))
    rw [hcoset]
    exact K.inv_mem (ha b hb)
  · intro b _
    rw [OpenSubgroup.mem_comap, proj_cut_of_notMem hSc b (by simpa using hw)]
    exact J.one_mem

end TauCeti.finiteAdelicUnitaryGroup
