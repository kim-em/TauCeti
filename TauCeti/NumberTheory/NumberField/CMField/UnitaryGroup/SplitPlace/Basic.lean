/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite adelic unitary group at a split place

Let $`E` be a CM field with finite adeles $`\mathbb{A}_f`, and $`G_f = U(1_n)(\mathbb{A}_f)` its
finite adelic unitary group ({name}`TauCeti.finiteAdelicUnitaryGroup`). A finite place $`w` of $`E`
is *split* when its conjugate place $`\operatorname{conj}(w)`
({name}`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is different from $`w`, that is when the
place of the maximal totally real subfield below $`w` splits in $`E`. The components of $`g \in G_f`
at $`w` and $`\operatorname{conj}(w)` determine each other
({name}`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace`), and at a split place the component at
$`w` alone is unconstrained: this file constructs the homomorphism

$`\iota_w : \operatorname{GL}_n(E_w) \to G_f`,

whose value at $`g` has component $`g` at $`w`, the inverse transpose $`(\sigma(g)^{-1})^T` of the
conjugate $`\sigma(g)` of $`g` at $`\operatorname{conj}(w)`
($`\sigma : E_w \simeq E_{\operatorname{conj}(w)}` the isomorphism extending the conjugation of
$`E`), and $`1` at every other place. With $`y \in \operatorname{GL}_n(\mathbb{A}_f)` the element
with component $`g` at $`w` and $`1` elsewhere
({name}`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`), it is $`\iota_w(g) = y (y^*)^{-1}`:
the adjoint $`y^*` is trivial away from $`\operatorname{conj}(w)`, so it commutes with $`y`, and
$`y (y^*)^{-1}` is then unitary ({name}`MonoidHom.mulStarInv`).

The Hecke operators of a representation of $`G_f` at a split place $`w` are those of
$`\operatorname{GL}_n(E_w)`, acting through $`\iota_w` on the vectors fixed by
$`\iota_w(\operatorname{GL}_n(\mathcal{O}_w))`; this is how spherical vectors and Hecke eigenforms
on unitary groups are read at split places.

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace` applied to E, ι, w and hw: the
  homomorphism $`\iota_w : \operatorname{GL}_n(E_w) \to G_f` at a split place $`w`
  ($`hw : \operatorname{conj}(w) \ne w`).
* {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace` applied to E, ι, w and hw: the
  homomorphism $`j_w = \iota_w \circ \theta : \operatorname{GL}_n(E_w) \to G_f` for the inverse
  transpose $`\theta(h) = (h^T)^{-1}`, whose value at $`h` has component $`(h^T)^{-1}` at $`w`, the
  conjugate $`\sigma(h)` at $`\operatorname{conj}(w)` and $`1` elsewhere.
* {forward}`TauCeti.integralAdelicUnitaryGroup.ofSplitPlace` applied to E, ι, w and hw: the
  restriction of $`\iota_w` to $`\operatorname{GL}_n(\mathcal{O}_w)`, with codomain the integral
  adelic unitary group $`K_0`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.commute_ofAdicCompletionGL_star`: at a split place
  $`w`, an element of $`\operatorname{GL}_n(\mathbb{A}_f)` trivial away from $`w` commutes with the
  adjoint of any other such element.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_self`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlace`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlace_of_ne`: the components of
  $`\iota_w(g)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_injective`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.continuous_ofSplitPlace`: $`\iota_w` is injective and
  continuous.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlace_eq_supportedOn`: the image of
  $`\iota_w` is $`\operatorname{supportedOn}(E, \iota, \{w, \operatorname{conj}(w)\})`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn_compl_pair`: $`\iota_w(g)`
  lies in $`\operatorname{supportedOn}(\{w, \operatorname{conj}(w)\})` and in
  $`\operatorname{supportedOn}(\{u, \operatorname{conj}(u)\}^c)` whenever
  $`u \notin \{w, \operatorname{conj}(w)\}`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_mem_integralAdelicUnitaryGroup_iff`:
  $`\iota_w(g) \in K_0` exactly when $`g \in \operatorname{GL}_n(\mathcal{O}_w)`.
* {forward}`TauCeti.integralAdelicUnitaryGroup.integralProj_ofSplitPlace_self`,
  {forward}`TauCeti.integralAdelicUnitaryGroup.integralProj_ofSplitPlace_of_ne`: the integral
  embedding recovers its input at $`w` and has component $`1` away from $`w` and
  $`\operatorname{conj}(w)`.
* {forward}`TauCeti.integralAdelicUnitaryGroup.ofSplitPlace_injective`: the integral embedding is
  injective.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace`: elements trivial at $`w` and
  $`\operatorname{conj}(w)` commute with the image of $`\iota_w`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.isLocalRetraction_ofSplitPlace`:
  $`(\iota_w, \operatorname{proj}_w)` is a local retraction at $`\{w\}`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_ne`: embeddings at distinct,
  non-conjugate split places commute.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.cut_pair_eq_ofSplitPlace`: cutting $`g \in G_f` along
  $`\{w, \operatorname{conj}(w)\}` recovers $`\iota_w(g_w)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_proj_mul_cut_compl`: every $`g \in G_f`
  factors as $`\iota_w(g_w)` times its cut off $`\{w, \operatorname{conj}(w)\}`.
* {forward}`TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`: for any
  family of places pairwise distinct and pairwise non-conjugate (so all split), every family of
  local integral matrices $`k_i \in \operatorname{GL}_n(\mathcal{O}_{w_i})` lifts to $`g \in K_0`
  supported on the places and their conjugates.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_transpose`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_injective`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_dualOfSplitPlace_self`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_dualOfSplitPlace`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_dualOfSplitPlace_of_ne`:
  $`j_w(h^T) = \iota_w(h^{-1})`, $`j_w` is injective, and the components of $`j_w(h)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.inverseTranspose_map_proj_dualOfSplitPlace`:
  $`\kappa \mapsto (\kappa_w^T)^{-1}` retracts $`j_w`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93.

## Attribution

The homomorphism $`\iota_w` and the statements on its components, its image and its integral points
are those of the source's split-place embedding, the source's lemma on its image and the source's
lemma on its integral points in the files
[src/Lib/Adelic/Unitary/Defs.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Unitary/Defs.lean)
and
[src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), and
the family lift {forward}`TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`
follows the source's family-reduction lemma in
[src/Lib/Adelic/Unitary/CongruenceLevels.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Unitary/CongruenceLevels.lean)
of grh-lean; the formalization here, through the factorisation $`\iota_w(g) = y (y^*)^{-1}`, is
independent of that code.

{forward}`TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlace_eq_supportedOn` and
{forward}`TauCeti.finiteAdelicUnitaryGroup.isLocalRetraction_ofSplitPlace` are adapted from
the source's local retraction lemma for split places in
[src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean][CommutingHeckeFamilies] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

{forward}`TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_ne` is adapted from Tau Ceti PR
#50096 by sqrt-of-2.

The dual embedding {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace` is adapted from the
source's conjugation at a split place in [src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData], and
its retraction identity
{forward}`TauCeti.finiteAdelicUnitaryGroup.inverseTranspose_map_proj_dualOfSplitPlace` from the
source's dual-component lemma for conjugation at a split place in
[src/Lib/Shimura/HeckeTower/Model.lean][Model], of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean.

[CommutingHeckeFamilies]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace IsDedekindDomain.FiniteAdeleRing

/-- The adjoint of the element of $`\operatorname{GL}_n(\mathbb{A}_f)` with component {lean}`g` at
{lean}`w` and $`1` elsewhere is $`1` away from $`\operatorname{conj}(w)`. -/
@[simp]
theorem map_proj_star_ofAdicCompletionGL_of_ne {u w : HeightOneSpectrum (𝓞 E)}
    (h : u ≠ w.conjPlace) (g : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
      (star (ofAdicCompletionGL E w g)) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v.conjPlace := ⟨u.conjPlace, (conjPlace_conjPlace u).symm⟩
  have hv : v ≠ w := fun hvw ↦ h (hvw ▸ rfl)
  exact map_proj_conjPlace_star_eq_one (map_proj_ofAdicCompletionGL_of_ne hv g)

/-- At a split place {lean}`w`, the element of $`\operatorname{GL}_n(\mathbb{A}_f)` with component
{lean}`a` at {lean}`w` and $`1` elsewhere commutes with the adjoint of the element with component
{lean}`b` at {lean}`w` and $`1` elsewhere, which is trivial away from
$`\operatorname{conj}(w) \ne w`. -/
theorem commute_ofAdicCompletionGL_star {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (a b : GL ι (w.adicCompletion E)) :
    Commute (ofAdicCompletionGL E w a) (star (ofAdicCompletionGL E w b)) :=
  commute_of_forall_map_proj_eq_one_or fun u ↦ by
    rcases eq_or_ne u w with rfl | hu
    · exact Or.inr (map_proj_star_ofAdicCompletionGL_of_ne hw.symm b)
    · exact Or.inl (map_proj_ofAdicCompletionGL_of_ne hu a)

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable (E ι) in
/-- The *embedding $`\iota_w : \operatorname{GL}_n(E_w) \to G_f` at a split place* {lean}`w`
($`\operatorname{conj}(w) \ne w`): $`\iota_w(g)` has component $`g` at {lean}`w`, the inverse
transpose of the conjugate of $`g` at $`\operatorname{conj}(w)`
({forward}`proj_conjPlace_ofSplitPlace`), and $`1` at every other place. It is $`y (y^*)^{-1}` for
the element $`y = \operatorname{ofAdicCompletionGL}(E, w, g)` of
$`\operatorname{GL}_n(\mathbb{A}_f)` with component $`g` at {lean}`w` and $`1` elsewhere
({forward}`coe_ofSplitPlace`). -/
def ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (ofAdicCompletionGL E w).mulStarInv (commute_ofAdicCompletionGL_star hw)

variable {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- $`\iota_w(g) = y (y^*)^{-1}` for the element $`y` of $`\operatorname{GL}_n(\mathbb{A}_f)` with
component {lean}`g` at {lean}`w` and $`1` elsewhere. -/
@[simp]
theorem coe_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) =
      ofAdicCompletionGL E w g * (star (ofAdicCompletionGL E w g))⁻¹ :=
  MonoidHom.coe_mulStarInv_apply _ _ g

/-- The component of $`\iota_w(g)` at {lean}`w` is {lean}`g`. -/
@[simp]
theorem proj_ofSplitPlace_self (g : GL ι (w.adicCompletion E)) :
    proj E ι w (ofSplitPlace E ι w hw g) = g := by
  rw [proj_eq_map, coe_ofSplitPlace, map_mul, map_inv, map_proj_ofAdicCompletionGL_self,
    map_proj_star_ofAdicCompletionGL_of_ne hw.symm, inv_one, mul_one]

/-- The component of $`\iota_w(g)` at $`\operatorname{conj}(w)` is $`(\sigma(g)^{-1})^T`, for the
isomorphism $`\sigma : E_w \simeq E_{\operatorname{conj}(w)}` extending the conjugation of
{lean}`E`. -/
@[simp]
theorem proj_conjPlace_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    proj E ι w.conjPlace (ofSplitPlace E ι w hw g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E) g) := by
  rw [proj_conjPlace, proj_ofSplitPlace_self]

/-- The component of $`\iota_w(g)` at a place other than {lean}`w` and $`\operatorname{conj}(w)` is
$`1`. -/
@[simp]
theorem proj_ofSplitPlace_of_ne {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u ≠ w.conjPlace) (g : GL ι (w.adicCompletion E)) :
    proj E ι u (ofSplitPlace E ι w hw g) = 1 := by
  rw [proj_eq_map, coe_ofSplitPlace, map_mul, map_inv, map_proj_ofAdicCompletionGL_of_ne hu,
    map_proj_star_ofAdicCompletionGL_of_ne hu', inv_one, mul_one]

/-- The component at {lean}`w` is a left inverse of $`\iota_w`. -/
theorem leftInverse_proj_ofSplitPlace :
    Function.LeftInverse (proj E ι w) (ofSplitPlace E ι w hw) :=
  proj_ofSplitPlace_self hw

/-- $`\iota_w` is injective. -/
theorem ofSplitPlace_injective : Function.Injective (ofSplitPlace E ι w hw) :=
  (leftInverse_proj_ofSplitPlace hw).injective

/-- $`\iota_w` is continuous. -/
@[fun_prop]
theorem continuous_ofSplitPlace : Continuous (ofSplitPlace E ι w hw) := by
  have hy := continuous_ofAdicCompletionGL (ι := ι) (K := E) w
  exact continuous_induced_rng.2 <|
    (continuous_congr (coe_ofSplitPlace hw)).2 (hy.mul hy.star.inv)

/-- *$`\iota_w(g)` is supported on $`\{w, \operatorname{conj}(w)\}`.* -/
theorem ofSplitPlace_mem_supportedOn {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w hw g ∈
      supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
  rw [mem_supportedOn_iff]
  intro u hu
  obtain ⟨huw, huwc⟩ : u ≠ w ∧ u ≠ w.conjPlace := by simpa [not_or] using hu
  exact proj_ofSplitPlace_of_ne hw huw huwc g

/-- At a split place {lean}`w`, {lean}`(ofSplitPlace E ι w hw, proj E ι w)` is a local retraction at
$`\{w\}`: {name}`ofSplitPlace` lands in elements supported on $`\{w, \operatorname{conj}(w)\}`,
{name}`proj` is a left inverse, and $`\ker(\operatorname{proj}(E, \iota, w))` consists of elements
trivial on $`\{w, \operatorname{conj}(w)\}`. -/
theorem isLocalRetraction_ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    IsLocalRetraction (ofSplitPlace E ι w hw) (proj E ι w) {w} := by
  refine ⟨fun g ↦ ?_, fun g ↦ proj_ofSplitPlace_self hw g, ?_⟩
  · rw [Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
    exact ofSplitPlace_mem_supportedOn hw g
  · rw [Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
    exact ker_proj_eq_supportedOn_compl_pair w

/-- *The image of $`\iota_w`* is {lean}`supportedOn E ι {w, w.conjPlace}`: the subgroup of elements
of $`G_f` whose component at every place other than {lean}`w` and $`\operatorname{conj}(w)` is $`1`.
-/
theorem range_ofSplitPlace_eq_supportedOn :
    (ofSplitPlace E ι w hw).range = supportedOn E ι {w, w.conjPlace} := by
  rw [← Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
  exact (isLocalRetraction_ofSplitPlace w hw).range_eq_supportedOn

/-- *$`\iota_w(g)` lies in $`K_0` exactly when $`g \in \operatorname{GL}_n(\mathcal{O}_w)`.* -/
theorem ofSplitPlace_mem_integralAdelicUnitaryGroup_iff {g : GL ι (w.adicCompletion E)} :
    ofSplitPlace E ι w hw g ∈ integralAdelicUnitaryGroup E ι ↔
      g ∈ (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range := by
  rw [mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair (w := fun _ : Unit ↦ w)
    (by rw [Set.iUnion_const]; exact ofSplitPlace_mem_supportedOn hw g), forall_const,
    proj_ofSplitPlace_self]

/-- The conjugate-place embedding recovers $`\iota_w(g)` from its component at
$`\operatorname{conj}(w)`. -/
theorem ofSplitPlace_proj_conjPlace_ofSplitPlace (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w.conjPlace (conjPlace_conjPlace_ne hw)
      (proj E ι w.conjPlace (ofSplitPlace E ι w hw g)) = ofSplitPlace E ι w hw g := by
  obtain ⟨k, hk⟩ : ofSplitPlace E ι w hw g ∈
      (ofSplitPlace E ι w.conjPlace (conjPlace_conjPlace_ne hw)).range := by
    rw [range_ofSplitPlace_eq_supportedOn, conjPlace_conjPlace, Set.pair_comm w.conjPlace w]
    exact ofSplitPlace_mem_supportedOn hw g
  rw [← hk, proj_ofSplitPlace_self]

/-- *$`\iota_w(g)` is trivial at {lean}`({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))` whenever
{lean}`u ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))`.* -/
theorem ofSplitPlace_mem_supportedOn_compl_pair {w u : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (huw : u ≠ w) (huwc : u ≠ w.conjPlace)
    (g : GL ι (w.adicCompletion E)) :
    ofSplitPlace E ι w hw g ∈
      supportedOn E ι ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
  refine supportedOn_mono ?_ (ofSplitPlace_mem_supportedOn hw g)
  intro p hp hpu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hpu
  rcases hp with rfl | rfl <;> rcases hpu with h | h
  · exact huw h.symm
  · exact huwc (by rw [← HeightOneSpectrum.conjPlace_conjPlace u, ← h])
  · exact huwc h.symm
  · have h' := congrArg HeightOneSpectrum.conjPlace h
    simp only [HeightOneSpectrum.conjPlace_conjPlace] at h'
    exact huw h'.symm

/-- *Elements trivial at {lean}`w` and $`\operatorname{conj}(w)` commute with the image of
$`\iota_w`.* -/
theorem commute_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (h : GL ι (w.adicCompletion E)) : Commute g (ofSplitPlace E ι w hw h) :=
  commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hg (ofSplitPlace_mem_supportedOn hw h)

/-- *Embeddings at distinct, non-conjugate split places commute.* -/
theorem commute_ofSplitPlace_of_ne {u v : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hv : v.conjPlace ≠ v) (huv : v ≠ u) (huv' : v ≠ u.conjPlace) (g : GL ι (u.adicCompletion E))
    (h : GL ι (v.adicCompletion E)) :
    Commute (ofSplitPlace E ι u hu g) (ofSplitPlace E ι v hv h) :=
  commute_ofSplitPlace hv (ofSplitPlace_mem_supportedOn_compl_pair hu huv huv' g) h

/-- Cutting $`g \in G_f` along $`\{w, \operatorname{conj}(w)\}` at a split place {lean}`w` recovers
{lean}`ofSplitPlace E ι w hw (proj E ι w g)`. -/
theorem cut_pair_eq_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) (preimage_conjPlace_pair w) g =
      ofSplitPlace E ι w hw (proj E ι w g) := by
  simp only [← Function.Involutive.singleton_union_preimage conjPlace_conjPlace w]
  exact (DFunLike.congr_fun (isLocalRetraction_ofSplitPlace w hw).comp_eq_cut g).symm

/-- Every element $`g \in G_f` factors at a split place {lean}`w` as the product of its split-place
component {lean}`ofSplitPlace E ι w hw (proj E ι w g)` and its cut off
$`\{w, \operatorname{conj}(w)\}`. -/
theorem ofSplitPlace_proj_mul_cut_compl {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : finiteAdelicUnitaryGroup E ι) :
    ofSplitPlace E ι w hw (proj E ι w g) *
        cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ
          (preimage_conjPlace_compl_pair w) g = g := by
  rw [← cut_pair_eq_ofSplitPlace hw g]
  exact cut_mul_cut_compl (preimage_conjPlace_pair w) g

/-! ### The dual embedding $`j_w = \iota_w \circ \theta` -/

variable (E ι) in
/-- The homomorphism $`j_w : \operatorname{GL}_n(E_w) \to G_f` at a split place {lean}`w`
($`\operatorname{conj}(w) \ne w`): $`j_w(h)` has component $`(h^T)^{-1}` at {lean}`w`, the conjugate
of $`h` at $`\operatorname{conj}(w)` and $`1` elsewhere. It is the embedding $`\iota_w`
({name}`ofSplitPlace`) composed with the inverse transpose. -/
def dualOfSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (ofSplitPlace E ι w hw).comp GeneralLinearGroup.inverseTranspose.toMonoidHom

/-- $`j_w(h) = \iota_w((h^T)^{-1})`. -/
theorem dualOfSplitPlace_apply (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw h = ofSplitPlace E ι w hw (GeneralLinearGroup.inverseTranspose h) :=
  (rfl)

/-- $`j_w(h^T) = \iota_w(h^{-1})`. -/
theorem dualOfSplitPlace_transpose (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι h).unop =
      ofSplitPlace E ι w hw h⁻¹ := by
  rw [dualOfSplitPlace_apply, GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- $`j_w` is injective. -/
theorem dualOfSplitPlace_injective : Function.Injective (dualOfSplitPlace E ι w hw) :=
  (ofSplitPlace_injective hw).comp GeneralLinearGroup.inverseTranspose.injective

/-- The component of $`j_w(h)` at {lean}`w` is $`(h^T)^{-1}`. -/
@[simp]
theorem proj_dualOfSplitPlace_self (h : GL ι (w.adicCompletion E)) :
    proj E ι w (dualOfSplitPlace E ι w hw h) = GeneralLinearGroup.inverseTranspose h :=
  proj_ofSplitPlace_self hw _

/-- *$`h \mapsto j_w(h)` is retracted by $`\kappa \mapsto (\kappa_w^T)^{-1}`*: the inverse transpose
of the component of $`j_w(h)` at {lean}`w` is {lean}`h`. -/
@[simp]
theorem inverseTranspose_map_proj_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
      (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) (dualOfSplitPlace E ι w hw h)) =
      h := by
  rw [← proj_eq_map, proj_dualOfSplitPlace_self,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- The component of $`j_w(h)` at $`\operatorname{conj}(w)` is $`\sigma(h)`, for the isomorphism
$`\sigma : E_w \simeq E_{\operatorname{conj}(w)}` extending the conjugation of {lean}`E`. -/
@[simp]
theorem proj_conjPlace_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    proj E ι w.conjPlace (dualOfSplitPlace E ι w hw h) =
      GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
          w.adicCompletion E →+* w.conjPlace.adicCompletion E) h := by
  rw [dualOfSplitPlace_apply, proj_conjPlace_ofSplitPlace]
  -- `σ` commutes with `θ` (`GeneralLinearGroup.map` is `Units.map` of the entrywise map), and
  -- `θ` is an involution
  exact (GeneralLinearGroup.map_inverseTranspose _ _).symm.trans
    (congrArg _ (GeneralLinearGroup.inverseTranspose_inverseTranspose h))

/-- The component of $`j_w(h)` at a place other than {lean}`w` and $`\operatorname{conj}(w)` is
$`1`. -/
@[simp]
theorem proj_dualOfSplitPlace_of_ne {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u ≠ w.conjPlace) (h : GL ι (w.adicCompletion E)) :
    proj E ι u (dualOfSplitPlace E ι w hw h) = 1 :=
  proj_ofSplitPlace_of_ne hw hu hu' _

end finiteAdelicUnitaryGroup

namespace integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

variable (E ι) in
/-- Embed $`\operatorname{GL}_n(\mathcal{O}_w)` into the integral adelic unitary group at the split
pair $`w, \operatorname{conj}(w)`. -/
def ofSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletionIntegers E) →* integralAdelicUnitaryGroup E ι :=
  ((finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw).comp
    (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype)).codRestrict _ fun g ↦
      (ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 ⟨g, rfl⟩

/-- The integral split embedding is the finite adelic split embedding after extending scalars. -/
@[simp] theorem coe_ofSplitPlace (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace ≠ w) (g : GL ι (w.adicCompletionIntegers E)) :
    (ofSplitPlace E ι w hw g : finiteAdelicUnitaryGroup E ι) =
      finiteAdelicUnitaryGroup.ofSplitPlace E ι w hw
        (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype g) := (rfl)

/-- The integral component at the chosen split place recovers the input matrix. -/
@[simp]
theorem integralProj_ofSplitPlace_self {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL ι (w.adicCompletionIntegers E)) :
    integralProj E ι w (ofSplitPlace E ι w hw g) = g := by
  rw [integralProj_eq_iff, coe_ofSplitPlace, proj_ofSplitPlace_self]

/-- The integral component away from the split place and its conjugate is $`1`. -/
@[simp]
theorem integralProj_ofSplitPlace_of_ne {w u : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hu : u ≠ w) (hu' : u ≠ w.conjPlace) (g : GL ι (w.adicCompletionIntegers E)) :
    integralProj E ι u (ofSplitPlace E ι w hw g) = 1 := by
  rw [integralProj_eq_iff, coe_ofSplitPlace, proj_ofSplitPlace_of_ne hw hu hu', map_one]

/-- The integral split-place embedding is injective. -/
theorem ofSplitPlace_injective (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    Function.Injective (ofSplitPlace E ι w hw) :=
  (Function.LeftInverse.injective (integralProj_ofSplitPlace_self hw))

/-- *Prescribing integral components at places pairwise distinct and non-conjugate.* For any family
{lean}`w` of finite places with $`w_i \ne w_j` for $`i \ne j` and
$`\operatorname{conj}(w_i) \ne w_j` for all $`i, j` (so every $`w_i` is split), every family of
local integral matrices $`k_i \in \operatorname{GL}_n(\mathcal{O}_{w_i})` lifts to an element
$`g \in K_0` supported on the places $`w_i` and their conjugates with $`g_{w_i} = k_i`. -/
theorem exists_mem_supportedOn_integralProj_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (k : ∀ i, GL ι ((w i).adicCompletionIntegers E)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ∧
        ∀ i, integralProj E ι (w i) g = k i := by
  classical
  let f (u : HeightOneSpectrum (𝓞 E)) : GL ι (u.adicCompletionIntegers E) :=
    if h : ∃ i, w i = u then h.choose_spec ▸ k h.choose else 1
  have hf_w (i : σ) : f (w i) = k i := by
    have h1 : ∃ j, w j = w i := ⟨i, rfl⟩
    simp only [f, h1, ↓reduceDIte]
    have htr {j : σ} (h : w j = w i) : h ▸ k j = k i := by
      obtain rfl : j = i := hw h
      rfl
    exact htr h1.choose_spec
  have hf_ne {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, w i ≠ u) : f u = 1 := by
    have h1 : ¬ ∃ i, w i = u := fun ⟨i, hi⟩ ↦ hu i hi
    simp only [f, h1, ↓reduceDIte]
  let y : GL ι 𝔸ᶠ[E] := FiniteAdeleRing.ofLocalIntegralGL E ι f
  have hstar_proj {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, (w i).conjPlace ≠ u) :
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
        (star y) = 1 := by
    obtain ⟨v, rfl⟩ : ∃ v, u = v.conjPlace := ⟨u.conjPlace, (conjPlace_conjPlace u).symm⟩
    have hv : ∀ i, w i ≠ v := fun i h ↦ hu i (h ▸ rfl)
    exact FiniteAdeleRing.map_proj_conjPlace_star_eq_one <| by
      rw [FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hv, map_one]
  have hcomm : Commute y (star y) :=
    FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or fun u ↦ by
      by_cases h : ∃ i, w i = u
      · obtain ⟨i, rfl⟩ := h
        exact Or.inr (hstar_proj fun j ↦ hconj j i)
      · exact Or.inl (by
          rw [FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne fun i hi ↦ h ⟨i, hi⟩, map_one])
  refine ⟨ofMulStarInv (FiniteAdeleRing.ofLocalIntegralGL_mem_range_integralGL f) hcomm, ?_,
    fun i ↦ ?_⟩
  · refine mem_supportedOn_iff.2 fun u hu ↦ ?_
    have hw_ne : ∀ i, w i ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    have hwc_ne : ∀ i, (w i).conjPlace ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    rw [proj_ofMulStarInv, FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hw_ne, map_one,
      hstar_proj hwc_ne, inv_one, mul_one]
  · rw [integralProj_eq_iff, proj_ofMulStarInv, FiniteAdeleRing.map_proj_ofLocalIntegralGL,
      hf_w i, hstar_proj fun j ↦ hconj j i, inv_one, mul_one]

end integralAdelicUnitaryGroup

end TauCeti
