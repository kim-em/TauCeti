/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.AdicCompletion
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Algebra.Group.Semiconj
import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators of the finite adelic unitary group at a split place

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` its finite adelic unitary group
({name}`TauCeti.finiteAdelicUnitaryGroup`), $`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})` its
standard compact open subgroup and $`w` a finite place that is *split*,
$`\operatorname{conj}(w) \ne w`. The embedding $`\iota_w : \operatorname{GL}_n(E_w) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) has component $`g` at $`w`, the inverse
transpose of the conjugate of $`g` at $`\operatorname{conj}(w)` and $`1` elsewhere. This file
defines the spherical Hecke operators of a representation of $`G_f` at $`w`.

* The subgroup $`K_w = \iota_w(\operatorname{GL}_n(\mathcal{O}_w))` of $`G_f` is the set of elements
  of $`K_0` whose components away from $`w` and $`\operatorname{conj}(w)` are $`1`
  ({forward}`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup_eq`); in particular it is the same
  for $`w` and $`\operatorname{conj}(w)`, and it is compact.
* A vector of a representation $`\rho` of $`G_f` is *spherical at $`w`* if $`K_w` fixes it
  ({forward}`Representation.splitSphericalVectors`). Every vector fixed by the elements of $`K_0`
  that are trivial at a set of places $`S` is spherical at each split $`w` with
  $`w, \operatorname{conj}(w) \notin S`.
* For $`0 \le j \le n` the *Hecke operator* $`T_{w,j}`
  ({forward}`Representation.splitHeckeOperator`) is the double coset operator
  ({name}`Representation.doubleCosetOperator`) of
  $`\operatorname{GL}_n(\mathcal{O}_w) \operatorname{diag}(\varpi_w 1_j, 1_{n-j}) \operatorname{GL}_n(\mathcal{O}_w)`
  for the representation $`\rho \circ \iota_w` of $`\operatorname{GL}_n(E_w)`, for a uniformizer
  $`\varpi_w` of $`E_w`. The double coset does not depend on the uniformizer
  ({name}`HeckeRing.GLn.doubleCoset_minusculeDiag_eq`), so neither does $`T_{w,j}`
  ({forward}`Representation.splitHeckeOperator_eq`).

On spherical vectors $`T_{w,j}` is the finite sum of the translates $`\rho(\iota_w(q \eta_j))` over
the representatives $`q` of
$`\operatorname{GL}_n(\mathcal{O}_w) / (\operatorname{GL}_n(\mathcal{O}_w) \cap \eta_j \operatorname{GL}_n(\mathcal{O}_w) \eta_j^{-1})`
({forward}`Representation.splitHeckeOperator_apply_eq_finsum`), it maps spherical vectors to
spherical vectors, and $`T_{w,0}` is the identity on them. Linear maps intertwining the actions of
$`\iota_w` intertwine the operators; in particular every element of $`G_f` trivial at $`w` and
$`\operatorname{conj}(w)` commutes with $`T_{w,j}`. On vectors spherical at $`w`, so does every
element of $`G_f` whose component at $`w` lies in $`\operatorname{GL}_n(\mathcal{O}_w)`, and hence
$`T_{w,j}` preserves the vectors spherical at $`w` on which a subgroup integral at $`w` and
$`\operatorname{conj}(w)` acts through a character.

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup` E ι w hw: the subgroup $`K_w` of
  $`G_f`.
* {forward}`Representation.splitSphericalVectors` ρ w hw: the vectors spherical at $`w`.
* {forward}`Representation.splitHeckeOperator` ρ w hw j: the Hecke operator $`T_{w,j}`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup_eq`: $`K_w` is $`K_0` intersected
  with the elements supported on $`\{w, \operatorname{conj}(w)\}`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.mem_sphericalSubgroup_of_mem_supportedOn`: an element
  supported on $`\{w, \operatorname{conj}(w)\}` and integral at $`w` lies in $`K_w`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_mem_sphericalSubgroup_iff`: the dual
  embedding $`j_w = \iota_w \circ \theta` also carries exactly $`\operatorname{GL}_n(\mathcal{O}_w)`
  into $`K_w`.
* {forward}`Representation.weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le`: vectors of
  a level containing $`K_w` are spherical at $`w`.
* {forward}`Representation.splitHeckeOperator_eq`,
  {forward}`Representation.exists_splitHeckeOperator_eq`: $`T_{w,j}` for any uniformizer and
  existence of a realizing uniformizer.
* {forward}`Representation.splitHeckeOperator_apply_mem_splitSphericalVectors`,
  {forward}`Representation.splitHeckeOperator_zero_apply`,
  {forward}`Representation.splitHeckeOperator_apply_eq_finsum`,
  {forward}`Representation.splitHeckeOperator_apply_eq_finsum_of_isCosetSystem`: $`T_{w,j}` on
  spherical vectors.
* {forward}`HeckeRing.GLn.natCard_quotient_conjAct_minusculeDiag`: for $`j \le n` that sum has
  $`[n, j]_q` terms.
* {forward}`Representation.apply_ofSplitPlace_comm`,
  {forward}`Representation.map_splitHeckeOperator_apply`,
  {forward}`Representation.map_splitHeckeOperator_apply_semilinear`,
  {forward}`Representation.splitHeckeOperator_apply_comm`: intertwiners and commutation.
* {forward}`Representation.splitHeckeOperator_apply_comm_of_proj_mem`,
  {forward}`Representation.splitHeckeOperator_apply_mem_weightSpace`: commutation with elements
  integral at $`w` and preservation of level spaces, on vectors spherical at $`w`.
* {forward}`Representation.splitHeckeOperatorRestrict`: $`T_{w,j}` on the vectors of a level $`K`
  that contains $`K_w` and is integral at $`w` and $`\operatorname{conj}(w)`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93.
* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2.

## Attribution

The subgroup $`K_w`, spherical vectors and the operators $`T_{w,j}` follow the source's maximal
compact subgroup at a place, its spherical vectors at a place, its Hecke operators for
$`\operatorname{GL}_n` and its split Hecke operators (with its membership criterion for spherical
vectors, its lemma that level spaces consist of spherical vectors,
[New.map\_heckeSplit][SplitHecke-132] and its commutation lemma for elements trivial at the
place) in the files
[src/Lib/Adelic/Unitary/Defs.lean][Defs] and [src/Lib/Weil/Unramified/SplitHecke.lean][SplitHecke]
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
\[ShortProof\]. {forward}`Representation.splitHeckeOperator_apply_comm_of_proj_mem` and
{forward}`Representation.splitHeckeOperator_apply_mem_weightSpace` are ported from the source's
commutation lemma for elements integral at the place and its lemma that split Hecke operators
preserve level spaces in [src/Lib/Weil/Unramified/SplitHecke.lean][SplitHecke] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from grh-lean).
There the double coset is described by valuations of entries and of the determinant; here it is the
double coset of the diagonal matrix $`\eta_j`, shown to be independent of the uniformizer.

[Defs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Unitary/Defs.lean
[SplitHecke]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Unramified/SplitHecke.lean
[SplitHecke-132]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Unramified/SplitHecke.lean#L132
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

/-! ### The subgroup $`K_w` at a split place -/

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

variable (E ι) in
/-- The subgroup $`K_w = \iota_w(\operatorname{GL}_n(\mathcal{O}_w))` of $`G_f` at a split place
{lean}`w`: by {forward}`sphericalSubgroup_eq`, the elements of $`K_0` whose components away from
{lean}`w` and $`\operatorname{conj}(w)` are $`1`. -/
def sphericalSubgroup (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).map (ofSplitPlace E ι w hw)

/-- $`\iota_w(k)` lies in $`K_w` exactly when $`k \in \operatorname{GL}_n(\mathcal{O}_w)`. -/
@[simp]
theorem ofSplitPlace_mem_sphericalSubgroup_iff {k : GL ι (w.adicCompletion E)} :
    ofSplitPlace E ι w hw k ∈ sphericalSubgroup E ι w hw ↔
      k ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι :=
  Subgroup.mem_map_iff_mem (ofSplitPlace_injective hw)

/-- $`j_w(h)` lies in $`K_w` exactly when $`h \in \operatorname{GL}_n(\mathcal{O}_w)`, for the dual
embedding $`j_w = \iota_w \circ \theta` ({name}`dualOfSplitPlace`). -/
@[simp]
theorem dualOfSplitPlace_mem_sphericalSubgroup_iff {h : GL ι (w.adicCompletion E)} :
    dualOfSplitPlace E ι w hw h ∈ sphericalSubgroup E ι w hw ↔
      h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
  rw [dualOfSplitPlace_apply, ofSplitPlace_mem_sphericalSubgroup_iff,
    inverseTranspose_mem_integralGL_iff]

/-- An element supported on $`\{w, \operatorname{conj}(w)\}` whose component at {lean}`w` is
integral lies in $`K_w`.
-/
theorem mem_sphericalSubgroup_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E ι}
    (hs : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))))
    (hg : proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    g ∈ sphericalSubgroup E ι w hw := by
  obtain ⟨k, rfl⟩ : g ∈ (ofSplitPlace E ι w hw).range := by
    rwa [range_ofSplitPlace_eq_supportedOn hw]
  exact (ofSplitPlace_mem_sphericalSubgroup_iff hw).mpr (by rwa [proj_ofSplitPlace_self] at hg)

/-- *$`K_w` is $`K_0` intersected with the elements supported on $`\{w, \operatorname{conj}(w)\}`.*
-/
theorem sphericalSubgroup_eq :
    sphericalSubgroup E ι w hw =
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace} := by
  ext g
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 hk,
      ofSplitPlace_mem_supportedOn hw k⟩
  · rintro ⟨hK, hS⟩
    exact mem_sphericalSubgroup_of_mem_supportedOn hw hS
      (mem_integralAdelicUnitaryGroup_iff_forall_place.mp hK w)

/-- $`K_w \subseteq K_0`. -/
theorem sphericalSubgroup_le_integralAdelicUnitaryGroup :
    sphericalSubgroup E ι w hw ≤ integralAdelicUnitaryGroup E ι :=
  (sphericalSubgroup_eq hw).trans_le inf_le_left

/-- $`K_w` is the same subgroup for {lean}`w` and for $`\operatorname{conj}(w)`. -/
theorem sphericalSubgroup_conjPlace (hw' : w.conjPlace.conjPlace ≠ w.conjPlace) :
    sphericalSubgroup E ι w.conjPlace hw' = sphericalSubgroup E ι w hw := by
  rw [sphericalSubgroup_eq, sphericalSubgroup_eq, conjPlace_conjPlace, Set.pair_comm]

/-- $`K_w` is compact. -/
theorem isCompact_sphericalSubgroup :
    IsCompact (sphericalSubgroup E ι w hw : Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [sphericalSubgroup, Subgroup.coe_map]
  exact (Valued.isCompact_range_generalLinearGroup_map_valuationSubring (K := w.adicCompletion E)
    ι).image (continuous_ofSplitPlace hw)

end TauCeti.finiteAdelicUnitaryGroup

namespace HeckeRing.GLn

variable {E : Type*} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}

/-- *The number of single cosets in $`K \eta_j K` at a place {lean}`w`*, with
$`K = \operatorname{GL}_n(\mathcal{O}_w)` and $`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})` for
a uniformizer {lean}`π` of $`E_w`: for $`j \le n` it is the Gaussian binomial $`[n, j]_q` with
$`q` equal to {lean}`Nat.card (𝓞 E ⧸ w.asIdeal)`. These cosets index the sums of
{forward}`Representation.splitHeckeOperator_apply_eq_finsum`. -/
theorem natCard_quotient_conjAct_minusculeDiag {n : ℕ} {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n) :
    Nat.card (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) ⧸
      (ConjAct.toConjAct (minusculeDiag π n j) •
        integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subgroupOf
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))) =
      gaussianBinomial (Nat.card (𝓞 E ⧸ w.asIdeal)) n j := by
  have hres : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) =
      Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have hdeg := degree_minusculeCoset (n := n) hϖ hπ hj
  rw [minusculeCoset_def, HeckeCoset.degree_mk, hres] at hdeg
  -- `Subgroup.relIndex H K` is defined as `(H.subgroupOf K).index`, a `Nat.card`
  exact (Subgroup.index_eq_card _).symm.trans hdeg

end HeckeRing.GLn

/-! ### Spherical vectors and Hecke operators -/

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]

variable (ρ : Representation A (finiteAdelicUnitaryGroup E ι) W)

variable (w) in
/-- The vectors of a representation {lean}`ρ` of $`G_f` *spherical at a split place {lean}`w`*:
those fixed by the subgroup $`K_w = \iota_w(\operatorname{GL}_n(\mathcal{O}_w))`
({name}`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup`). -/
def splitSphericalVectors : Submodule A W :=
  weightSpace (ρ.comp (sphericalSubgroup E ι w hw).subtype) 1

variable {ρ} {v : W}

/-- A vector is spherical at {lean}`w` exactly when every element of $`K_w` fixes it. -/
@[simp]
theorem mem_splitSphericalVectors_iff :
    v ∈ ρ.splitSphericalVectors w hw ↔ ∀ g ∈ sphericalSubgroup E ι w hw, ρ g v = v := by
  simp [splitSphericalVectors, mem_weightSpace]

/-- A vector is spherical at {lean}`w` exactly when $`\operatorname{GL}_n(\mathcal{O}_w)` fixes it
through $`\iota_w`. -/
theorem mem_splitSphericalVectors_iff_mem_weightSpace :
    v ∈ ρ.splitSphericalVectors w hw ↔
      v ∈ weightSpace ((ρ.comp (ofSplitPlace E ι w hw)).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).subtype) 1 := by
  rw [mem_splitSphericalVectors_iff, mem_weightSpace]
  constructor
  · intro h k
    simpa using h _ ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 k.property)
  · rintro h g hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
    simpa using h ⟨k, hk⟩

/-- Being spherical at {lean}`w` and at $`\operatorname{conj}(w)` are the same. -/
theorem splitSphericalVectors_conjPlace (hw' : w.conjPlace.conjPlace ≠ w.conjPlace) :
    ρ.splitSphericalVectors w.conjPlace hw' = ρ.splitSphericalVectors w hw := by
  ext v
  rw [mem_splitSphericalVectors_iff, mem_splitSphericalVectors_iff,
    sphericalSubgroup_conjPlace hw hw']

/-- *Vectors of a level containing $`K_w` are spherical at {lean}`w`.* -/
theorem weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : sphericalSubgroup E ι w hw ≤ K) :
    weightSpace (ρ.comp K.subtype) 1 ≤ ρ.splitSphericalVectors w hw := fun _ hv ↦
  (mem_splitSphericalVectors_iff hw).2 fun g hg ↦
    mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv g (hK hg)

/-- *Level spaces are spherical away from their places.* A vector fixed by the elements of $`K_0`
that are trivial at a set {lean}`S` of places is spherical at every split place {lean}`w` with
$`w \notin S` and $`\operatorname{conj}(w) \notin S`. -/
theorem weightSpace_le_splitSphericalVectors {S : Set (HeightOneSpectrum (𝓞 E))} (hS : w ∉ S)
    (hS' : w.conjPlace ∉ S) :
    weightSpace (ρ.comp (integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι Sᶜ).subtype) 1 ≤
      ρ.splitSphericalVectors w hw :=
  weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw <|
    (sphericalSubgroup_eq hw).trans_le <| inf_le_inf_left _ <|
      supportedOn_mono (by simp [Set.insert_subset_iff, hS, hS'])

/-- Elements of $`G_f` trivial at {lean}`w` and {lean}`w.conjPlace` commute with the action of
{lean}`ofSplitPlace E ι w hw x`. -/
theorem apply_ofSplitPlace_comm {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (x : GL ι (w.adicCompletion E)) (y : W) :
    ρ g (ρ (ofSplitPlace E ι w hw x) y) = ρ (ofSplitPlace E ι w hw x) (ρ g y) :=
  ((commute_ofSplitPlace hw hg x).map ρ).apply_apply y

/-- A {lean}`σ`-semilinear map intertwining $`\rho \circ \iota_w` and $`\rho' \circ \iota_w`
preserves vectors spherical at {lean}`w`. -/
theorem map_mem_splitSphericalVectors_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} {σ : A →+* A} (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    L v ∈ ρ'.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at hv ⊢
  intro k
  simpa [MonoidHom.comp_apply] using (hL k.val v).symm.trans (congrArg L (hv k))

/-- A linear map intertwining $`\rho \circ \iota_w` and $`\rho' \circ \iota_w` preserves vectors
spherical at {lean}`w`. -/
theorem map_mem_splitSphericalVectors {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E ι) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL ι (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E ι w hw x) y) = ρ' (ofSplitPlace E ι w hw x) (L y))
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    L v ∈ ρ'.splitSphericalVectors w hw :=
  map_mem_splitSphericalVectors_semilinear hw L hL hv

/-- Elements of $`G_f` trivial at {lean}`w` and {lean}`w.conjPlace` preserve vectors spherical at
{lean}`w`. -/
theorem apply_mem_splitSphericalVectors {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ g v ∈ ρ.splitSphericalVectors w hw :=
  map_mem_splitSphericalVectors hw (ρ g) (apply_ofSplitPlace_comm hw hg) hv

/-! ### The Hecke operators $`T_{w,j}` -/

variable {n : ℕ} (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)

private def splitHeckeUniformizer (w : HeightOneSpectrum (𝓞 E)) : (w.adicCompletion E)ˣ :=
  (IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)).choose_spec.choose

variable (w) in
/-- The *Hecke operator $`T_{w,j}`* of a representation {lean}`ρ` of $`G_f` at a split place
{lean}`w`: the double coset operator of
$`\operatorname{GL}_n(\mathcal{O}_w) \operatorname{diag}(\varpi_w 1_j, 1_{n-j}) \operatorname{GL}_n(\mathcal{O}_w)`
for the representation $`\rho \circ \iota_w` of $`\operatorname{GL}_n(E_w)`, at a chosen uniformizer
$`\varpi_w` of $`E_w`. It does not depend on the choice
({forward}`Representation.splitHeckeOperator_eq`). The operators of interest are those with
$`0 \le j \le n`; for $`j \ge n` the diagonal matrix is the scalar $`\varpi_w`. -/
def splitHeckeOperator (j : ℕ) : Module.End A W :=
  doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
    (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
    (minusculeDiag (splitHeckeUniformizer w) n j)

/-- *$`T_{w,j}` for any uniformizer.* For an irreducible {lean}`ϖ` of $`\mathcal{O}_w` with image
{lean}`π` in $`E_w`, $`T_{w,j}` is the double coset operator of
$`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})`. -/
theorem splitHeckeOperator_eq {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ) :
    ρ.splitHeckeOperator w hw j =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j) := by
  have h₀ := (IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)).choose_spec.choose_spec
  rw [splitHeckeOperator, splitHeckeUniformizer, doubleCosetOperator_def, doubleCosetOperator_def,
    doubleCoset_minusculeDiag_eq h₀.1 h₀.2 hϖ hπ]

/-- Existence of a uniformizer $`\varpi` of $`\mathcal{O}_w` with image $`\pi` in $`E_w` realizing
every {lean}`ρ.splitHeckeOperator w hw` $`j` as the double coset operator of
$`\operatorname{minusculeDiag}(\pi, n, j)` (whose first $`\min(j, n)` diagonal entries are $`\pi`
and the remaining entries are $`1`, so it is the scalar $`\pi` for $`j \ge n`). -/
theorem exists_splitHeckeOperator_eq :
    ∃ (ϖ : w.adicCompletionIntegers E) (π : (w.adicCompletion E)ˣ),
      Irreducible ϖ ∧ algebraMap _ (w.adicCompletion E) ϖ = π ∧
      ∀ j : ℕ, ρ.splitHeckeOperator w hw j =
        doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (minusculeDiag π n j) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
      (w.adicCompletionIntegers E) (w.adicCompletion E)
  exact ⟨ϖ, π, hϖ, hπ, fun j ↦ splitHeckeOperator_eq hw ρ hϖ hπ j⟩

variable {ρ}

/-- *$`T_{w,j}` preserves the vectors spherical at {lean}`w`.* -/
theorem splitHeckeOperator_apply_mem_splitSphericalVectors (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) : ρ.splitHeckeOperator w hw j v ∈ ρ.splitSphericalVectors w hw := by
  obtain ⟨_, _, _, _, heq⟩ := ρ.exists_splitHeckeOperator_eq hw
  rw [mem_splitSphericalVectors_iff_mem_weightSpace] at hv ⊢
  rw [heq]
  exact doubleCosetOperator_apply_mem_weightSpace _ hv

/-- On spherical vectors, $`T_{w,j}` is the sum of translates over any system of left coset
representatives for $`\operatorname{GL}_n(\mathcal{O}_w) \eta_j \operatorname{GL}_n(\mathcal{O}_w)`,
where $`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})` and {lean}`π` is the image of the
uniformizer {lean}`ϖ`. -/
theorem splitHeckeOperator_apply_eq_finsum_of_isCosetSystem {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {β : Type*}
    {reps : β → GL (Fin n) (w.adicCompletion E)}
    (h : Subgroup.IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) reps)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v = ∑ᶠ i, ρ (ofSplitPlace E (Fin n) w hw (reps i)) v := by
  rw [splitHeckeOperator_eq hw ρ hϖ hπ]
  simpa only [MonoidHom.comp_apply] using
    doubleCosetOperator_apply_eq_finsum_of_isCosetSystem h
      ((mem_splitSphericalVectors_iff_mem_weightSpace hw).mp hv)

/-- *$`T_{w,j}` on spherical vectors.* For a uniformizer {lean}`π` of $`E_w` and
$`K = \operatorname{GL}_n(\mathcal{O}_w)`, $`T_{w,j} v` is the sum of the translates
$`\rho(\iota_w(q \eta_j)) v` over representatives $`q` of $`K / (K \cap \eta_j K \eta_j^{-1})`,
where $`\eta_j = \operatorname{diag}(\pi(1_j), 1_{n-j})`. -/
theorem splitHeckeOperator_apply_eq_finsum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v =
      ∑ᶠ q : integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) ⧸
          (ConjAct.toConjAct (minusculeDiag π n j) •
            integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subgroupOf
            (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)),
        ρ (ofSplitPlace E (Fin n) w hw ((q.out : GL (Fin n) (w.adicCompletion E)) *
          minusculeDiag π n j)) v :=
  splitHeckeOperator_apply_eq_finsum_of_isCosetSystem hw hϖ hπ
    (Subgroup.isCosetSystem_out_mul _ _ _) hv

/-- *$`T_{w,0}` is the identity on spherical vectors.* -/
@[simp]
theorem splitHeckeOperator_zero_apply (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw 0 v = v := by
  rw [splitHeckeOperator, minusculeDiag_zero, Representation.doubleCosetOperator_def,
    TauCeti.doubleCoset_one_self]
  exact Representation.heckeOperator_indicator_self_apply
    (ρ := ρ.comp (ofSplitPlace E (Fin n) w hw))
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv)

/-- *Semilinear intertwiners commute with $`T_{w,j}`.* A {lean}`σ`-semilinear map {lean}`L` with
$`L \circ \rho(\iota_w(x)) = \rho'(\iota_w(x)) \circ L` for every $`x \in \operatorname{GL}_n(E_w)`
carries $`T_{w,j}` for {lean}`ρ` to $`T_{w,j}` for {lean}`ρ'`. -/
theorem map_splitHeckeOperator_apply_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
    (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (j : ℕ) (v : W) :
    L (ρ.splitHeckeOperator w hw j v) = ρ'.splitHeckeOperator w hw j (L v) := by
  rw [splitHeckeOperator, splitHeckeOperator, doubleCosetOperator_def, doubleCosetOperator_def]
  refine (heckeOperator_apply_map_semilinear (ρ' := ρ'.comp (ofSplitPlace E (Fin n) w hw))
    (w.finite_support_indicator_doubleCoset_integralGL _) L (fun x _ ↦ hL x) v).trans ?_
  -- `σ` fixes the values `0` and `1` of the indicator function
  rw [← Set.indicator_comp_of_zero (map_zero σ), Pi.comp_one, map_one, Function.const_one]

/-- *Intertwiners commute with $`T_{w,j}`.* A linear map {lean}`L` with
$`L \circ \rho(\iota_w(x)) = \rho'(\iota_w(x)) \circ L` for every $`x \in \operatorname{GL}_n(E_w)`
carries $`T_{w,j}` for {lean}`ρ` to $`T_{w,j}` for {lean}`ρ'`. -/
theorem map_splitHeckeOperator_apply {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (j : ℕ) (v : W) :
    L (ρ.splitHeckeOperator w hw j v) = ρ'.splitHeckeOperator w hw j (L v) :=
  map_splitHeckeOperator_apply_semilinear hw L hL j v

/-- *Elements trivial at {lean}`w` and $`\operatorname{conj}(w)` commute with $`T_{w,j}`.* -/
theorem splitHeckeOperator_apply_comm {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (j : ℕ) (v : W) :
    ρ g (ρ.splitHeckeOperator w hw j v) = ρ.splitHeckeOperator w hw j (ρ g v) :=
  map_splitHeckeOperator_apply hw (ρ g) (apply_ofSplitPlace_comm hw hg) j v

/-- *$`T_{w,j}` commutes with elements integral at {lean}`w`, on vectors spherical at {lean}`w`.* If
{lean}`v` is spherical at {lean}`w` and the component of $`g \in G_f` at {lean}`w` lies in
$`\operatorname{GL}_n(\mathcal{O}_w)`, then $`T_{w,j} (\rho g v) = \rho g (T_{w,j} v)`. -/
theorem splitHeckeOperator_apply_comm_of_proj_mem (hv : v ∈ ρ.splitSphericalVectors w hw)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : proj E (Fin n) w g ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) (j : ℕ) :
    ρ.splitHeckeOperator w hw j (ρ g v) = ρ g (ρ.splitHeckeOperator w hw j v) := by
  -- `g = k * c` with `k = ι_w(g_w) ∈ K_w` and `c` trivial at `w` and `conj w`.
  set k := ofSplitPlace E (Fin n) w hw (proj E (Fin n) w g)
  set c := cut E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ
    (preimage_conjPlace_compl_pair w) g
  have hgkc : k * c = g := ofSplitPlace_proj_mul_cut_compl hw g
  have hc : c ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    cut_mem_supportedOn _ g
  have hk : k ∈ sphericalSubgroup E (Fin n) w hw :=
    (ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hg
  have hfix {x : W} (hx : x ∈ ρ.splitSphericalVectors w hw) : ρ g x = ρ c x := by
    rw [← hgkc, map_mul, mul_apply_eq_comp, ← apply_ofSplitPlace_comm hw hc,
      (mem_splitSphericalVectors_iff hw).1 hx k hk]
  rw [hfix hv, hfix (splitHeckeOperator_apply_mem_splitSphericalVectors hw hv j),
    splitHeckeOperator_apply_comm hw hc]

/-- *$`T_{w,j}` preserves the spherical part of level spaces.* If a subgroup {lean}`K` of $`G_f` is
integral at {lean}`w` and $`\operatorname{conj}(w)`, {lean}`K` acts on {lean}`v` through a character
{lean}`χ` and {lean}`v` is spherical at {lean}`w`, then {lean}`K` acts on $`T_{w,j} v` through
{lean}`χ`. -/
theorem splitHeckeOperator_apply_mem_weightSpace (hv : v ∈ ρ.splitSphericalVectors w hw)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    {χ : K →* A} (hvK : v ∈ weightSpace (ρ.comp K.subtype) χ) (j : ℕ) :
    ρ.splitHeckeOperator w hw j v ∈ weightSpace (ρ.comp K.subtype) χ := by
  rw [mem_weightSpace] at hvK ⊢
  intro k
  have hk : proj E (Fin n) w k ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    mem_integralOn_iff.1 (hK k.property) w (Set.mem_insert _ _)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hvK ⊢
  rw [← splitHeckeOperator_apply_comm_of_proj_mem hw hv hk, hvK, map_smul]

variable {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

variable (ρ) in
/-- $`T_{w,j}` on the vectors of a level {lean}`K` that contains $`K_w` and is integral at {lean}`w`
and $`\operatorname{conj}(w)`. -/
noncomputable def splitHeckeOperatorRestrict (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ) :
    Module.End A (weightSpace (ρ.comp K.subtype) 1) :=
  (ρ.splitHeckeOperator w hw j).restrict fun _ hv ↦ splitHeckeOperator_apply_mem_weightSpace hw
    (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hKw hv) hK hv j

/-- The restricted operator acts as $`T_{w,j}`. -/
@[simp]
theorem coe_splitHeckeOperatorRestrict_apply (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ)
    (v : weightSpace (ρ.comp K.subtype) 1) :
    (ρ.splitHeckeOperatorRestrict hw hKw hK j v : W) = ρ.splitHeckeOperator w hw j v := by
  rw [splitHeckeOperatorRestrict, LinearMap.coe_restrict_apply]

end Representation
