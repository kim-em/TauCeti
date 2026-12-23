/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Topology.Closure
import scripts.DocRoles

set_option doc.verso true

/-!
# Excision for relative singular cohomology

Let $`(X, B)` be a topological pair and $`A \subseteq X` a subset such that the interiors of $`A`
and $`B` cover $`X`. The inclusion of pairs $`(A, A \cap B) \longrightarrow (X, B)` induces an
isomorphism $`H^n(X, B; R, M) \longrightarrow H^n(A, A \cap B; R, M)` on relative singular
cohomology in every degree, for coefficients $`R` and $`M` in any linear abelian category with
coproducts ({forward}`TopPair.isIso_singularCohomologyMap_excisionMap`). Equivalently, excising a
set $`Z` whose closure lies in the interior of $`B` does not change relative cohomology
({forward}`TopPair.isIso_singularCohomologyMap_excisionMap_compl`). In particular, for a closed set
$`K` and an open neighbourhood $`U` of $`K`, restriction
$`H^n(X, X \setminus K) \longrightarrow H^n(U, U \setminus K)` is an isomorphism
({forward}`TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset`); this is the form in
which cohomology with supports in a compact subset of a Hausdorff space, and hence Poincaré duality,
is localised. Consequently two maps of pairs $`(X, X \setminus K) \longrightarrow P` that agree on a
neighbourhood of $`K` induce the same map on relative cohomology
({forward}`TopPair.singularCohomologyMap_eq_of_eqOn`), and so do two maps $`g_0, g_1 : X \to Y` into
a pair $`(Y, T)` that are homotopic on a neighbourhood $`U` of $`K` through maps carrying
$`U \setminus K` into $`T` ({forward}`TopPair.singularCohomologyMap_ofSubsetMap_eq_of_homotopy`).

All of these follow from the general statement
{forward}`TopPair.quasiIso_singularCochainComplexMap_of_open_cover`: a map of topological pairs
$`f : P \longrightarrow P'` which is an embedding on ambient spaces, whose subspace is the full
preimage of the subspace of $`P'`, and such that the ambient space of $`P'` has an open cover each
of whose members lies in the subspace of $`P'` or in the image of $`f`, induces a quasi-isomorphism
of relative singular cochain complexes.

The proof dualizes the one for homology in {module}`TauCeti.AlgebraicTopology.Singular.Excision`,
but works with chain homotopy equivalences rather than quasi-isomorphisms, since
$`\operatorname{Hom}(-, M)` need not preserve quasi-isomorphisms. The inclusion of the chains
subordinate to an open cover is a chain homotopy equivalence
({name}`TauCeti.smallSingularChainHomotopyEquiv`), so restricting cochains to them is a
quasi-isomorphism ({name}`TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι`), and this
passes to restricted pairs
({forward}`TopPair.quasiIso_cochainComplexMap_restrictι_smallSingularSubcomplex`) by the five lemma
for the long exact sequences of the pairs. On the restricted pairs the map induced by $`f` bijects
the complementary simplices ({name}`TopPair.relativeSimplex_restrictMap_bijective`), so it is an
isomorphism of relative chain complexes, and hence of relative cochain complexes
({name}`SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv`).

Naturality of the excision isomorphisms in the excision data follows by applying
{name}`TopPair.singularCohomologyMap` to {name}`TopPair.interPairMap_comp_excisionMap`, and
compatibility with the connecting morphism of the pair is
{name}`TopPair.singularCohomologyδ_naturality` applied to the excision map.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, excision in cohomology, and Section 2.1, Theorem 2.20 and Proposition 2.21.
* S. Eilenberg and N. Steenrod, _Foundations of Algebraic Topology_, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

section Excision

variable {ι : Type*}

/-- *The relative small-chain theorem for cochains.* Restricting relative singular cochains of
a topological pair to the simplices subordinate to an open cover of the ambient space is a
quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_restrictι_smallSingularSubcomplex (P : TopPair.{w})
    (U : ι → Set P.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    QuasiIso (SSetPair.cochainComplexMap (R := R) (k := k) (M := M)
      ((toSSetPair.obj P).restrictι (P.smallSingularSubcomplex U))) := by
  refine SSetPair.quasiIso_cochainComplexMap_restrictι _ ?_ ?_
  · rw [P.smallSingularSubcomplex_preimage_hom U]
    exact TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι R k M
      (fun i ↦ P.map ⁻¹' U i) (fun i ↦ (hU i).preimage P.map.hom.continuous)
      (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ])
  · rw [P.smallSingularSubcomplex_eq U]
    exact TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι R k M U hU hcov

variable {P P' : TopPair.{w}} (f : P ⟶ P') (hf : IsEmbedding (Hom.fst f))
  (hsnd : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map)
  (U : ι → Set P'.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
  (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f))

include hf hsnd hU hcov hUf in
/-- *Excision for relative singular cochains.* Let $`f : P \longrightarrow P'` be a map of
topological pairs which is an embedding on ambient spaces and whose subspace is the full preimage of
the subspace of {lean}`P'`. If the ambient space of {lean}`P'` has an open cover each of whose
members lies in the subspace of {lean}`P'` or in the image of {lean}`f`, then {lean}`f` induces a
quasi-isomorphism of relative singular cochain complexes. -/
theorem quasiIso_singularCochainComplexMap_of_open_cover :
    QuasiIso (singularCochainComplexMap (R := R) (k := k) (M := M) f) := by
  have h₁ := P'.quasiIso_cochainComplexMap_restrictι_smallSingularSubcomplex
    (R := R) (k := k) (M := M) U hU hcov
  have h₂ := P.quasiIso_cochainComplexMap_restrictι_smallSingularSubcomplex
    (R := R) (k := k) (M := M) (fun i ↦ Hom.fst f ⁻¹' U i)
    (fun i ↦ (hU i).preimage (Hom.fst f).hom.continuous)
    (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ])
  have := SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv (R := R) (k := k) (M := M)
    (SSetPair.restrictMap (toSSetPair.map f) (smallSingularSubcomplex_le_preimage f U))
    (fun m ↦ Equiv.ofBijective _ (relativeSimplex_restrictMap_bijective f hf hsnd U hUf m))
    (fun _ _ ↦ rfl)
  -- Restricting along `f` and then to small simplices is restricting to small simplices and
  -- then along the restriction of `f`, and the last three of these maps are quasi-isomorphisms.
  have hsq := congrArg (SSetPair.cochainComplexMap (R := R) (k := k) (M := M))
    (SSetPair.restrictMap_comp_restrictι (toSSetPair.map f)
      (smallSingularSubcomplex_le_preimage f U))
  rw [SSetPair.cochainComplexMap_comp, SSetPair.cochainComplexMap_comp] at hsq
  have : QuasiIso (singularCochainComplexMap (R := R) (k := k) (M := M) f ≫
      SSetPair.cochainComplexMap ((toSSetPair.obj P).restrictι
        (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i)))) := by
    rw [singularCochainComplexMap_eq, ← hsq]
    infer_instance
  exact quasiIso_of_comp_right _ (SSetPair.cochainComplexMap ((toSSetPair.obj P).restrictι
    (P.smallSingularSubcomplex (fun i ↦ Hom.fst f ⁻¹' U i))))

include hf hsnd hU hcov hUf in
/-- *Excision for relative singular cohomology.* Under the hypotheses of
{name}`TopPair.quasiIso_singularCochainComplexMap_of_open_cover`, the map of pairs {lean}`f` induces
isomorphisms on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_of_open_cover (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
  have := quasiIso_singularCochainComplexMap_of_open_cover (R := R) (k := k) (M := M) f hf hsnd U
    hU hcov hUf
  infer_instance

end Excision

section Subsets

variable {X : TopCat.{w}} (A B : Set X)

variable (R k M) in
/-- *Excision.* If the interiors of {lean}`A` and {lean}`B` cover {lean}`X`, the inclusion of pairs
$`(A, A \cap B) \longrightarrow (X, B)` induces isomorphisms
$`H^n(X, B) \longrightarrow H^n(A, A \cap B)` on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_excisionMap (h : interior A ∪ interior B = Set.univ)
    (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap A B) n) := by
  exact isIso_singularCohomologyMap_of_open_cover (excisionMap A B)
    (isEmbedding_fst_excisionMap A B) (mem_range_map_of_fst_excisionMap_mem A B)
    (fun b : Bool ↦ bif b then interior A else interior B)
    (fun b ↦ by cases b <;> exact isOpen_interior) (Set.union_eq_iUnion.symm.trans h)
    (interior_subset_range_or_subset_range_fst_excisionMap A B) n

variable (R k M) in
/-- *Excision of a set with closure in the interior of the subspace.* If
{lean}`closure Z ⊆ interior B`, the inclusion of pairs
$`(X \setminus Z, B \setminus Z) \longrightarrow (X, B)` induces isomorphisms
$`H^n(X, B) \longrightarrow H^n(X \setminus Z, B \setminus Z)` on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_excisionMap_compl (Z : Set X) (h : closure Z ⊆ interior B)
    (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap Zᶜ B) n) := by
  exact isIso_singularCohomologyMap_excisionMap R k M Zᶜ B
    (TauCeti.interior_compl_union_interior_eq_univ_iff.2 h) n

variable (R k M) in
/-- *Excision onto a neighbourhood.* If {lean}`U` is open and contains the closed set {lean}`K`, the
inclusion of pairs $`(U, U \setminus K) \longrightarrow (X, X \setminus K)` induces isomorphisms
$`H^n(X, X \setminus K) \longrightarrow H^n(U, U \setminus K)` on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_excisionMap_of_isClosed_subset {U K : Set X} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap U Kᶜ) n) := by
  exact isIso_singularCohomologyMap_excisionMap R k M U Kᶜ
    (TauCeti.interior_union_interior_compl_eq_univ hU hK hKU) n

/-- *Excision onto a neighbourhood is injective.* If {lean}`U` is open and contains the closed set
{lean}`K`, a class of $`H^n(X, X \setminus K)` is determined by its restriction to
$`(U, U \setminus K)`. -/
theorem injective_singularCohomologyMap_excisionMap_of_isClosed_subset {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    Function.Injective
      (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap U Kᶜ) n) := by
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hK hKU n
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _

/-- *Excision onto a neighbourhood is surjective.* If {lean}`U` is open and contains the closed set
{lean}`K`, every class of $`H^n(U, U \setminus K)` is the restriction of a class of
$`H^n(X, X \setminus K)`. -/
theorem surjective_singularCohomologyMap_excisionMap_of_isClosed_subset {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    Function.Surjective
      (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap U Kᶜ) n) := by
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hK hKU n
  exact (ConcreteCategory.bijective_of_isIso _).2

/-- *Maps of pairs agreeing near the excised set.* Two maps of pairs
$`(X, X \setminus K) \longrightarrow P` that agree on an open neighbourhood {lean}`U` of the closed
set {lean}`K` induce the same map on relative cohomology: restriction to $`(U, U \setminus K)` is
injective, and there the two maps coincide. -/
theorem singularCohomologyMap_eq_of_eqOn {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) {P : TopPair.{w}} {φ ψ : ofSubset Kᶜ ⟶ P}
    (h : Set.EqOn (Hom.fst φ) (Hom.fst ψ) U) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n =
      TopPair.singularCohomologyMap ψ n := by
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hK hKU n
  rw [← cancel_mono (TopPair.singularCohomologyMap (excisionMap U Kᶜ) n),
    ← singularCohomologyMap_comp, ← singularCohomologyMap_comp]
  exact congrArg (TopPair.singularCohomologyMap · n)
    (hom_ext_of_fst _ (TopCat.ext fun x ↦ h x.property))

/-- *Maps of pairs homotopic near the excised set.* Let {lean}`K` be closed with open neighbourhood
{lean}`U`, and let $`g_0, g_1 : X \to Y` carry $`X \setminus K` into {lean}`T`. If their
restrictions to {lean}`U` are homotopic through maps carrying $`U \setminus K` into {lean}`T`, they
induce the same map $`H^n(Y, T) \longrightarrow H^n(X, X \setminus K)` on relative cohomology. -/
theorem singularCohomologyMap_ofSubsetMap_eq_of_homotopy {U K : Set X} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) {Y : TopCat.{w}} {T : Set Y} {g₀ g₁ : X ⟶ Y}
    (h₀ : Set.MapsTo g₀ Kᶜ T) (h₁ : Set.MapsTo g₁ Kᶜ T)
    (F : (g₀.hom.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Y)).Homotopy
      (g₁.hom.comp ⟨Subtype.val, continuous_subtypeVal⟩))
    (hF : ∀ (t : unitInterval) (x : U), (x : X) ∉ K → F (t, x) ∈ T) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (ofSubsetMap g₀ h₀) n =
      TopPair.singularCohomologyMap (ofSubsetMap g₁ h₁) n := by
  -- Restriction to `(U, U ∖ K)` is injective, and there the two maps of pairs are homotopic.
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hK hKU n
  rw [← cancel_mono (TopPair.singularCohomologyMap (excisionMap U Kᶜ) n),
    ← singularCohomologyMap_comp, ← singularCohomologyMap_comp]
  -- On `(U, U ∖ K)` both composites are the maps of pairs of the restrictions of `g₀` and `g₁`.
  rw [excisionMap_comp_ofSubsetMap, excisionMap_comp_ofSubsetMap]
  exact (ofSubsetHomotopy (X := TopCat.of U) F fun t x hx ↦ hF t x hx).congr_singularCohomologyMap
    R k M n

variable (R k M) in
/-- *Excision is compatible with shrinking the excised set.* Let {lean}`U` be open and let
$`L_2 \subseteq L_1 \subseteq U` be closed. The restriction
$`H^n(U, U \setminus L_2) \longrightarrow H^n(U, U \setminus L_1)` is an isomorphism exactly when
$`H^n(X, X \setminus L_2) \longrightarrow H^n(X, X \setminus L_1)` is, since both pairs in {lean}`U`
are identified with the corresponding pairs in {lean}`X` by excision. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_compl_iff {U L₁ L₂ : Set X} (hU : IsOpen U)
    (hL₁ : IsClosed L₁) (hL₂ : IsClosed L₂) (hL₁U : L₁ ⊆ U) (h : L₂ ⊆ L₁) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (ofSubsetMap (𝟙 (TopCat.of U)) (B := Subtype.val ⁻¹' L₁ᶜ) (B' := Subtype.val ⁻¹' L₂ᶜ)
          fun _ hz ↦ Set.compl_subset_compl.2 h hz) n) ↔
      IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (ofSubsetMap (𝟙 X) (Set.compl_subset_compl.2 h)) n) := by
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hL₁ hL₁U n
  have := isIso_singularCohomologyMap_excisionMap_of_isClosed_subset R k M hU hL₂
    (h.trans hL₁U) n
  have hw := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    (interPairMap_comp_excisionMap (𝟙 X) (Set.mapsTo_id U) (Set.compl_subset_compl.2 h))
  simp only [TopPair.singularCohomologyMap_comp] at hw
  rw [ofSubsetMap_id_eq_interPairMap]
  exact ⟨fun _ ↦ IsIso.of_isIso_fac_right hw.symm, fun _ ↦ IsIso.of_isIso_fac_left hw⟩

end Subsets

section OpenEmbedding

/-- *Excision along an open embedding.* Let $`f : U \longrightarrow X` be an open embedding,
$`T \subseteq X` an open set whose complement lies in the image of {lean}`f`, and $`S \subseteq U`
the preimage of {lean}`T`. Then the map of pairs $`(U, S) \longrightarrow (X, T)` induced by
{lean}`f` is an isomorphism $`H^n(X, T) \cong H^n(U, S)` on relative singular cohomology: the
complement of {lean}`T` is excised to its preimage in the open set $`f(U)`. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding {U X : TopCat.{w}}
    {f : U ⟶ X} (hf : IsOpenEmbedding f) {S : Set U} {T : Set X} (hST : Set.MapsTo f S T)
    (hTS : f ⁻¹' T ⊆ S) (hT : IsOpen T) (hTf : Tᶜ ⊆ Set.range f) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (ofSubsetMap f hST) n) := by
  refine isIso_singularCohomologyMap_of_open_cover _
    (by rw [ofSubsetMap_fst]; exact hf.isEmbedding) ?_ ![T, Set.range f] ?_ ?_ ?_ n
  · intro x hx
    simp only [ofSubsetMap_fst_apply, range_ofSubset_map] at hx ⊢
    exact hTS hx
  · intro i
    fin_cases i
    exacts [hT, hf.isOpen_range]
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ T
    · exact Set.mem_iUnion.2 ⟨0, hx⟩
    · exact Set.mem_iUnion.2 ⟨1, hTf hx⟩
  -- the ambient space of `(X, T)` is `X` only after unfolding, so the two members of the cover
  -- are compared with the subspace and the image by `exact` rather than by rewriting
  · intro i
    fin_cases i
    · exact Or.inl fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
    · refine Or.inr fun x hx ↦ ?_
      rw [ofSubsetMap_fst]
      exact hx

end OpenEmbedding

/-- If $`A \subseteq B''`, the inclusion $`(A, A \cap B) \longrightarrow (X, B')` followed by the
restriction $`(X, B') \longrightarrow (X, B'')` factors through the subspace {lean}`B''`, so it
induces zero on relative cohomology. -/
lemma singularCohomologyMap_interPairMapOfSubset_comp_eq_zero {X : TopCat.{w}}
    {A B B' B'' : Set X} (h : A ∩ B ⊆ B') (hB : Set.MapsTo (𝟙 X) B' B'') (hA : A ⊆ B'') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (interPairMapOfSubset h ≫ ofSubsetMap (𝟙 X) hB) n = 0 :=
  singularCohomologyMap_eq_zero_of_fac R k M _
    (TopCat.ofHom ⟨fun x : A ↦ (⟨x.val, Set.mem_of_subset_of_mem hA x.property⟩ : B''),
      by fun_prop⟩)
    -- Both sides are `Subtype.val : A → X`; the `rfl` unfolds the composite of `TopCat.ofHom`s.
    (by rw [interPairMapOfSubset_comp_ofSubsetMap_id, interPairMapOfSubset_fst, ofSubset_map]; rfl)
    n

end TopPair

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C} {X : TopCat.{w}} {S T : Set X}

/-- Restricting a class of $`H^n(X, X \setminus S)` to $`H^n(X, X \setminus T)`, $`S \subseteq T`,
and then to a pair $`(A, A \cap B)` with $`A \cap B \subseteq X \setminus T` is restricting it to
$`(A, A \cap B)` directly. -/
@[simp]
lemma singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict (hST : S ⊆ T)
    {A B : Set X} (h : A ∩ B ⊆ Tᶜ) {n : ℕ}
    (x : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset h) n
        (singularCohomologyComplRestrict R k M hST n x) =
      TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset
        (h.trans (Set.compl_subset_compl.2 hST))) n x := by
  dsimp only [singularCohomologyComplRestrict]
  rw [← TopPair.singularCohomologyMap_comp_apply, TopPair.interPairMapOfSubset_comp_ofSubsetMap_id]

/-- Restricting a class of $`H^n(X, X \setminus S)` to $`H^n(X, X \setminus T)`, $`S \subseteq T`,
and then along the excision map $`(A, A \setminus T) \longrightarrow (X, X \setminus T)` is
restricting it to $`(A, A \setminus T)` directly. This is the form of
{name}`TopCat.singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict` reached
after {name}`TopPair.interPairMapOfSubset_eq_excisionMap` rewrites the inclusion. -/
@[simp]
lemma singularCohomologyMap_excisionMap_singularCohomologyComplRestrict (hST : S ⊆ T)
    {A : Set X} {n : ℕ} (x : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (TopPair.excisionMap A Tᶜ) n
        (singularCohomologyComplRestrict R k M hST n x) =
      TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset
        (Set.inter_subset_right.trans (Set.compl_subset_compl.2 hST))) n x := by
  dsimp only [singularCohomologyComplRestrict]
  rw [← TopPair.singularCohomologyMap_comp_apply, TopPair.excisionMap_comp_ofSubsetMap_id]

/-- If moreover $`A \subseteq X \setminus S`, that restriction vanishes: the inclusion of
$`(A, A \cap B)` into $`(X, X \setminus S)` factors through the subspace $`X \setminus S`. -/
lemma singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_eq_zero
    (hST : S ⊆ T) {A B : Set X} (h : A ∩ B ⊆ Tᶜ) (hA : A ⊆ Sᶜ) {n : ℕ}
    (x : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset h) n
        (singularCohomologyComplRestrict R k M hST n x) = 0 := by
  dsimp only [singularCohomologyComplRestrict]
  rw [← TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_interPairMapOfSubset_comp_eq_zero h _ hA]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

end TopCat
