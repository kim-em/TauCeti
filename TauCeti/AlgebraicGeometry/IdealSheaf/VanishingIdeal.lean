/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced induced closed subscheme

For a closed subset $`Z` of a scheme $`X`, Mathlib's vanishing ideal sheaf
{forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData)}`Scheme.IdealSheafData.vanishingIdeal Z`
cuts out the reduced induced closed subscheme structure on $`Z`. On an affine open $`U` its ideal is
the vanishing ideal of a set of primes of $`\Gamma(X, U)`, hence radical, so this closed subscheme
is reduced. When $`Z` is irreducible it is therefore an integral scheme, and its generic point is
the generic point of $`Z`. In particular, the closure of a point $`\eta`, with its reduced induced
structure, is an integral scheme whose generic point maps to $`\eta`.

These facts let a prime divisor $`\operatorname{closure}(\{\eta\})` be used as an integral curve on
a surface, for instance an irreducible component of the special fibre of a regular model of a curve
over a discrete valuation ring.

## Main results

* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal)}`Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal`:
  the reduced induced closed subscheme is reduced.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal)}`Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal`:
  on an irreducible closed subset it is integral.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton)}`Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton`:
  the generic point of the reduced closure of $`\eta` maps to $`\eta`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff)}`Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff`:
  the reduced closed complement of an open $`V` consists of the points outside $`V`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff)}`Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff`:
  the reduced closed complement of the range of an open immersion consists of the points outside
  that range.
* {forward (full := AlgebraicGeometry.Scheme.Hom.sdiffι)}`Scheme.Hom.sdiffι`: for a morphism
  $`f : Z \longrightarrow X` and an open $`W` of $`X`, the reduced closed subscheme of $`Z` on the
  complement of $`f^{-1}(W)`, mapped to $`X` by $`f`; its image is {forward_lean}`Set.range f \ W`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.range_sdiffι)}`Scheme.Hom.range_sdiffι`), and it
  is an immersion when $`f` is.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset)}`Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset`:
  a morphism from a reduced scheme with image in $`Z` kills the vanishing ideal of $`Z`, so it
  factors through the reduced induced closed subscheme.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_le_map_vanishingIdeal)}`Scheme.IdealSheafData.vanishingIdeal_le_map_vanishingIdeal`:
  a morphism mapping $`Z` into a closed subset $`W` restricts to a morphism of the reduced induced
  closed subschemes.
* {forward (full := AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range)}`Scheme.Hom.ker_eq_vanishingIdeal_closure_range`:
  the kernel of a morphism from a reduced scheme is the vanishing ideal of the closure of its image,
  so its scheme-theoretic image is the reduced induced closed subscheme on that closure.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_comp_subschemeι_vanishingIdeal_iff)}`Scheme.IdealSheafData.existsUnique_comp_subschemeι_vanishingIdeal_iff`:
  universal property of the reduced induced closed subscheme on $`Z` for morphisms from reduced
  schemes.
* {forward (full := AlgebraicGeometry.Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal)}`Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal`:
  a reduced closed subscheme with image $`Z` is isomorphic to the reduced induced closed subscheme
  on $`Z`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_vanishingIdeal_of_isOpenImmersion)}`Scheme.IdealSheafData.comap_vanishingIdeal_of_isOpenImmersion`,
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range)}`Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range`,
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply)}`Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply`:
  pullback of vanishing ideals along an open immersion.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Example II.3.2.6: the reduced
  induced closed subscheme structure.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The support of the vanishing ideal of a closed subset is that closed subset. -/
@[simp]
theorem support_vanishingIdeal (Z : Closeds X) : (vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (coe_support_vanishingIdeal Z)

/-- Two closed subsets with the same vanishing ideal are equal. -/
@[simp]
theorem vanishingIdeal_inj {Z₁ Z₂ : Closeds X} :
    vanishingIdeal Z₁ = vanishingIdeal Z₂ ↔ Z₁ = Z₂ :=
  ⟨fun h ↦ by simpa only [support_vanishingIdeal] using congrArg support h, congrArg _⟩

/-- Two points whose closures have the same vanishing ideal are equal. -/
theorem vanishingIdeal_closure_singleton_inj {p q : X} :
    vanishingIdeal ⟨closure {p}, isClosed_closure⟩ =
      vanishingIdeal ⟨closure {q}, isClosed_closure⟩ ↔ p = q := by
  rw [vanishingIdeal_inj, Closeds.ext_iff, Closeds.coe_mk, Closeds.coe_mk]
  exact inseparable_iff_closure_eq.symm.trans inseparable_iff_eq

/-- The vanishing ideal of the closed complement of an open has that open as its support
complement. -/
@[simp↓]
theorem support_compl_vanishingIdeal_compl (V : X.Opens) :
    (vanishingIdeal V.compl).support.compl = V := by
  rw [support_vanishingIdeal, Opens.compl_compl]

/-- If the local ring at a point has positive Krull dimension, the vanishing ideal of its closure
has proper support. -/
theorem support_vanishingIdeal_closure_singleton_ne_top {p : X}
    (hdim : 0 < ringKrullDim (X.presheaf.stalk p)) :
    (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).support ≠ ⊤ := by
  intro h
  have hp : IsMax p := by
    intro q _
    rw [Scheme.le_iff_specializes]
    apply specializes_iff_mem_closure.mpr
    rw [← Closeds.coe_mk (closure {p}) isClosed_closure, ← coe_support_vanishingIdeal, h]
    exact Set.mem_univ q
  rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hp] at hdim
  exact (lt_irrefl 0) hdim

/-- The reduced induced closed subscheme structure on a closed subset is reduced. -/
instance isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  have (U : X.affineOpens) : IsReduced ((vanishingIdeal Z).subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        rw [vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _)
    exact inferInstanceAs (IsReduced (Spec (.of (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U))))
  -- The cover is indexed by the affine opens of `X`, with charts `Spec (Γ(X, U) ⧸ I(U))`; the
  -- instance argument is passed explicitly because its index type is not unfolded by search.
  exact @IsReduced.of_openCover _ (vanishingIdeal Z).subschemeCover.openCover this

/-- The reduced induced closed subscheme on an irreducible closed subset is irreducible. -/
theorem irreducibleSpace_subscheme_vanishingIdeal {Z : Closeds X}
    (hZ : IsIrreducible (Z : Set X)) : IrreducibleSpace (vanishingIdeal Z).subscheme :=
  -- The points of `I.subscheme` are those of the support of `I` (`subschemeι_apply`), here `Z`.
  Subtype.irreducibleSpace hZ

/-- The reduced induced closed subscheme on an irreducible closed subset is integral. -/
theorem isIntegral_subscheme_vanishingIdeal {Z : Closeds X} (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (vanishingIdeal Z).subscheme :=
  have := irreducibleSpace_subscheme_vanishingIdeal hZ
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The closure of a point, with its reduced induced closed subscheme structure, is integral. -/
instance isIntegral_subscheme_vanishingIdeal_closure_singleton (η : X) :
    IsIntegral (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme :=
  isIntegral_subscheme_vanishingIdeal isIrreducible_singleton.closure

/-- The generic point of the closure of a point {lean}`η`, with its reduced induced closed subscheme
structure, maps to {lean}`η`. -/
@[simp]
theorem subschemeι_genericPoint_vanishingIdeal_closure_singleton (η : X) :
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι
      (genericPoint (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme) = η := by
  have h := (genericPoint_spec (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme).image
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι.continuous
  rw [Set.image_univ, range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk,
    closure_closure] at h
  exact h.eq isGenericPoint_closure

/-- A point of {lean}`X` lies in the reduced closed complement of an open {lean}`V` if and only if
it lies outside {lean}`V`. -/
theorem mem_range_subschemeι_vanishingIdeal_compl_iff (V : X.Opens) (x : X) :
    x ∈ Set.range (vanishingIdeal V.compl).subschemeι ↔ x ∉ V := by
  rw [range_subschemeι, coe_support_vanishingIdeal]
  simp

/-- A point of {lean}`X` lies in the reduced closed complement of the range of an open immersion
{lean}`j` if and only if it lies outside the range of {lean}`j`. -/
theorem mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (x : X) :
    x ∈ Set.range (vanishingIdeal j.opensRange.compl).subschemeι ↔ x ∉ Set.range j := by
  rw [mem_range_subschemeι_vanishingIdeal_compl_iff, Scheme.Hom.mem_opensRange, Set.mem_range]

/-- A morphism {lean}`f` from a reduced scheme whose image lies in a closed subset {lean}`Z` kills
the vanishing ideal of {lean}`Z`, so it factors through the reduced induced closed subscheme on
{lean}`Z` ({name}`IsClosedImmersion.lift` along {name}`subschemeι`): a section vanishing on
{lean}`Z` pulls back to a section with empty nonvanishing locus, which is zero on a reduced scheme.
-/
theorem vanishingIdeal_le_ker_of_range_subset {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X)
    {Z : Closeds X} (h : Set.range f ⊆ Z) : vanishingIdeal Z ≤ f.ker := by
  refine le_ofIdeals_iff.mpr fun U s hs ↦ RingHom.mem_ker.mpr (eq_zero_of_basicOpen_eq_bot _ ?_)
  rw [← Scheme.preimage_basicOpen, eq_bot_iff]
  rintro y hy
  have hZ : f y ∈ X.zeroLocus (U := U.val) ((vanishingIdeal Z).ideal U) :=
    (mem_support_iff_of_mem (X.basicOpen_le s hy)).mp <| by
      rw [← SetLike.mem_coe, coe_support_vanishingIdeal]
      exact h ⟨y, rfl⟩
  exact (X.mem_zeroLocus_iff _ _).mp hZ s hs hy

/-- If a morphism $`f : Y \longrightarrow X` maps a closed subset {lean}`Z` of {lean}`Y` into a
closed subset {lean}`W` of {lean}`X`, then the vanishing ideal of {lean}`W` is contained in the
pushforward along {lean}`f` of the vanishing ideal of {lean}`Z`, so {lean}`f` restricts to a
morphism {name}`subschemeMap` of the reduced induced closed subschemes. -/
theorem vanishingIdeal_le_map_vanishingIdeal {Y : Scheme.{u}} (f : Y ⟶ X) {Z : Closeds Y}
    {W : Closeds X} (h : Set.MapsTo f Z W) : vanishingIdeal W ≤ (vanishingIdeal Z).map f := by
  rw [map_vanishingIdeal]
  exact vanishingIdeal_antimono (Closeds.closure_le.mpr h.image_subset)

/-- The kernel of a morphism from a reduced scheme is the vanishing ideal of the closure of its
topological image, so its scheme-theoretic image is the reduced induced closed subscheme on that
closure. No quasi-compactness is needed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range {Y : Scheme.{u}}
    [IsReduced Y] (f : Y ⟶ X) : f.ker = vanishingIdeal (.closure (Set.range f)) :=
  -- The kernel is the image of the zero ideal sheaf, which on a reduced scheme is the vanishing
  -- ideal of the whole space; images of vanishing ideals are computed by `map_vanishingIdeal`.
  calc f.ker = (⊥ : Y.IdealSheafData).map f := (map_bot f).symm
    _ = (vanishingIdeal ⊤).map f := by rw [vanishingIdeal_top, Y.nilradical_eq_bot]
    _ = vanishingIdeal (.closure (f '' (⊤ : Closeds Y))) := map_vanishingIdeal f ⊤
    _ = vanishingIdeal (.closure (Set.range f)) := by rw [Closeds.coe_top, Set.image_univ]

/-- A morphism $`f : Y \longrightarrow X` from a reduced scheme factors uniquely through the reduced
induced closed subscheme {lean}`(vanishingIdeal Z).subschemeι` on a closed subset {lean}`Z` if and
only if its set-theoretic image lies in {lean}`Z`. -/
theorem existsUnique_comp_subschemeι_vanishingIdeal_iff {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ X) (Z : Closeds X) :
    (∃! g : Y ⟶ (vanishingIdeal Z).subscheme, g ≫ (vanishingIdeal Z).subschemeι = f) ↔
      Set.range f ⊆ Z := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, hg, -⟩ _ ⟨y, rfl⟩
    have hmem : (vanishingIdeal Z).subschemeι (g y) ∈ Set.range (vanishingIdeal Z).subschemeι :=
      ⟨g y, rfl⟩
    rw [← hg, Scheme.Hom.comp_apply]
    rwa [range_subschemeι, coe_support_vanishingIdeal] at hmem
  · refine ⟨IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
      (by simpa using vanishingIdeal_le_ker_of_range_subset f hf),
      IsClosedImmersion.lift_fac _ _ _, fun g hg ↦ ?_⟩
    rw [← cancel_mono (vanishingIdeal Z).subschemeι, hg, IsClosedImmersion.lift_fac]

/-- A closed immersion from a reduced scheme with image {lean}`Z` identifies its source with the
reduced induced closed subscheme on {lean}`Z`. The canonical lift commutes with the inclusions by
{name}`IsClosedImmersion.lift_fac`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal
    {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X)
    [IsClosedImmersion f] {Z : Closeds X} (h : Set.range f = Z) :
    IsIso (IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
      (by simpa using vanishingIdeal_le_ker_of_range_subset f h.le)) := by
  let e := IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
    (by simpa using vanishingIdeal_le_ker_of_range_subset f h.le)
  have he : e ≫ (vanishingIdeal Z).subschemeι = f := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (e ≫ (vanishingIdeal Z).subschemeι) := by
    rw [he]
    infer_instance
  have := IsClosedImmersion.of_comp_isClosedImmersion e (vanishingIdeal Z).subschemeι
  have : Surjective e := by
    constructor
    intro y
    obtain ⟨z, hz⟩ := h.ge y.property
    refine ⟨z, (vanishingIdeal Z).subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he, subschemeι_apply, hz]
  exact isIso_of_isClosedImmersion_of_surjective e

/-- The reduction {lean}`X.nilradical.subscheme` of a scheme is reduced. -/
instance _root_.AlgebraicGeometry.Scheme.isReduced_subscheme_nilradical (X : Scheme.{u}) :
    IsReduced X.nilradical.subscheme := by
  rw [← vanishingIdeal_top]
  infer_instance

/-- A morphism from a reduced scheme kills the nilradical of its target, so it factors through the
reduction {lean}`X.nilradical.subscheme` ({name}`IsClosedImmersion.lift` along {name}`subschemeι`).
-/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nilradical_le_ker {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ X) : X.nilradical ≤ f.ker := by
  rw [← vanishingIdeal_top]
  exact vanishingIdeal_le_ker_of_range_subset f (by simp)

/-- Over an affine open {lean}`i : Spec A ⟶ X`, a lift {lean}`j` of
$`\operatorname{Spec}(A / \operatorname{nilradical}(A)) \longrightarrow \operatorname{Spec} A \longrightarrow X`
to the reduction {lean}`X.nilradical.subscheme` is an open immersion: it identifies
$`\operatorname{Spec}(A / \operatorname{nilradical}(A))` with the pullback of {lean}`i` along
{lean}`X.nilradical.subschemeι`. -/
theorem _root_.AlgebraicGeometry.Scheme.isOpenImmersion_of_comp_nilradical_subschemeι
    {A : CommRingCat.{u}} (i : Spec A ⟶ X) [IsOpenImmersion i]
    (j : Spec (.of (A ⧸ _root_.nilradical A)) ⟶ X.nilradical.subscheme)
    (hj : j ≫ X.nilradical.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical A))) ≫ i) :
    IsOpenImmersion j := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical A)))
  -- `j` is the composite of the comparison map `l` into the pullback with its second projection.
  let l := Limits.pullback.lift q j hj.symm
  have hl : l ≫ Limits.pullback.fst i X.nilradical.subschemeι = q :=
    Limits.pullback.lift_fst _ _ _
  have : IsClosedImmersion (l ≫ Limits.pullback.fst i X.nilradical.subschemeι) := by
    rw [hl]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := IsClosedImmersion.of_comp_isClosedImmersion l
    (Limits.pullback.fst i X.nilradical.subschemeι)
  have : Surjective l := by
    -- Every prime of `A` contains the nilradical, so `q` is surjective.
    have hq : Function.Surjective q := by
      rw [funext (Spec.map_apply _)]
      exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨y, hy⟩ := hq (Limits.pullback.fst i X.nilradical.subschemeι p)
    refine ⟨y, (Limits.pullback.fst i X.nilradical.subschemeι).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, hy]
  -- The pullback is reduced, being open in the reduction, so the surjective closed immersion `l`
  -- is an isomorphism.
  have : IsReduced (Limits.pullback i X.nilradical.subschemeι) :=
    isReduced_of_isOpenImmersion (Limits.pullback.snd i X.nilradical.subschemeι)
  have := isIso_of_isClosedImmersion_of_surjective l
  rw [← Limits.pullback.lift_snd q j hj.symm]
  infer_instance

/-- Along an open immersion $`j : U \longrightarrow X`, {lean}`(vanishingIdeal Z).comap j` is
{lean}`vanishingIdeal ⟨j ⁻¹' Z, Z.isClosed'.preimage j.continuous⟩`. -/
theorem comap_vanishingIdeal_of_isOpenImmersion {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (Z : Closeds X) :
    (vanishingIdeal Z).comap j = vanishingIdeal ⟨j ⁻¹' Z, Z.isClosed'.preimage j.continuous⟩ := by
  have hrad : ((vanishingIdeal Z).comap j).radical = (vanishingIdeal Z).comap j :=
    IdealSheafData.ext (funext fun W ↦ by
      rw [radical_ideal, ideal_comap_of_isOpenImmersion]
      exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical)
  rw [← hrad, ← vanishingIdeal_support]
  congr 1; ext u; simp [support_comap]

/-- If {lean}`η ∉ Set.range j` for an open immersion $`j : U \longrightarrow X`, then
{lean}`vanishingIdeal ⟨closure {η}, isClosed_closure⟩` pulls back to {lean}`(⊤ : U.IdealSheafData)`
on {lean}`U`. -/
theorem comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range {U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] {η : X} (hη : η ∉ Set.range j) :
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).comap j = ⊤ := by
  rw [comap_vanishingIdeal_of_isOpenImmersion, ← vanishingIdeal_bot]
  congr 1; ext u
  simp only [Closeds.coe_mk, Closeds.coe_bot, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦
    hη ((specializes_iff_mem_closure.mpr hmem).mem_open j.isOpenEmbedding.isOpen_range ⟨u, rfl⟩)

/-- Along an open immersion $`j : U \longrightarrow X`, {name}`vanishingIdeal` of
$`\operatorname{closure}(\{j(u)\})` pulls back to {name}`vanishingIdeal` of
$`\operatorname{closure}(\{u\})`. -/
@[simp] theorem comap_vanishingIdeal_closure_singleton_apply {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (u : U) :
    (vanishingIdeal ⟨closure {j u}, isClosed_closure⟩).comap j =
      vanishingIdeal ⟨closure {u}, isClosed_closure⟩ := by
  rw [comap_vanishingIdeal_of_isOpenImmersion]
  congr 1; ext v
  simp only [Closeds.coe_mk, Set.mem_preimage]
  rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
    Set.mem_preimage]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Reduced closed complements of opens -/

variable {X Z : Scheme.{u}} (f : Z ⟶ X) (W : X.Opens)

/-- For a morphism $`f : Z \longrightarrow X` and an open {lean}`W` of {lean}`X`, the reduced closed
subscheme of {lean}`Z` on the complement of {lean}`f ⁻¹ᵁ W`, mapped to {lean}`X` by {lean}`f`. Its
image is {lean}`Set.range f \ W` ({forward}`range_sdiffι`), and it is an immersion when {lean}`f`
is. -/
noncomputable def sdiffι : (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subscheme ⟶ X :=
  (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subschemeι ≫ f

/-- {lean}`f.sdiffι W` is the inclusion of the reduced closed subscheme on the complement of
{lean}`f ⁻¹ᵁ W` followed by {lean}`f`. -/
@[reassoc]
lemma subschemeι_comp_eq_sdiffι :
    (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subschemeι ≫ f = f.sdiffι W :=
  (rfl)

instance isImmersion_sdiffι [IsImmersion f] : IsImmersion (f.sdiffι W) := by
  rw [← subschemeι_comp_eq_sdiffι]
  infer_instance

@[simp]
lemma range_sdiffι : Set.range (f.sdiffι W) = Set.range f \ W := by
  simp [← subschemeι_comp_eq_sdiffι, Set.range_comp, Set.image_compl_preimage]

end AlgebraicGeometry.Scheme.Hom
