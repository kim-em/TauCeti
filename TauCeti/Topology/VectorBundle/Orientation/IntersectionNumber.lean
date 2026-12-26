/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Derivative
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom class along a map meeting the zero section transversally

Let $`E \to B` be a real vector bundle of rank $`n + 1` with orientation $`o`, let $`u` be a local
orientation in degree $`n + 1` at a point $`z` of a space $`N`, such as the local orientation
$`\operatorname{oN}(z)` of a homological orientation $`\operatorname{oN}` of a manifold of dimension
$`n + 1`, and let $`h : U \to E` be a continuous map on an open neighbourhood $`U` of $`z` which
meets the zero section of $`E` at $`z` and nowhere else in $`U`. Then $`h` is a map of pairs
$`(U, U \setminus \{z\}) \to (E, E_0)` into the Thom pair, and the Kronecker pairing of the
pull-back of the Thom class $`U_E` along it with $`u` is an integer: the local intersection number
of $`h` with the zero section at $`z`. This is the local term of the sum formula for the evaluation
of a Thom class along a map with finite preimage of the zero section
({name}`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval`),
and of its form for the tubular extension of a Thom class
({name}`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`).

This file computes that integer at a transverse point: it is $`1` or $`-1` according as the
derivative of $`h` normal to the zero section preserves or reverses the orientations.

* *In coordinates.* Let $`e` be a linear trivialization of $`E` whose base set contains the image of
  $`U` under $`\pi \circ h` and which reads the orientation of every fibre met by $`h` as the
  orientation $`\omega` of $`F`, and let $`\varphi` be a chart of $`N` with values in $`F`, defined
  on $`U`, which carries the local orientation $`u` to the local orientation of $`F` selected by
  $`\omega` (after translating $`\varphi z` to the origin). If the fibre coordinate of $`h` read in
  these coordinates, a map $`H : F \to F` with $`H(\varphi(x)) = \operatorname{pr}_2(e(h(x)))` on
  $`U`, is differentiable at $`\varphi z` with derivative $`A` of nonzero determinant, then the
  pairing is $`\operatorname{sign}(\det A)`
  ({forward}`TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det`).

The map $`h` need not be a section. For a section $`s` of $`E` over $`N` itself, the pairing is the
local index of $`s`
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.SectionIndex")}`TauCeti.VectorBundleOrientation.sectionIndex`),
and this is its computation at a transverse zero
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree")}`TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt`).
For a lift $`h` through a tube $`\Phi : E \to X` around $`f : B \to X` of a map $`g : N \to X`, the
pairing is the local term at $`z` of the evaluation of the tubular extension of the Thom class on
$`g_*[N]` ({name}`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`). So a transverse
intersection point of $`g` with the core $`f(B)` of the tube contributes the orientation sign of the
normal derivative, $`\pm1`
({forward}`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det`),
and when $`g^{-1}(f(B))` is finite and every intersection is transverse, the tubular extension of
the Thom class evaluated on $`g_*[N]` is the signed count of the intersection points, by
{name}`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`.

The proof pulls the Thom class back to the generator of $`H^{n+1}(F, F \setminus \{0\}; \mathbb{Z})`
selected by $`\omega` along the fibre coordinate of $`h`
({name}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo`),
which turns the pairing into a pairing in the fibre
({forward (full := TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap)}`VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap`),
and computes the action of the fibre coordinate on local homology at $`z` by the sign of its
Jacobian in the oriented chart
({name}`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul`).

## Main results

* {forward (full := TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap)}`VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap`:
  in a trivialization reading the orientation as $`\omega`, the local intersection number is the
  pairing of the generator selected by $`\omega` with the image of the local homology class under
  the fibre coordinate.
* {forward}`TauCeti.VectorBundleOrientation.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det`:
  at a transverse point, the local intersection number of a map with the zero section is the sign of
  the Jacobian determinant of its fibre coordinate in oriented coordinates.
* {forward}`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det`:
  at a transverse intersection point with the core of a tube, the local term of the evaluation of
  the tubular extension of the Thom class is the same sign.

## References

* G. E. Bredon, _Topology and Geometry_, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (local intersection numbers at transverse intersection points).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §11.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology

universe w

namespace TauCeti

namespace VectorBundleOrientation

variable {N : Type w} [TopologicalSpace N] [T1Space N] {n : ℕ}
  {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- *The local intersection number as a pairing in the fibre.* Let $`h : U \to E` be a continuous
map on an open neighbourhood {lean}`U` of {lean}`z` which meets the zero section at {lean}`z` and
nowhere else in {lean}`U`, and let {lean}`e` be a linear trivialization whose base set contains
every $`\pi(h(x))` and which reads the orientation of each fibre $`E_{\pi(h(x))}` as the orientation
{lean}`ω` of {lean}`F`. Then the pull-back of the Thom class along
$`h : (U, U \setminus \{z\}) \to (E, E_0)`, paired with a class {lean}`c` of
$`H_{n+1}(N, N \setminus \{z\}; \mathbb{Z})` read in $`H_{n+1}(U, U \setminus \{z\}; \mathbb{Z})`
through excision, is the pairing of the generator of $`H^{n+1}(F, F \setminus \{0\}; \mathbb{Z})`
selected by {lean}`ω` with the image of {lean}`c` under the fibre coordinate
{lean}`∀ x, σ x = (e (h x)).2` of {lean}`h`. -/
theorem singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap {z : N} {U : Set N}
    (hU : IsOpen U) (hz : z ∈ U) (h : C(U, TotalSpace F E))
    (hh : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0) (hUe : ∀ x, (h x).proj ∈ e.baseSet)
    {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω) (σ : C(U, F))
    (hσ : ∀ x, σ x = (e (h x)).2) (hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩})
    (c : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({z} : Set N)
      (n + 1)) :
    ((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv c) =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularKronecker ℤ (n + 1)
        (ω.localCohomologyClass hF)).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) σ hσz (n + 1)
          ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
            hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv c)) := by
  rw [o.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo hF h e
    (W := range fun x ↦ (h x).proj) (by rintro _ ⟨x, rfl⟩; exact hUe x) (fun x ↦ ⟨x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ho x) hh σ hσ,
    TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    localHomologyMap_def]

/-- *The local intersection number with the zero section at a transverse point is the sign of the
Jacobian.* Let $`h : U \to E` be a continuous map on an open neighbourhood {lean}`U` of {lean}`z`,
inside the source of a chart {lean}`φ` of {lean}`N` with values in {lean}`F`, which meets the zero
section at {lean}`z` and nowhere else in {lean}`U`. Let {lean}`e` be a linear trivialization whose
base set contains every $`\pi(h(x))` and which reads the orientation of each fibre $`E_{\pi(h(x))}`
as the orientation {lean}`ω` of {lean}`F`, and suppose that {lean}`φ`, followed by the translation
taking {lean}`φ z` to the origin, carries a local orientation {lean}`u` of {lean}`N` at {lean}`z` to
the local orientation of {lean}`F` selected by {lean}`ω`. If the fibre coordinate of {lean}`h` read
in {lean}`φ`, a map $`H : F \to F` with $`H(\varphi(x)) = \operatorname{pr}_2(e(h(x)))` for
$`x \in U`, is differentiable at {lean}`φ z` with derivative {lean}`A` of nonzero determinant, then
the pull-back of the Thom class along $`h : (U, U \setminus \{z\}) \to (E, E_0)`, paired with
{lean}`u` read in $`H_{n+1}(U, U \setminus \{z\}; \mathbb{Z})` through excision, is
$`\operatorname{sign}(\det A)`. -/
theorem singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (h : C(U, TotalSpace F E))
    (hh : ∀ x ∉ ({⟨z, hz⟩} : Set U), (h x).snd ≠ 0) (hhz : (h ⟨z, hz⟩).snd = 0)
    (hUe : ∀ x, (h x).proj ∈ e.baseSet) {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω)
    (u : LocalOrientation N z (n + 1))
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (φ.preimage_sub_zero_subset (hUφ hz)) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm u).val =
      (ω.localOrientation hF).val)
    {H : F → F} (hH : ∀ x : U, H (φ x) = (e (h x)).2) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0) :
    (((TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of U))).singularKronecker ℤ (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero h hh) (n + 1)
          (o.thomClass hF))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ (n + 1)).inv u.val)).down =
      SignType.sign A.det := by
  -- The fibre coordinate `σ x = (e (h x)).2` of `h`, a map of pairs `(U, U ∖ {z}) ⟶ (F, F ∖ {0})`.
  obtain ⟨σ, hσ⟩ : ∃ σ : C(U, F), ∀ x, σ x = (e (h x)).2 :=
    ⟨⟨fun x ↦ (e (h x)).2, continuous_snd.comp
      (e.continuousOn.comp_continuous h.continuous fun x ↦ e.mem_source.2 (hUe x))⟩, fun _ ↦ rfl⟩
  have hσz : σ ⁻¹' ({0} : Set F) ⊆ {⟨z, hz⟩} := fun x hx ↦
    by_contra fun hne ↦ mapsTo_compl_of_eq_trivialization_snd h hUe hh e subset_rfl hσ hne hx
  -- The pairing is that of the generator selected by `ω` with the image of `u` under `σ`.
  rw [o.singularKronecker_thomPairMapOfNeZero_thomClass_eq_localHomologyMap hF e hU hz h hh hUe ho
      σ hσ hσz, ← IsOpenEmbedding.coe_localOrientationEquiv_symm,
    localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul hF φ hU hz hUφ u hφ σ hσz
      ((hσ _).trans ((e.snd_apply_eq_zero_iff ℝ (hUe _)).2 hhz)) (fun x ↦ (hH x).trans (hσ x).symm)
      hA hdet, ω.kronecker_localCohomologyClass_zsmul hF]

end VectorBundleOrientation

namespace HomologicalOrientation

variable {N : Type} [TopologicalSpace N] [T2Space N] {n : ℕ}
  {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (oN : HomologicalOrientation N E' (n + 1))
  {X : Type} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

/-- *A transverse intersection point with the core of a tube contributes the orientation sign.* Let
$`\Phi : E \to X` be a tube around $`f : B \to X`, let $`g : N \to X`, and let {lean}`U` be an open
neighbourhood of a point {lean}`z` of $`g^{-1}(f(B))`, inside the source of a chart {lean}`φ` of
{lean}`N` with values in {lean}`F`, which {lean}`g` maps into $`f(B)` only at {lean}`z`. Let
$`h : U \to E` lift {lean}`g` through {lean}`Φ`, and let {lean}`e` be a linear trivialization whose
base set contains every $`\pi(h(x))` and which reads the orientation of each fibre $`E_{\pi(h(x))}`
as the orientation {lean}`ω` of {lean}`F`. Suppose that {lean}`φ`, followed by the translation
taking {lean}`φ z` to the origin, carries {lean}`oN z` to the local orientation of {lean}`F`
selected by {lean}`ω`. If the fibre coordinate of {lean}`h` read in {lean}`φ`, a map $`H : F \to F`
with $`H(\varphi(x)) = \operatorname{pr}_2(e(h(x)))` for $`x \in U`, is differentiable at
{lean}`φ z` with derivative {lean}`A` of nonzero determinant, then the local evaluation at {lean}`z`
along {lean}`g` of the class of $`(X, X \setminus f(B))` corresponding to the Thom class is
$`\operatorname{sign}(\det A)`. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_eq_sign_det (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (g : C(N, X))
    (φ : OpenPartialHomeomorph N F) {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U)
    (hUφ : U ⊆ φ.source) (hUz : ∀ x ∈ U, g x ∈ range f → x = z) (hgz : g z ∈ range f)
    (h : C(U, TotalSpace F E)) (hh : ∀ x, Φ (h x) = g x) (hUe : ∀ x, (h x).proj ∈ e.baseSet)
    {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ x, e.mapOrientation (Fin (n + 1)) (hUe x) (o (h x).proj) = ω)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (φ.preimage_sub_zero_subset (hUφ hz)) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hUφ hz⟩
          (n + 1)).symm (oN z)).val =
      (ω.localOrientation hF).val)
    {H : F → F} (hH : ∀ x : U, H (φ x) = (e (h x)).2) {A : F →L[ℝ] F}
    (hA : HasFDerivAt H A (φ z)) (hdet : A.det ≠ 0) :
    (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E
          hΦ hΦf hf (n + 1)).inv (o.thomClass hF)) g z).down =
      SignType.sign A.det := by
  rw [oN.localEval_tubeCohomologyIso_inv _ hΦ hΦf hf g hU hz hUz h hh]
  -- The lift meets the zero section at `z`, since `g z` lies on the core and `Φ` is injective.
  obtain ⟨b, hb⟩ := hgz
  have hzb : h ⟨z, hz⟩ = zeroSection F E b :=
    hΦ.injective ((hh _).trans (hb.symm.trans (hΦf b).symm))
  exact o.singularKronecker_thomPairMapOfNeZero_thomClass_eq_sign_det hF e φ hU hz hUφ h _
    (by rw [hzb, zeroSection_snd]) hUe ho (oN z) hφ hH hA hdet

end HomologicalOrientation

end TauCeti
