/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Diagonal
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.TwoSheets
public import TauCeti.Geometry.Manifold.Orientation.Cover.LivesOver
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental class of the orientation cover with pulled-back orientation coefficients

Let $`M` be a compact boundaryless smooth manifold of dimension $`n + 1`, orientable or not, with
orientation double cover $`\pi : M' \to M`, deck involution $`\tau` and orientation local system
$`o(TM)`, the sign local system of $`\tau`. The cover is a fibration over $`M` whose fibres are two
points, and its total space carries the fundamental class $`[M'] \in H_{n+1}(M'; \mathbb{Z})`
({name}`TauCeti.Manifold.OrientationCover.coverFundamentalClass`). Over a base that need not be
orientable, Barraud, Damian, Humilière and Oancea read the classes of a total space with the
coefficients $`\pi^* o(TM)` pulled back from the base, and ask whether they live over the twisted
fundamental class $`[M]_{\mathrm{or}} \in H_{n+1}(M; o(TM))`
({name}`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`).

On the cover, $`\pi^* o(TM)` has a tautological flat section: a point $`x` of $`M'` is an
orientation of $`T_{\pi x} M`, and the function on the fibre over $`\pi x` taking the value $`1` at
$`x` and $`-1` at $`\tau x` is an element of the fibre of $`o(TM)` there
({name}`IsCoveringMap.signLocalSystemDiagonal`). Through it $`[M']` becomes a class
$`[M']_{\pi} \in H_{n+1}(M'; \pi^* o(TM))`
({forward}`TauCeti.Manifold.OrientationCover.pullbackCoverFundamentalClass`). Pushed forward to the
base it is twice the twisted fundamental class ($`\pi_*[M']_{\pi} = 2 \cdot [M]_{\mathrm{or}}`,
{forward}`TauCeti.Manifold.OrientationCover.twistedHomologyMap_projHom_pullbackCoverFundamentalClass`):
pushing forward along the section is the identification of the homology of the cover with the
homology of $`M` twisted by the permutation local system, followed by antisymmetrization
({name}`IsCoveringMap.sectionHomologyMap_signLocalSystemDiagonal_apply`), which carries $`[M']` to
$`2 \cdot [M]_{\mathrm{or}}`
({name (full := TauCeti.Manifold.OrientationCover.permutationLocalSystemToSign_coverFundamentalClass)}`OrientationCover.permutationLocalSystemToSign_coverFundamentalClass`).

Hence $`[M']_{\pi}` lives over the fundamental class of $`M` at every point $`b`
({forward}`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_pullbackCoverFundamentalClass`):
its localization $`H_{n+1}(M'; \pi^* o(TM)) \to H_{n+1}(M', M' \setminus \pi^{-1}(b); \pi^* o(TM))`
at the fibre is nonzero. Carried to the twisted local homology of $`M` at $`b` and contracted to
$`\mathbb{Z}` by {name}`TauCeti.Manifold.OrientationCover.twistedLocalContraction`, that
localization is $`2`
({forward (full := TauCeti.Manifold.OrientationCover.twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass)}`twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
in the namespace {name}`TauCeti.Manifold.OrientationCover`). Untwisted, the push-forward of $`[M']`
vanishes, $`\pi_*[M'] = 0` in $`H_{n+1}(M; \mathbb{Z})`
({name}`TauCeti.Manifold.OrientationCover.homologyMap_projHom_coverFundamentalClass`): through a
local orientation at $`b` the two sheets read $`\varepsilon` and $`-\varepsilon` for a unit
$`\varepsilon`, as
{name (scope := "TauCeti.AlgebraicTopology.Singular.Transfer.RealProjective")}`TauCeti.RealProjectiveSpace.exists_unit_localHomologyIsoOfIsLocalHomeomorph_hom_antipode_of_even`
shows for the even-dimensional real projective spaces. For $`M = \mathbb{R}P^2`, whose orientation
cover is the double cover $`S^2 \to \mathbb{R}P^2`, $`[S^2]` with $`\pi\cdot o` coefficients lives
over $`[\mathbb{R}P^2]_{\mathrm{or}}`, although $`\mathbb{R}P^2` has no integral fundamental class.

The twisted reading $`2` is the sum of the readings of the two sheets over $`b`. The reading of a
class on the sheet through a point $`x` of the cover
({forward}`TauCeti.Manifold.OrientationCover.sheetReading`) localizes it at $`x`, carries it to the
twisted local homology of $`M` at $`\pi x` by the sheet through $`x`
({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`), and contracts.
The readings at $`x` and at $`\tau x` add up to the reading of the fibre
({forward}`TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`), by the
decomposition of local homology along a fibre of two points
({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`).
Each reading of $`[M']_{\pi}` is a unit of $`\mathbb{Z}`
({forward}`TauCeti.Manifold.OrientationCover.isUnit_sheetReading_pullbackCoverFundamentalClass`):
the tautological section identifies $`\pi^* o(TM)` with the constant system $`\mathbb{Z}`
({name}`IsCoveringMap.isIso_signLocalSystemDiagonal`), under which the localization of $`[M']_{\pi}`
at $`x` is the local orientation of the cover. Two units of $`\mathbb{Z}` with sum $`2` are both
$`1`, so $`[M']_{\pi}` reads $`1` on every sheet
({forward}`TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`): read
sheet by sheet, its localization at the fibre over $`b` is $`(1, 1)`.

## Main definitions

* {forward}`TauCeti.Manifold.OrientationCover.pullbackCoverFundamentalClass`: the class
  $`[M']_{\pi} \in H_{n+1}(M'; \pi^* o(TM))`.
* {forward}`TauCeti.Manifold.OrientationCover.sheetReading`: the reading of a class of
  $`H_{n+1}(M'; \pi^* o(TM))` on the sheet through a point of the cover.

## Main results

* {forward}`TauCeti.Manifold.OrientationCover.twistedHomologyMap_projHom_pullbackCoverFundamentalClass`:
  $`\pi_*[M']_{\pi} = 2 \cdot [M]_{\mathrm{or}}`.
* {forward}`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_pullbackCoverFundamentalClass`:
  $`[M']_{\pi}` lives over the fundamental class of $`M` at every point.
* {forward (full := TauCeti.Manifold.OrientationCover.twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass)}`twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
  in the namespace {name}`TauCeti.Manifold.OrientationCover`: its localization at the fibre over
  $`b`, read in the twisted local homology of $`M` at $`b`, contracts to $`2`.
* {forward}`TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`: the readings of
  the two sheets over a point add up to the reading of the fibre.
* {forward}`TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`:
  $`[M']_{\pi}` reads $`1` on every sheet.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and Example 2.4).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]

variable (M) in
/-- *The fundamental class of the orientation cover with pulled-back orientation coefficients*: the
class $`[M']_{\pi} \in H_{n+1}(M'; \pi^* o(TM))` given by $`[M']` and the tautological flat section
of $`\pi^* o(TM)`, whose value at an orientation $`x` of $`T_{\pi x} M` is the function on the fibre
taking the value $`1` at $`x` and $`-1` at the opposite orientation. -/
def pullbackCoverFundamentalClass :
    twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1) :=
  (twistedHomologyCoefficientMap ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck)
        (n + 1)).hom
    ((twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom (coverFundamentalClass M hE))

/-- $`[M']_{\pi}` is the image of $`[M']` under the change of coefficients along the tautological
flat section of $`\pi^* o(TM)`. -/
theorem pullbackCoverFundamentalClass_def :
    pullbackCoverFundamentalClass M hE =
      (twistedHomologyCoefficientMap ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
          VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck)
            (n + 1)).hom
        ((twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
          (coverFundamentalClass M hE)) :=
  (rfl)

/-- *The projection of the orientation cover carries $`[M']_{\pi}` to twice the twisted fundamental
class*: $`\pi_*[M']_{\pi} = 2 \cdot [M]_{\mathrm{or}}` in $`H_{n+1}(M; o(TM))`. Pushing forward
along the tautological section is the identification of the homology of the cover with the homology
of {lean}`M` twisted by the permutation local system, followed by antisymmetrization, and
antisymmetrization carries $`[M']` to $`2 \cdot [M]_{\mathrm{or}}`. -/
theorem twistedHomologyMap_projHom_pullbackCoverFundamentalClass :
    (twistedHomologyMap (projHom M) ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          (pullbackCoverFundamentalClass M hE) =
      (2 : ℤ) • twistedFundamentalClass M hE := by
  have h := (isCoveringMap_projHom E M).sectionHomologyMap_signLocalSystemDiagonal_apply ℤ
    VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
    (coverFundamentalClass M hE)
  rw [sectionHomologyMap_def] at h
  simp only [ModuleCat.hom_comp] at h
  rw [pullbackCoverFundamentalClass_def, ← permutationLocalSystemToSign_coverFundamentalClass hE]
  -- `[M']` lies in the singular homology of the cover, which is only definitionally the source of
  -- `twistedHomologyConstantIso`, so `LinearMap.comp_apply` cannot rewrite `h`; the composite in
  -- `h` is matched against the goal as a term instead.
  exact h

/-- *The localization of $`[M']_{\pi}` at the fibre over {lean}`b`, read at {lean}`b`, contracts to
$`2`.* The localization of $`[M']_{\pi}` at the fibre $`\pi^{-1}(b)`, a class of
$`H_{n+1}(M', M' \setminus \pi^{-1}(b); \pi^* o(TM))`, is carried by $`\pi` to the twisted local
homology $`H_{n+1}(M, M \setminus \{b\}; o(TM))`, where the contraction of the two orientation
factors ({name}`TauCeti.Manifold.OrientationCover.twistedLocalContraction`) reads it as $`2`, the
sum of the readings of the two sheets over {lean}`b`. Untwisted, the push-forward of $`[M']`
vanishes, $`\pi_*[M'] = 0`
({name}`TauCeti.Manifold.OrientationCover.homologyMap_projHom_coverFundamentalClass`).
-/
theorem twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass
    (b : M) :
    twistedLocalContraction M hE b
        ((TopPair.twistedHomologyMap
            (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) b)
            ((isCoveringMap_projHom E M).signLocalSystem ℤ _
              VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ
              _ VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M) b
                (n + 1)).hom (pullbackCoverFundamentalClass M hE))) =
      2 := by
  -- Localization at the fibre commutes with the push-forward along `π`.
  have hloc := congrArg (fun φ ↦ φ.hom (pullbackCoverFundamentalClass M hE))
    (twistedHomologyMap_comp_fiberLocalization (projHom M)
      (Function.id_comp (projHom (E := E) M)) b ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hloc
  -- The relative group of `M` is stated on the ambient space of a pair, which is `M` only up to
  -- unfolding, so the naturality square is applied as a term rather than by rewriting.
  refine (congrArg (twistedLocalContraction M hE b) hloc.symm).trans ?_
  rw [twistedHomologyMap_projHom_pullbackCoverFundamentalClass, map_zsmul, map_zsmul,
    twistedLocalContraction_fiberLocalization_twistedFundamentalClass, smul_eq_mul, mul_one]

/-- *$`[M']_{\pi}` lives over the fundamental class of {lean}`M`* at every point {lean}`b`: its
localization at the fibre $`\pi^{-1}(b)` is nonzero, since its push-forward to the twisted local
homology of {lean}`M` at {lean}`b` contracts to $`2`. This holds whether or not {lean}`M` is
orientable; for $`M = \mathbb{R}P^2` the cover is the double cover $`S^2 \to \mathbb{R}P^2`, and
$`[S^2]` with coefficients pulled back from the orientation local system of $`\mathbb{R}P^2` lives
over $`[\mathbb{R}P^2]_{\mathrm{or}}`. -/
theorem livesOverFundamentalClass_pullbackCoverFundamentalClass (b : M) :
    ((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck)).LivesOverFundamentalClass (projHom M) b
        (pullbackCoverFundamentalClass M hE) := by
  refine (LocalCoefficientSystem.livesOverFundamentalClass_iff _ _ _ _).2 fun h ↦
    (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  have h2 :=
    twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass hE b
  rw [h] at h2
  exact h2.symm.trans ((congrArg (twistedLocalContraction M hE b) (map_zero _)).trans (map_zero _))

/-! ### The readings of the two sheets -/

include hE in
/-- Restricting from {lean}`({b'} : Set M)` to {lean}`({b} : Set M)` for $`b = b'` does not change
the contraction. -/
private theorem twistedLocalContraction_twistedHomologyComplRestriction {b b' : M} (h : b = b')
    (α : (TopPair.ofSubset (({b'} : Set (TopCat.of M))ᶜ)).twistedHomology
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1)) :
    twistedLocalContraction M hE b
        ((((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedHomologyComplRestriction
            (Set.singleton_subset_singleton.2 h) (n + 1)).hom α) =
      twistedLocalContraction M hE b' α := by
  subst h
  rw [twistedHomologyComplRestriction_refl]
  -- The contraction is stated on the pair along `id ⁻¹' {b}`, which is `{b}` by definition.
  rfl

variable (M) in
/-- *The reading of a class of the orientation cover on the sheet through {lean}`x`.* A class of
$`H_{n+1}(M'; \pi^* o(TM))` is localized at the point {lean}`x` of the cover, carried to the twisted
local homology $`H_{n+1}(M, M \setminus \{\pi x\}; o(TM))` of {lean}`M` by the sheet of the cover
through {lean}`x`
({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`), and contracted
to $`\mathbb{Z}` ({name}`TauCeti.Manifold.OrientationCover.twistedLocalContraction`). The readings
of the two sheets over a point add up to the contraction of the localization at the fibre
({forward}`TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`). -/
def sheetReading (x : OrientationCover 𝓘(ℝ, E) M) :
    twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1) →ₗ[ℤ] ℤ :=
  twistedLocalContraction M hE (projHom M x) ∘ₗ
    (((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
        (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).hom.hom ∘ₗ
      ((TopPair.ofSubset (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ).twistedHomologyπ
        _ (n + 1)).hom

/-- The reading on the sheet through {lean}`x` is localization at {lean}`x`, followed by the
identification of the sheet and the contraction. -/
theorem sheetReading_apply (x : OrientationCover 𝓘(ℝ, E) M)
    (α : twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1)) :
    sheetReading M hE x α =
      twistedLocalContraction M hE (projHom M x)
        ((((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
            (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).hom.hom
          (((TopPair.ofSubset
            (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ).twistedHomologyπ
              _ (n + 1)).hom α)) :=
  (rfl)

/-- *The readings of the two sheets over a point add up to the reading of the fibre.* For a point
{lean}`x` of the orientation cover and a class {lean}`α` of $`H_{n+1}(M'; \pi^* o(TM))`, the
readings of {lean}`α` on the sheets through {lean}`x` and through $`\tau x` add up to the
contraction of the localization of {lean}`α` at the fibre $`\pi^{-1}(\pi x) = \{x, \tau x\}`,
carried to {lean}`M` by $`\pi`. -/
theorem sheetReading_add_sheetReading_deck (x : OrientationCover 𝓘(ℝ, E) M)
    (α : twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1)) :
    sheetReading M hE x α + sheetReading M hE (VectorBundleOrientationCover.deck x) α =
      twistedLocalContraction M hE (projHom M x)
        ((TopPair.twistedHomologyMap
            (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) (projHom M x))
            ((isCoveringMap_projHom E M).signLocalSystem ℤ _
              VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ
              _ VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M)
                (projHom M x) (n + 1)).hom α)) := by
  have hπ := (isCoveringMap_projHom E M).isLocalHomeomorph
  have hx' : projHom M (VectorBundleOrientationCover.deck x) = projHom M x :=
    congrFun VectorBundleOrientationCover.proj_comp_deck x
  have hxx' : x ≠ VectorBundleOrientationCover.deck x :=
    fun h ↦ VectorBundleOrientationCover.deck_ne_self x h.symm
  have hfib : projHom M ⁻¹' {projHom M x} ⊆ {x, VectorBundleOrientationCover.deck x} :=
    fun _ hy ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) hy
  have hS : ({x, VectorBundleOrientationCover.deck x} : Set (OrientationCover 𝓘(ℝ, E) M)) ⊆
      projHom M ⁻¹' (id ⁻¹' {projHom M x}) := by
    rintro y (rfl | rfl)
    · rfl
    · exact hx'
  -- The map from the fibre is the restriction to `{x, τ x}` followed by the map of `π`, which is
  -- the sum over the two sheets.
  have hmap : TopPair.twistedHomologyMap
      (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) (projHom M x))
        ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck) (n + 1) =
      ((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)).twistedHomologyComplRestriction hS (n + 1) ≫
        ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyMap (projHom M) hfib
            (n + 1) :=
    (twistedLocalHomologyMap_def _ (projHom M) (hfib.trans hS) (n + 1)).symm.trans
      (twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ (projHom M) hS hfib
        (n + 1)).symm
  rw [twistedLocalHomologyMap_eq_add_of_preimage_subset_pair _ hπ hxx' hx' hfib,
    Preadditive.comp_add] at hmap
  have h := congrArg (fun φ ↦ twistedLocalContraction M hE (projHom M x)
    ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M) (projHom M x)
        (n + 1) ≫ φ).hom α)) hmap
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.comp_apply,
    map_add] at h
  refine Eq.trans ?_ h.symm
  rw [sheetReading_apply, sheetReading_apply]
  congr 1
  -- Localizing at the fibre and restricting to a point of it is localizing at that point; the
  -- pairs along `{y}` and along its image in the fibre agree only up to unfolding, so `erw`.
  · erw [twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedHomologyπ_comp_twistedHomologyComplRestriction_apply]
  · erw [twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedLocalContraction_twistedHomologyComplRestriction hE hx'.symm]

/-- *$`[M']_{\pi}` reads a unit on every sheet.* The localization of $`[M']_{\pi}` at a point
{lean}`x` of the cover generates the twisted local homology there: the tautological section
identifies $`\pi^* o(TM)` with the constant system $`\mathbb{Z}` on $`M'`, under which the
localization of $`[M']_{\pi}` is the local orientation of the cover at {lean}`x`. Identifying the
sheet through {lean}`x` and contracting are isomorphisms onto $`\mathbb{Z}`, so the reading is a
unit. -/
theorem isUnit_sheetReading_pullbackCoverFundamentalClass (x : OrientationCover 𝓘(ℝ, E) M) :
    IsUnit (sheetReading M hE x (pullbackCoverFundamentalClass M hE)) := by
  -- The tautological section is an isomorphism of local systems on the cover.
  have : IsIso ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck) :=
    (isCoveringMap_projHom E M).isIso_signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
      VectorBundleOrientationCover.deck_ne_self
      (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) h)
  set P := TopPair.ofSubset (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ
  set s := (isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
    VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
  -- The reading of `[M']_π` at `x` is the image of the local orientation of the cover at `x`
  -- under a bijective linear map to `ℤ`.
  let e := ((P.twistedHomologyConstantIso (ModuleCat.of ℤ ℤ) (n + 1)).symm ≪≫
    P.twistedHomologyCoefficientIso (asIso s) (n + 1) ≪≫
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
          (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).toLinearEquiv
  let f := twistedLocalContraction M hE (projHom M x) ∘ₗ e.toLinearMap
  have hf : Function.Bijective f := (bijective_twistedLocalContraction hE _).comp e.bijective
  have hread : sheetReading M hE x (pullbackCoverFundamentalClass M hE) =
      f (singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) x (n + 1)
        (coverFundamentalClass M hE)) := by
    set c := (twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
      (coverFundamentalClass M hE)
    -- Localization at `x` commutes with the change of coefficients along `s` and with the
    -- comparison of constant coefficients with singular homology.
    have h₁ := congrArg (fun φ ↦ φ.hom c) (P.twistedHomologyπ_comp_twistedHomologyCoefficientMap s
      (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    have h₃ : (P.twistedHomologyπ _ (n + 1)).hom c =
        (P.twistedHomologyConstantIso (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) x (n + 1)
            (coverFundamentalClass M hE)) := by
      rw [singularHomologyToLocalHomology_eq_singularHomologyπ]
      exact twistedHomologyπ_twistedHomologyConstantIso_inv_apply _ _ _ _
    rw [sheetReading_apply, pullbackCoverFundamentalClass_def]
    -- The coefficient system of the pair `P` is the constant system on `M'` only up to unfolding,
    -- so `h₁` and `h₃` are rewritten with `erw`.
    erw [← h₁, h₃]
    simp only [f, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_apply,
      Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, TopPair.twistedHomologyCoefficientIso_hom,
      asIso_hom]
  have hspan := (isFundamentalClass_iff _).1 (isFundamentalClass_coverFundamentalClass hE) x
  refine Ideal.span_singleton_eq_top.1 ?_
  rw [← Ideal.submodule_span_eq, hread, ← Set.image_singleton, ← Submodule.map_span, hspan,
    Submodule.map_top, LinearMap.range_eq_top.2 hf.2]

/-- *$`[M']_{\pi}` reads $`1` on every sheet.* For every point {lean}`x` of the orientation cover,
the localization of $`[M']_{\pi}` at {lean}`x`, carried to {lean}`M` by the sheet through {lean}`x`
and contracted, is $`1`. The two sheets over $`b` read $`1` each, so read sheet by sheet the
localization of $`[M']_{\pi}` at the fibre over $`b` is $`(1, 1)`: the sum of the readings is the
reading $`2` of the whole fibre
({name}`twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
in the namespace {name}`TauCeti.Manifold.OrientationCover`), and each is a unit of $`\mathbb{Z}`.
For $`M = \mathbb{R}P^2` this is the class $`[S^2]` with $`\pi\cdot o` coefficients, which lives
over $`[\mathbb{R}P^2]_{\mathrm{or}}` and reads $`(1, 1)` on the two sheets. -/
theorem sheetReading_pullbackCoverFundamentalClass (x : OrientationCover 𝓘(ℝ, E) M) :
    sheetReading M hE x (pullbackCoverFundamentalClass M hE) = 1 := by
  have h := (sheetReading_add_sheetReading_deck hE x (pullbackCoverFundamentalClass M hE)).trans
    (twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass hE
      (projHom M x))
  rcases Int.isUnit_iff.1 (isUnit_sheetReading_pullbackCoverFundamentalClass hE x) with h₁ | h₁ <;>
  rcases Int.isUnit_iff.1 (isUnit_sheetReading_pullbackCoverFundamentalClass hE
    (VectorBundleOrientationCover.deck x)) with h₂ | h₂ <;> omega

end TauCeti.Manifold.OrientationCover
