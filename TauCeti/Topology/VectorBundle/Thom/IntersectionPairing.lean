/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Topology.VectorBundle.Thom.PoincareDual
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral intersection numbers with the core of a tube

Let $`X` be a closed manifold of dimension $`m` with a homological orientation, and write
$`[X]_{\mathbb{Z}}` for its fundamental class with chain coefficients $`\mathbb{Z}`
({name}`TauCeti.HomologicalOrientation.intFundamentalClass`). Let $`B` be a closed connected
manifold of dimension $`p` with a homological orientation, $`E \to B` a real vector bundle of rank
$`n`, $`n + p = m`, and $`\Phi : E \to X` a tube around $`f : B \to X`, that is, an open embedding
restricting to $`f` on the zero section, with closed image $`f(B)`. For an integral Thom class $`u`
of $`E`, write $`\eta = i_!(u) \in H^n(X; \mathbb{Z})` for its tubular extension
({name}`TauCeti.tubeExtension`) and $`i^! : H_m(X; \mathbb{Z}) \to H_p(B; \mathbb{Z})` for the
shriek map of the tube ({name}`TauCeti.tubeShriek`). This file reads the duality between $`\eta` and
the core $`f_*[B]_{\mathbb{Z}}` in the integral Poincaré duality of $`X` and its intersection
pairing ({name}`TauCeti.HomologicalOrientation.poincareDualEquiv`,
{name}`TauCeti.HomologicalOrientation.intersectionPairing`).

* *The sign of the tube.* The shriek image $`i^![X]_{\mathbb{Z}}` is a fundamental class of $`B`
  ({name}`TauCeti.isFundamentalClass_tubeShriek`), so it is $`[B]_{\mathbb{Z}}` or
  $`-[B]_{\mathbb{Z}}` ({forward}`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). Which one
  occurs depends on how the tube, the orientation of $`X`, the orientation of $`B` and the Thom
  class fit together. Replacing $`u` by the Thom class $`-u` changes the sign, so some Thom class
  has $`i^![X]_{\mathbb{Z}} = [B]_{\mathbb{Z}}` as soon as $`E` has one
  ({forward}`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`).
* *Poincaré duality.* The Poincaré dual $`[X]_{\mathbb{Z}} \frown \eta` of $`\eta` is
  $`f_* i^![X]_{\mathbb{Z}}` ({forward}`TauCeti.poincareDualEquiv_tubeExtension`), hence
  $`\pm f_*[B]_{\mathbb{Z}}`.
* *Intersection numbers with the core.* When $`n = p`, so that $`m = 2n`, the intersection number of
  $`f_* i^![X]_{\mathbb{Z}}` with any class $`y \in H_n(X; \mathbb{Z})` is
  $`(-1)^{n n} \langle\eta, y\rangle` ({forward}`TauCeti.intersectionPairing_map_tubeShriek`). For a
  Thom class, the intersection number of the core $`f_*[B]_{\mathbb{Z}}` with $`y` is therefore
  $`\pm(-1)^{n n} \langle\eta, y\rangle`
  ({forward}`TauCeti.intersectionPairing_map_intFundamentalClass_eq_or_eq_neg`), with the sign $`+`
  when $`i^![X]_{\mathbb{Z}} = [B]_{\mathbb{Z}}`
  ({forward}`TauCeti.intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq`).
* *Intersection numbers as sums of local terms.* Let $`B` be connected of dimension $`n`, $`u` a
  Thom class with coefficients {lean}`ULift ℤ`, such as the Thom class of an orientation
  ({name}`TauCeti.VectorBundleOrientation.thomClass`), and $`g : N \to X` a map from a closed
  oriented $`n`-manifold. Up to sign, $`f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}` is the
  evaluation of the tubular extension of $`u` on $`g_*[N]`
  ({forward}`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass`),
  since the tubular extension of the integral image of $`u` is Poincaré dual to
  $`\pm f_*[B]_{\mathbb{Z}}`. Hence, by
  {module}`TauCeti.Topology.VectorBundle.Thom.Tube.Intersection`:
  - when $`g^{-1}(f(B))` is finite, the intersection number is, up to sign, the sum of the local
    evaluations of $`u` at the points of $`g^{-1}(f(B))`
    ({forward}`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`). These
    are the local intersection numbers of $`g` with $`f` up to one sign that does not depend on the
    point but is fixed by $`u`, through whether the shriek map of the tube for the integral image of
    $`u` sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}` or to $`-[B]_{\mathbb{Z}}`;
  - when these local evaluations are all positive, $`g^{-1}(f(B))` has at most
    $`|f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}|` points
    ({forward}`TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`), so $`g` misses
    $`f(B)` as soon as the intersection number vanishes
    ({forward}`TauCeti.disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero`);
  - for surfaces in a four-manifold, the same holds in the intersection form on
    $`H_2(X; \mathbb{Z})` ({forward}`TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`,
    {forward}`TauCeti.disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero`).

  In Taubes's count of embedded pseudoholomorphic curves this shows that distinct images on a
  square-zero ray are disjoint, once the local intersection numbers of two distinct $`J`-holomorphic
  curves are known to be positive. The positivity of the local evaluations must be checked for the
  class $`u` compatible with the orientations, whose integral image has shriek map sending
  $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}` (either a given Thom class or its negative,
  {forward}`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`); it is not proved here.
* *The self-intersection.* When $`n = p`, the self-intersection number of the core is the Euler
  number of $`u` on the shriek image of $`[X]_{\mathbb{Z}}`:

  $`f_*[B]_{\mathbb{Z}} \cdot f_*[B]_{\mathbb{Z}} = \langle e(u), i^![X]_{\mathbb{Z}} \rangle`

  ({forward}`TauCeti.intersectionPairing_map_intFundamentalClass_self`). The sign of
  $`i^![X]_{\mathbb{Z}} = \pm[B]_{\mathbb{Z}}` enters once, since the self-intersection is quadratic
  in the class. So
  $`f_*[B]_{\mathbb{Z}} \cdot f_*[B]_{\mathbb{Z}} = \langle e(u), [B]_{\mathbb{Z}} \rangle` for a
  Thom class with $`i^![X]_{\mathbb{Z}} = [B]_{\mathbb{Z}}`
  ({forward}`TauCeti.intersectionPairing_map_intFundamentalClass_self_of_tubeShriek_eq`).
* *Four-manifolds.* For a closed oriented four-manifold and a surface $`B`, the same holds in the
  intersection form on $`H_2(X; \mathbb{Z})`
  ({name}`TauCeti.HomologicalOrientation.intersectionForm`), the form in which classes of embedded
  surfaces are paired: a class $`x` read with chain coefficients $`\mathbb{Z}` as
  $`f_*[B]_{\mathbb{Z}}` has $`x \cdot x = \langle e(u), i^![X]_{\mathbb{Z}} \rangle`
  ({forward}`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`).

For a closed oriented surface embedded in a closed oriented four-manifold, with its normal bundle
and a tube from the tubular neighbourhood theorem, this is the identification of the
self-intersection of the surface with the Euler number of its normal bundle, for the integral
Thom class compatible with the orientations of the surface and of the four-manifold through the
tube. Identifying that Thom class with the one of a given orientation of the normal bundle, such
as its complex orientation, needs the local comparison of the orientations at a point of the core
and is not made here.

## Main results

* {forward}`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`:
  $`i^![X]_{\mathbb{Z}} = \pm[B]_{\mathbb{Z}}`.
* {forward}`TauCeti.poincareDualEquiv_tubeExtension`:
  $`\operatorname{PD}(\eta) = f_* i^![X]_{\mathbb{Z}}`.
* {forward}`TauCeti.intersectionPairing_map_tubeShriek`:
  $`f_* i^![X]_{\mathbb{Z}} \cdot y = (-1)^{n n} \langle \eta, y \rangle`.
* {forward}`TauCeti.intersectionPairing_map_intFundamentalClass_eq_or_eq_neg`:
  $`f_*[B]_{\mathbb{Z}} \cdot y = \pm(-1)^{n n} \langle \eta, y \rangle`.
* {forward}`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`: the
  intersection number $`f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}` is, up to sign, the sum of
  the local evaluations of $`u`.
* {forward}`TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`,
  {forward}`TauCeti.disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero`: with
  positive local evaluations of $`u`, the intersection number bounds the number of intersection
  points, and a zero intersection number forces disjointness.
* {forward}`TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`,
  {forward}`TauCeti.disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero`: the same for
  surfaces in a four-manifold, in the intersection form on $`H_2(X; \mathbb{Z})`.
* {forward}`TauCeti.intersectionPairing_map_intFundamentalClass_self`:
  $`f_*[B]_{\mathbb{Z}} \cdot f_*[B]_{\mathbb{Z}} = \langle e(u), i^![X]_{\mathbb{Z}} \rangle`.
* {forward}`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`: the same in
  the intersection form of a four-manifold.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Corollary 11.4 and Theorem 11.11 (the Thom class of the normal bundle is
  dual to the submanifold, and its Euler number is the self-intersection).
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer (1982), §6.
* G. E. Bredon, _Topology and Geometry_, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (intersection numbers as sums of local intersection numbers).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology

namespace TauCeti

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube, the Poincaré duality and the intersection pairing
-- all use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {B : Type} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {EX EB : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {n p m : ℕ}
  (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m)
  (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f))
  (hn : finrank ℝ F = n)

/-- *The shriek image of the integral fundamental class is $`\pm[B]_{\mathbb{Z}}`.* For a tube
{lean}`Φ` around $`f : B \to X` from a closed connected oriented {lean}`p`-manifold into a closed
oriented {lean}`m`-manifold, and an integral Thom class {lean}`u` of a bundle of rank {lean}`n` with
$`n + p = m`, the shriek map of the tube sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}` or to
$`-[B]_{\mathbb{Z}}`. -/
theorem tubeShriek_intFundamentalClass_eq_or_eq_neg (oB : HomologicalOrientation B EB p)
    (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u (oX.intFundamentalClass hm) =
        oB.intFundamentalClass hp ∨
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u (oX.intFundamentalClass hm) =
        -oB.intFundamentalClass hp := by
  subst hn
  exact (oB.isFundamentalClass_iff_eq_intFundamentalClass_or_eq_neg hp _).1
    (isFundamentalClass_tubeShriek hm hp h hΦ hΦf hf hu
      (oB.isFundamentalClass_intFundamentalClass hp) (oX.isFundamentalClass_intFundamentalClass hm))

/-- *A Thom class compatible with the orientations.* If a bundle {lean}`E` of rank {lean}`n` has an
integral Thom class, then for a tube {lean}`Φ` around $`f : B \to X` from a closed connected
oriented {lean}`p`-manifold into a closed oriented {lean}`m`-manifold, $`n + p = m`, it has one
whose shriek map sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}`: either the given class or its
negative. -/
theorem exists_isThomClass_tubeShriek_intFundamentalClass_eq (oB : HomologicalOrientation B EB p)
    (hp : finrank ℝ EB = p) (h : n + p = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    ∃ v, IsThomClass F E (hn ▸ v) ∧
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h v (oX.intFundamentalClass hm) =
        oB.intFundamentalClass hp := by
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
  · exact ⟨u, hu, h'⟩
  · refine ⟨-u, ?_, ?_⟩
    · subst hn
      exact hu.neg
    · simp [h']

omit [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- *The tubular extension of a relative class is Poincaré dual to its shriek image.* For a tube
{lean}`Φ` around $`f : B \to X` into a closed oriented {lean}`m`-manifold and a relative class
$`u \in H^n(E, E_0; \mathbb{Z})`, $`n + p = m`, the Poincaré dual $`[X]_{\mathbb{Z}} \frown \eta` of
its tubular extension $`\eta` is $`f_* i^![X]_{\mathbb{Z}}`. For a Thom class and a closed connected
oriented core, $`i^![X]_{\mathbb{Z}} = \pm[B]_{\mathbb{Z}}`
({name}`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). -/
theorem poincareDualEquiv_tubeExtension (h : n + p = m)
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) :
    oX.poincareDualEquiv hm h
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)
          (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n p m h u
            (oX.intFundamentalClass hm)) := by
  rw [HomologicalOrientation.poincareDualEquiv_apply, TopCat.singularCapLinearMap_apply]
  exact singularCap_tubeExtension_apply F E _ hΦ hΦf hf h u _

omit [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- *Intersection numbers with the shriek image of the core.* For a tube {lean}`Φ` around
$`f : B \to X` into a closed oriented $`2n`-manifold and a relative class
$`u \in H^n(E, E_0; \mathbb{Z})`, the intersection number of $`f_* i^![X]_{\mathbb{Z}}` with any
class $`y \in H_n(X; \mathbb{Z})` is the evaluation of the tubular extension $`\eta` of {lean}`u` on
{lean}`y`, up to the sign $`(-1)^{n n}` of the intersection pairing:
$`f_* i^![X]_{\mathbb{Z}} \cdot y = (-1)^{n n} \langle \eta, y \rangle`. -/
theorem intersectionPairing_map_tubeShriek (h : n + n = m)
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
            (oX.intFundamentalClass hm))) y =
      (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
          y := by
  rw [← poincareDualEquiv_tubeExtension oX hm hΦ hΦf hf h u,
    HomologicalOrientation.intersectionPairing_poincareDualEquiv_left]

/-- *Intersection numbers with the core of a tube.* For a tube {lean}`Φ` around $`f : B \to X` from
a closed connected oriented {lean}`n`-manifold into a closed oriented $`2n`-manifold and an integral
Thom class {lean}`u` of a bundle of rank {lean}`n`, the intersection number of the core
$`f_*[B]_{\mathbb{Z}}` with any class $`y \in H_n(X; \mathbb{Z})` is, up to sign, the evaluation of
the tubular extension $`\eta` of {lean}`u` on {lean}`y`:
$`f_*[B]_{\mathbb{Z}} \cdot y = \pm (-1)^{n n} \langle \eta, y \rangle`, with the sign $`+` when
$`i^![X]_{\mathbb{Z}} = [B]_{\mathbb{Z}}`
({forward}`TauCeti.intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq`). -/
theorem intersectionPairing_map_intFundamentalClass_eq_or_eq_neg
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
        (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
            y ∨
      oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
        -((-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
            y) := by
  rw [← intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y]
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
  · exact Or.inl (by rw [h'])
  · exact Or.inr (by rw [h', map_neg, LinearMap.map_neg₂, neg_neg])

omit [ConnectedSpace B] in
/-- *Intersection numbers with the core of a tube, for a compatible Thom class.* If the shriek map
of $`u \in H^n(E, E_0; \mathbb{Z})` sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}`, as it does for
one of a Thom class and its negative
({name}`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`), then the intersection number
of the core with any class $`y \in H_n(X; \mathbb{Z})` is
$`f_*[B]_{\mathbb{Z}} \cdot y = (-1)^{n n} \langle \eta, y \rangle` for the tubular extension
$`\eta` of {lean}`u`. -/
theorem intersectionPairing_map_intFundamentalClass_of_tubeShriek_eq
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
      (oX.intFundamentalClass hm) = oB.intFundamentalClass hp)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) y =
      (-1) ^ (n * n) * ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)).hom
          y := by
  rw [← hsh, intersectionPairing_map_tubeShriek oX hm hΦ hΦf hf h u y]

/-- *The self-intersection of the core of a tube is an Euler number.* For a tube {lean}`Φ` around
$`f : B \to X` from a closed connected oriented {lean}`n`-manifold into a closed oriented
$`2n`-manifold, and an integral Thom class {lean}`u` of a bundle of rank {lean}`n`, the
self-intersection number of $`f_*[B]_{\mathbb{Z}}` is the Euler number of {lean}`u` on the shriek
image of $`[X]_{\mathbb{Z}}`:
$`f_*[B]_{\mathbb{Z}} \cdot f_*[B]_{\mathbb{Z}} = \langle e(u), i^![X]_{\mathbb{Z}} \rangle`, where
$`i^![X]_{\mathbb{Z}} = \pm[B]_{\mathbb{Z}}`. -/
theorem intersectionPairing_map_intFundamentalClass_self (oB : HomologicalOrientation B EB n)
    (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u)) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      (TopCat.of B).singularKronecker ℤ n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n u)
        (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
          (oX.intFundamentalClass hm)) := by
  -- `f_*[B]_ℤ = ±PD(η)` for the tubular extension `η` of `u`, and the self-intersection does not
  -- see the sign.
  have hself : oX.intersectionPairing hm h
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      oX.intersectionPairing hm h
        (oX.poincareDualEquiv hm h
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u))
        (oX.poincareDualEquiv hm h
          (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n u)) := by
    rw [poincareDualEquiv_tubeExtension oX hm hΦ hΦf hf h u]
    rcases tubeShriek_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hn oB hp h hu with h' | h'
    · rw [h']
    · rw [h', map_neg, LinearMap.map_neg₂, LinearMap.map_neg, neg_neg]
  rw [hself, HomologicalOrientation.intersectionPairing_poincareDualEquiv,
    TopCat.singularCupPairing_apply]
  exact singularKronecker_singularCup_tubeExtension_self F E hΦ hΦf hf h u _

/-- *The self-intersection of the core of a tube, for a compatible Thom class.* If the shriek map of
an integral Thom class {lean}`u` sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}`, as it does for
one of {lean}`u` and $`-u` ({name}`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`),
then the self-intersection number of the core is the Euler number of {lean}`u` on
$`[B]_{\mathbb{Z}}`:
$`f_*[B]_{\mathbb{Z}} \cdot f_*[B]_{\mathbb{Z}} = \langle e(u), [B]_{\mathbb{Z}} \rangle`. -/
theorem intersectionPairing_map_intFundamentalClass_self_of_tubeShriek_eq
    (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n) (h : n + n = m)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}
    (hu : IsThomClass F E (hn ▸ u))
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf n n m h u
      (oX.intFundamentalClass hm) = oB.intFundamentalClass hp) :
    oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp)) =
      (TopCat.of B).singularKronecker ℤ n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n u)
        (oB.intFundamentalClass hp) := by
  rw [intersectionPairing_map_intFundamentalClass_self oX hm hΦ hΦf hf hn oB hp h hu, hsh]

/-- *The self-intersection of an embedded surface in a four-manifold is an Euler number.* For a
closed oriented four-manifold {lean}`X`, a tube {lean}`Φ` around $`f : B \to X` from a closed
connected oriented surface and an integral Thom class {lean}`u` of a bundle of rank two, a class
$`x \in H_2(X; \mathbb{Z})` read with chain coefficients $`\mathbb{Z}` as $`f_*[B]_{\mathbb{Z}}` has
intersection number $`x \cdot x = \langle e(u), i^![X]_{\mathbb{Z}} \rangle` in the intersection
form of {lean}`X`. -/
theorem intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek (h : 2 + 2 = m)
    (hn : finrank ℝ F = 2) (oB : HomologicalOrientation B EB 2) (hp : finrank ℝ EB = 2)
    {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hu : IsThomClass F E (hn ▸ u)) {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp)) :
    oX.intersectionForm hm h x x =
      (TopCat.of B).singularKronecker ℤ 2
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E 2 u)
        (tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf hf 2 2 m h u
          (oX.intFundamentalClass hm)) := by
  rw [HomologicalOrientation.intersectionForm_apply, hx]
  exact intersectionPairing_map_intFundamentalClass_self oX hm hΦ hΦf hf hn oB hp h hu

end TauCeti

/-! ### Intersection numbers with the core of a tube -/

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {EX : Type} [NormedAddCommGroup EX]
  [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [ChartedSpace EX X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)} {N G : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G N] {m : ℕ}
  (oX : HomologicalOrientation X EX m) (hm : finrank ℝ EX = m) (hΦ : Topology.IsOpenEmbedding Φ)
  (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (g : C(N, X))

section MiddleDimension

variable {n : ℕ} (oB : HomologicalOrientation B EB n) (hp : finrank ℝ EB = n)
  (oN : HomologicalOrientation N G n) (hN : finrank ℝ G = n) (hF : finrank ℝ F = n)
  (h : n + n = m)

/-- *The intersection number with the core of a tube is the evaluation of its tubular extension.*
Let {lean}`Φ` be a tube around $`f : B \to X` from a closed connected oriented {lean}`n`-manifold
into a closed oriented $`2n`-manifold, on a bundle with a Thom class {lean}`u` with coefficients
{lean}`ULift ℤ`, such as the Thom class of an orientation
({name}`TauCeti.VectorBundleOrientation.thomClass`). For a map $`g : N \to X` from a closed oriented
{lean}`n`-manifold, the intersection number $`f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}` is, up
to sign, the evaluation of the tubular extension of {lean}`u` on $`g_*[N]`. -/
theorem abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| =
      |(oN.evalFundamentalClass hN (ModuleCat.of ℤ (ULift.{0} ℤ)) g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u)).down| := by
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  set t₀ := (thomPair F E).uliftIntCoeffMap n u
  have ht₀ := IsThomClass.uliftIntCoeffMap (B := B) (F := F) (E := E) hF hu
  have ht := isThomClass_eqToHom _ _ hL hF t₀ ht₀
  rcases intersectionPairing_map_intFundamentalClass_eq_or_eq_neg oX hm hΦ hΦf hf hF oB hp h ht
    ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g)) with h' | h' <;>
  · rw [h']
    -- `rw` does not find the pattern: the linear structure `ModuleCat.instLinear` enters the goal
    -- through the instances of `intersectionPairing_map_intFundamentalClass_eq_or_eq_neg` and the
    -- lemma through `letI`, which agree only up to unfolding.
    erw [singularKronecker_tubeExtension_eqToHom hΦ hΦf hf _ _ hL t₀]
    rw [singularKronecker_tubeExtension_uliftIntCoeffMap hΦ hΦf hf oN hN g u]
    simp [abs_mul]


/-- *The intersection number with the core of a tube is a sum of local intersection numbers.* Let
{lean}`Φ` be a tube around $`f : B \to X` from a closed connected oriented {lean}`n`-manifold into a
closed oriented $`2n`-manifold, on a bundle with a Thom class {lean}`u` with coefficients
{lean}`ULift ℤ`. If a map $`g : N \to X` from a closed oriented {lean}`n`-manifold meets the core
$`f(B)` in finitely many points, then the intersection number
$`f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}` is, up to sign, the sum over $`z \in g^{-1}(f(B))`
of the local evaluations at $`z` of the class of $`(X, X \setminus f(B))` corresponding to {lean}`u`
({name}`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv`). These local evaluations of
{lean}`u` are the local intersection numbers of {lean}`g` with {lean}`f` only up to one sign that
does not depend on $`z` but is fixed by {lean}`u`: whether the shriek map of the tube for the
integral image of {lean}`u` sends $`[X]_{\mathbb{Z}}` to $`[B]_{\mathbb{Z}}` or to
$`-[B]_{\mathbb{Z}}` ({name}`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). -/
theorem abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u)) :
    |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| =
      |∑ z ∈ hZ.toFinset, (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
          hΦf hf n).inv u) g z).down| := by
  rw [abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass oX hm hΦ hΦf hf
    g oB hp oN hN hF h hu,
    oN.evalFundamentalClass_tubeExtension_eq_sum_localEval _ hΦ hΦf hf g hN hZ u]
  -- `AddEquiv.ulift` is `ULift.down`, as an additive equivalence.
  exact congrArg abs (map_sum (AddEquiv.ulift (α := ℤ)) _ hZ.toFinset)

/-- *Positive local evaluations bound the intersection number with the core.* In the setting of
{name}`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`, if the local
evaluation of {lean}`u` along {lean}`g` at every point of the finite set $`g^{-1}(f(B))` is
positive, then $`g^{-1}(f(B))` has at most $`|f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}|`
points. The local evaluations of {lean}`u` are the local intersection numbers of {lean}`g` with
{lean}`f` only up to one global sign fixed by {lean}`u`, so positivity of the local intersection
numbers is the hypothesis {lean}`hpos` for the Thom class compatible with the orientations, the one
of {lean}`u` and $`-u` whose integral image has shriek map sending $`[X]_{\mathbb{Z}}` to
$`[B]_{\mathbb{Z}}` ({name}`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`). -/
theorem card_le_abs_intersectionPairing_map_intFundamentalClass (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down) :
    (hZ.toFinset.card : ℤ) ≤
      |oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g))| := by
  rw [abs_intersectionPairing_map_intFundamentalClass_eq_abs_evalFundamentalClass oX hm hΦ hΦf hf
    g oB hp oN hN hF h hu]
  exact (oN.card_le_evalFundamentalClass_tubeExtension hΦ hΦf hf g hN hZ u hpos).trans
    (le_abs_self _)

/-- *Zero intersection number with positive local evaluations forces disjointness.* In the setting
of {name}`TauCeti.abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval`, if
{lean}`g` meets the core $`f(B)` in finitely many points, at each of which the local evaluation of
{lean}`u` along {lean}`g` is positive, and the intersection number
$`f_*[B]_{\mathbb{Z}} \cdot g_*[N]_{\mathbb{Z}}` vanishes, then {lean}`g` misses $`f(B)`. As
explained at {name}`TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`, the local
evaluations of {lean}`u` are the local intersection numbers up to one global sign fixed by
{lean}`u`. -/
theorem disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv u) g z).down)
    (h0 : oX.intersectionPairing hm h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f) (oB.intFundamentalClass hp))
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (oN.mapFundamentalClass hN g)) = 0) :
    Disjoint (range g) (range f) := by
  have hcard := card_le_abs_intersectionPairing_map_intFundamentalClass oX hm hΦ hΦf hf g oB hp
    oN hN hF h hZ hu hpos
  rw [h0, abs_zero, Nat.cast_nonpos, Finset.card_eq_zero, Set.Finite.toFinset_eq_empty] at hcard
  exact (Set.preimage_eq_empty_iff.1 hcard).symm

end MiddleDimension

section FourManifold

variable (oB : HomologicalOrientation B EB 2) (hp : finrank ℝ EB = 2)
  (oN : HomologicalOrientation N G 2) (hN : finrank ℝ G = 2) (hF : finrank ℝ F = 2)
  (h : 2 + 2 = m)

/-- *Positive local evaluations bound the intersection number of surfaces.* Let {lean}`Φ` be a tube
around $`f : B \to X` from a closed connected oriented surface into a closed oriented four-manifold,
on a plane bundle with a Thom class {lean}`u` with coefficients {lean}`ULift ℤ`, and let
$`x \in H_2(X; \mathbb{Z})` be the class $`f_*[B]`. If a map $`g : N \to X` from a closed oriented
surface meets the core $`f(B)` in finitely many points, at each of which the local evaluation of
{lean}`u` along {lean}`g` is positive, then it meets $`f(B)` in at most $`|x \cdot g_*[N]|` points,
for the intersection form of {lean}`X`. These local evaluations are the local intersection numbers
of {lean}`g` with {lean}`f` only up to one global sign fixed by {lean}`u` (see
{name}`TauCeti.card_le_abs_intersectionPairing_map_intFundamentalClass`). -/
theorem card_le_abs_intersectionForm_mapFundamentalClass {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf 2).inv u) g z).down) :
    (hZ.toFinset.card : ℤ) ≤ |oX.intersectionForm hm h x (oN.mapFundamentalClass hN g)| := by
  rw [HomologicalOrientation.intersectionForm_apply, hx]
  exact card_le_abs_intersectionPairing_map_intFundamentalClass oX hm hΦ hΦf hf g oB hp oN hN hF h
    hZ hu hpos

/-- *Surfaces with zero intersection number and positive local evaluations are disjoint.* In the
setting of {name}`TauCeti.card_le_abs_intersectionForm_mapFundamentalClass`, if
$`x \cdot g_*[N] = 0` in the intersection form of {lean}`X`, then {lean}`g` misses the core $`f(B)`.
-/
theorem disjoint_range_of_intersectionForm_mapFundamentalClass_eq_zero {x : secondHomology X}
    (hx : (uliftIntHomologyIso (TopCat.of X) 2).hom.hom x =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f) (oB.intFundamentalClass hp))
    (hZ : (g ⁻¹' range f).Finite)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hu : IsThomClass F E (hF ▸ u))
    (hpos : ∀ z ∈ g ⁻¹' range f, 0 < (oN.localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf 2).inv u) g z).down)
    (h0 : oX.intersectionForm hm h x (oN.mapFundamentalClass hN g) = 0) :
    Disjoint (range g) (range f) := by
  rw [HomologicalOrientation.intersectionForm_apply, hx] at h0
  exact disjoint_range_of_intersectionPairing_map_intFundamentalClass_eq_zero oX hm hΦ hΦf hf g oB
    hp oN hN hF h hZ hu hpos h0

end FourManifold

end TauCeti
