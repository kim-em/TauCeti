/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FramedTube
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a line from the winding numbers of a section around framed tubes

Let $`E \to Y` be a complex line bundle over a Hausdorff space, and let $`s` be a continuous section
of $`E` vanishing nowhere off the union $`Z = \bigcup_i f i (S i)` of the cores of finitely many
framed tubes $`\tau i : S i \times \mathbb{C} \to Y` ({name}`TauCeti.IsFramedTube`), around compact
path-connected cores, the image of each tube missing the cores of the others. The *winding number*
of $`s` around the core $`f i (S i)` is the zero charge of $`s` on a normal disc
$`z \mapsto \tau i (x, z)` of the tube ({name}`ContinuousMap.sectionZeroCharge`,
{name}`TauCeti.IsFramedTube.normalDisc`): the local degree of $`s` at the centre of the disc, its
only zero there, read in a frame of $`E` along the disc. It does not depend on the point $`x` of the
core ({forward}`TauCeti.sectionZeroCharge_normalDisc_eq`). This file shows that these winding
numbers determine $`c_1(E)`:

$`c_1(E) = \sum_i w_i \cdot c_{\tau i}^* \theta`, $`w_i` the winding number of $`s` around
$`f i (S i)`

({forward}`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`), where
$`c_{\tau i}^* \theta` is the Thom class of the tube, the pull-back along its Pontryagin–Thom
collapse $`c_{\tau i} : Y \to \mathbb{C}^+` of a class $`\theta` of
$`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` restricting to the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation. The
same holds relatively: the relative Euler class $`s^* U \in H^2(Y, Y \setminus Z; \mathbb{Z})` of
the section is the sum of the relative Thom classes weighted by the winding numbers
({forward}`TauCeti.singularCohomologyMap_thomClass_eq_sum_sectionZeroCharge_smul`). Capping a
fundamental class $`[Y]` turns the formula into the Poincaré duality statement

$`[Y] \frown c_1(E) = \sum_i w_i \cdot (f i)_*[S i]`

({forward}`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`),
for the fundamental classes $`[S i]` of the cores that $`[Y]` induces by the convention "core
followed by fibre".

No assumption is made on the form of $`s` near its zeros: $`s` need only be continuous. The relative
Euler class of $`s` has the winding numbers as its charges on the normal discs
({name}`ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero`), and a relative class on the
cores of framed tubes is the sum of their Thom classes weighted by its charges
({name}`TauCeti.eq_sum_relativeCharge_normalDisc_smul`). The formula
{name}`TauCeti.lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse` assumes instead that $`s`
reads $`u g^m` near each core in a trivialization, with $`u` vanishing nowhere and $`g` close to the
normal coordinate of the tube, and has the exponents $`m_i` in place of the winding numbers.

When every winding number is a natural number $`m_i` and the tubes are pairwise disjoint, $`E` has
the first Chern class of the divisor line $`\mathcal{O}(\Sigma m_i C_i)` of the cores
({name}`TauCeti.tubeDivisorCore`), torsion included
({forward}`TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq`).
These are the integral comparisons $`\operatorname{PD}(c_1(E)) = \Sigma m_i [C_i]` and
$`c_1(E) = c_1(\mathcal{O}(\Sigma m_i C_i))` that Taubes's analysis of Seiberg–Witten limits asks of
the line $`E` and the limit curve, for a section whose zeros lie on the framed cores.

## Main results

* {forward}`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`:
  $`c_1(E) = \sum_i w_i \cdot c_{\tau i}^* \theta`.
* {forward}`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`:
  $`[Y] \frown c_1(E) = \sum_i w_i \cdot (f i)_*[S i]`.
* {forward}`TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq`:
  $`c_1(E) = c_1(\mathcal{O}(\Sigma m_i C_i))` when the winding numbers are the natural numbers
  $`m_i`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5 (the comparison of $`c_1(E)` with the limit
  curve).
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (Thom classes of tubular neighbourhoods, and the Euler class through
  the zeros of a section).
-/

public section

noncomputable section

open Bundle Function Set Topology CategoryTheory MonoidalCategory AlgebraicTopology Module
open scoped Complex.UnitDisc

namespace TauCeti

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]
  [∀ y, Module ℝ (E y)] [∀ y, IsScalarTower ℝ ℂ (E y)]
  {s : ∀ y, E y} (hs : Continuous fun y ↦ TotalSpace.mk' ℂ y (s y))
  {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  [∀ i, PathConnectedSpace (S i)] {f : ∀ i, S i → Y} {τ : ∀ i, S i × ℂ → Y}

local instance instVectorBundleRealComplexFirstChernClass : VectorBundle ℝ ℂ E :=
  VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- *The winding number of a section around a core does not depend on the normal disc.* Let
{lean}`s` vanish nowhere off the union of the cores of framed tubes {lean}`τ i` around compact
path-connected cores in a Hausdorff space, the image of each tube missing the cores of the others.
Then {lean}`s` has the same zero charge on all normal discs of each tube. -/
theorem sectionZeroCharge_normalDisc_eq [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (i : ι) (x x' : S i) :
    (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc x) =
      (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc x') := by
  rw [ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀
      (isCompact_preimage_normalDisc_iUnion_range h hd i x),
    ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀
      (isCompact_preimage_normalDisc_iUnion_range h hd i x')]
  exact relativeCharge_normalDisc_iUnion_eq h hd _ i x x'

variable [Fintype ι]

/-- *The relative Euler class of a section is the sum of the Thom classes of the tubes weighted by
its winding numbers.* Let {lean}`s` vanish nowhere off the union $`Z` of the cores of framed tubes
$`\tau i` around compact path-connected cores in a Hausdorff space, the image of each tube missing
the cores of the others, and let {lean}`θ` be a class of $`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)`
restricting to the generator of $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected
by the complex orientation. The relative Euler class $`s^* U \in H^2(Y, Y \setminus Z; \mathbb{Z})`,
the pull-back of the Thom class $`U` of {lean}`E` along {lean}`s`, is the sum over $`i` of the zero
charge of {lean}`s` on a normal disc of $`\tau i`, at any point $`x i`, times the pull-back of
{lean}`θ` along the Pontryagin–Thom collapse of $`\tau i`, restricted to
$`H^2(Y, Y \setminus Z; \mathbb{Z})`. -/
theorem singularCohomologyMap_thomClass_eq_sum_sectionZeroCharge_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hs₀) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
        TopCat.singularCohomologyComplRestrict _ ℤ _ (subset_iUnion (fun i ↦ range (f i)) i) 2
          (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ) := by
  refine (eq_sum_relativeCharge_normalDisc_smul h hd hθ _ x).trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_)
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

/-- *The first Chern class of a line is the sum of the Thom classes of framed tubes weighted by the
winding numbers of a section.* Let {lean}`s` vanish nowhere off the union of the cores of framed
tubes $`\tau i` around compact path-connected cores in a Hausdorff space, the image of each tube
missing the cores of the others, and let {lean}`θ` be a class of
$`(\mathbb{C}^+, \mathbb{C}^+ \setminus 0)` restricting to the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation. Then
$`c_1(E) = \sum_i w_i \cdot c_{\tau i}^* \theta`, where $`w_i` is the zero charge of {lean}`s` on a
normal disc of $`\tau i`, at any point $`x i`, and $`c_{\tau i}` is the Pontryagin–Thom collapse
$`Y \to \mathbb{C}^+` of $`\tau i`. -/
theorem lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).trans ((singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul h hd hθ _ x).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- *The first Chern class of a line is Poincaré dual to the cores weighted by the winding numbers
of a section.* Under the hypotheses of
{name}`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`, capping a
fundamental class $`[Y] \in H_n(Y; \mathbb{Z})` with $`c_1(E)` gives the cycle of the cores, each
weighted by the winding number $`w_i` of {lean}`s` around it: there are fundamental classes
$`[S i] \in H_d(S i; \mathbb{Z})`, $`2 + d = n`, with

$`[Y] \frown c_1(E) = \sum_i w_i \cdot (f i)_*[S i]`.

The fundamental classes of the cores are those that $`[Y]` induces by the convention "core followed
by fibre", the fibre $`\mathbb{C}` of each tube carrying its complex orientation: at every point
{lean}`x` of $`S i`, the local class of $`[Y]` at $`f i (x)` is the image under the tube of the
local class of $`[S i]` at {lean}`x` times the complex local orientation
{name}`TauCeti.complexUnitLocalOrientation`. The coefficients and the cap product are those of
{name}`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul`. -/
theorem exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (x : ∀ i, S i) {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hz : IsFundamentalClass z) :
    ∃ y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (y i)) ∧
      (∀ i (p : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i p) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of Y) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) p d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) p d (y i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of Y).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ E (finrank_self ℂ))) z =
          ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
                (y i) := by
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse hs h hd hs₀ hθ x]
  exact exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse h _ hθ hn hz

omit [Fintype ι] in
/-- *A complex line whose section winds $`m_i` times around the cores has the first Chern class of
$`\mathcal{O}(\Sigma m_i C_i)`.* Let {lean}`s` vanish nowhere off the union of the cores of framed
tubes $`\tau i` around compact path-connected cores in a Hausdorff space, with pairwise disjoint
images. If the zero charge of {lean}`s` on a normal disc of each $`\tau i` is the natural number
$`m i`, then $`c_1(E) = c_1(\mathcal{O}(\Sigma m_i C_i))` in $`H^2(Y; \mathbb{Z})`, torsion
included, for the divisor line $`\mathcal{O}(\Sigma m_i C_i)` of the cores
({name}`TauCeti.tubeDivisorCore`). -/
theorem lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq
    [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (m : ι → ℕ) (x : ∀ i, S i)
    (hm : ∀ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) = m i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  -- Each tube lies in its own image, so disjoint tubes miss the cores of the others.
  have hd' : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)) := fun _ j hij ↦
    (hd hij).mono_right (h j).range_subset_range
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse hs h hd' hs₀ hθ x,
    lineFirstChernClass_tubeDivisorCore h hd hZ m θ hθ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i, natCast_zsmul]

end TauCeti
