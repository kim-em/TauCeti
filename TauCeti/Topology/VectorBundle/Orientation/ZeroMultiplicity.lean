/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Euler class of a section vanishing to order $`m`

Let $`E \to B` be an oriented real plane bundle with model fibre $`\mathbb{C}`, such as a complex
line bundle with its complex orientation, and let $`s` be a continuous section nonzero off a set
$`Z`. Its relative Euler class is the pull-back $`s^* U \in H^2(B, B \setminus Z; \mathbb{Z})` of
the Thom class, whose image in $`H^2(B; \mathbb{Z})` is the Euler class of $`E`
({name}`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero`).
This file computes it locally, in a linear trivialization $`e` reading the orientation of every
fibre over a set $`V` as the complex orientation of $`\mathbb{C}`, and then globally, from the
components of the zero set.

*Locally.* Let $`Z'` be a set with $`V \cap Z \subseteq Z'`, for instance $`Z` itself, or the part
of $`Z` lying near a given component.

* Restricted to $`(V, V \setminus Z')`, the relative Euler class of $`s` is the zero class
  ({name}`ContinuousMap.zeroClass`) of its fibre coordinate
  $`x \mapsto \operatorname{pr}_2(e(s(x)))`
  ({forward}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`).
* Consequently, if the fibre coordinate of $`s` on $`V` is $`u \cdot g^m` for a function $`u`
  vanishing nowhere, so that $`s` vanishes to order $`m` along the zero set of $`g`, the restricted
  relative Euler class is $`m` times the zero class of $`g`
  ({forward}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_nsmul_zeroClass`).

The same computation works without a trivialization along a continuous frame. If a map
$`\psi : X \to E` reads $`\psi(x) = \Phi(x)(c(x))` in a continuous frame
$`\Phi(x) : \mathbb{C} \simeq E_{\pi(\psi(x))}` carrying the complex orientation to the orientation
of each fibre, the pull-back of the Thom class along $`\psi` is the zero class of the coordinate
$`c` (in the namespace TauCeti.VectorBundleOrientation:
{forward (full := TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass)}`singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass`).
Over a contractible paracompact space such as a disc, every map to a complex line bundle has a
continuous complex frame along it
({name (scope := "TauCeti.Topology.VectorBundle.Contractible")}`TauCeti.exists_continuous_frame_coordinate`),
which carries the complex orientation to the canonical orientation of each fibre.

*Globally.* Let the zeros of $`s` lie in the union of finitely many pairwise disjoint closed sets
$`Z_i`, each with an open neighbourhood $`V_i` meeting the union of the $`Z_j` only in $`Z_i`, over
which $`s` has the local form $`u_i \cdot g_i^{m_i}`. By excision the zero class of $`g_i` on
$`(V i, V i \setminus Z i)` is the restriction of a unique class
$`c_i \in H^2(B, B \setminus Z_i; \mathbb{Z})`. Then the relative Euler class of $`s` is
$`\sum_i m_i \cdot c_i`
({forward}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_sum_nsmul`), and the
Euler class of $`E` is the image of this sum in $`H^2(B; \mathbb{Z})`
({forward}`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul`). The local pieces are added by
the splitting of relative classes supported on disjoint closed sets
({name}`TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`).

So the Euler class of $`E` is the weighted sum of the classes $`c_i` extending the zero classes of
the defining functions $`g_i` of the components. This is one step towards the identity
$`c_1(E) = \operatorname{PD}(\Sigma m_a C_a)` for a complex line bundle with a section vanishing to
order $`m_a` along components $`C_a`. When each component is the core of a framed tube and the
defining function $`g_i` is close to the normal coordinate of the tube,
$`\|g i (\tau i (x, v)) - v\| < \|v\|` for $`v \ne 0` near the zero section (for instance when the
derivative of $`g_i` along the fibres of the tube exists near the core, is continuous at the core
and is the identity there,
{name (scope := "TauCeti.Geometry.Manifold.PontryaginThom.ZeroClass")}`TauCeti.IsFramedTube.eventually_norm_sub_lt_of_hasFDerivAt`),
the class $`c_i` can be taken to be the class pulled back by the Pontryagin–Thom collapse of the
tube, its Thom class
({name (scope := "TauCeti.Geometry.Manifold.PontryaginThom.EulerClass")}`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`).
When moreover there are finitely many cores, with compact sources, pairwise disjoint tubes and a
closed union, the base is Hausdorff, and the local form $`u_i \cdot g_i^{m_i}` holds in
complex-linear trivializations $`e_i` ($`e_i` satisfies {name}`Bundle.Trivialization.IsLinear` over
$`\mathbb{C}`), a complex line $`E` is isomorphic to the line bundle $`O(\Sigma m_a C_a)` of the
cores
({name (scope := "TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine")}`TauCeti.exists_continuousLinearEquiv_tubeDivisorCore`,
in a later file).

The comparison with the zero class rests on the description of the Thom class over an oriented
trivializing set as the pull-back of the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` along the fibre coordinate
({name}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairOver_thomClass`), and the
multiplicity on the multiplicity law of the zero class ({name}`ContinuousMap.zeroClass_mul_pow`).
The version in a frame instead reads the pull-back of the Thom class along the frame as a class of
the Thom pair of the product bundle $`X \times \mathbb{C}`, which is determined by its restrictions
to the fibres ({name}`TauCeti.singularCohomology_prodThomPair_ext`), so that it is the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` pulled back along the projection to
$`\mathbb{C}` ({forward}`TauCeti.VectorBundleOrientation.singularCohomologyMap_frame_thomClass`).

## References

* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (the Euler class of a section and the Poincaré dual of its zero set).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Module Set

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (o : VectorBundleOrientation ℂ E (Fin 2))
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]

/-- *The relative Euler class in a local trivialization is the zero class of the fibre coordinate.*
Let {lean}`e` be a linear trivialization of the oriented plane bundle {lean}`E` reading the
orientation of every fibre over a set {lean}`V` as the complex orientation of $`\mathbb{C}`, and let
{lean}`s` be a continuous section nonzero off {lean}`Z`. For a set {lean}`Z'` with
$`V \cap Z \subseteq Z'`, the relative Euler class $`s^* U \in H^2(B, B \setminus Z; \mathbb{Z})`,
restricted to the pair $`(V, V \setminus Z')`, is the zero class of the fibre coordinate
$`x \mapsto \operatorname{pr}_2(e(s(x)))` of {lean}`s`. The case $`Z' = Z` is the restriction along
the excision map $`(V, V \setminus Z) \longrightarrow (B, B \setminus Z)`; a smaller {lean}`Z'`
isolates the zeros of {lean}`s` lying in {lean}`V`. -/
theorem singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V Z' : Set B} (hVZ : V ∩ Z'ᶜ ⊆ Zᶜ) (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      (fiberCoord hs e hVe).zeroClass (Z := Subtype.val ⁻¹' Z') fun x hx ↦
        (fiberCoord_eq_zero_iff hs e hVe x).not.2 (hZ x.val (hVZ ⟨x.property, hx⟩)) := by
  have hVZ' : ∀ x ∉ (Subtype.val ⁻¹' Z' : Set V), s x.val ≠ 0 :=
    fun x hx ↦ hZ x.val (hVZ ⟨x.property, hx⟩)
  -- Restricted to `V`, the section is the section `s` on `V`, as a map of pairs into `(E, E₀)`.
  have hcomp : TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ ≫
      thomPairMapOfNeZero ⟨_, hs⟩ hZ =
        thomPairMapOfNeZero ⟨fun x : V ↦ TotalSpace.mk' ℂ x.val (s x.val),
          hs.comp continuous_subtypeVal⟩ hVZ' := by
    rw [TopPair.interPairMapOfSubset_eq_ofSubsetMap]
    exact ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq ⟨_, hs⟩ hZ
      ⟨Subtype.val, continuous_subtypeVal⟩ _ (f' := ⟨fun x : V ↦ TotalSpace.mk' ℂ x.val (s x.val),
        hs.comp continuous_subtypeVal⟩) rfl hVZ'
  rw [← TopPair.singularCohomologyMap_comp_apply, hcomp,
    o.singularCohomologyMap_thomPairMapOfNeZero_thomClass Complex.finrank_real_complex hs e hVe ho
      hVZ', ContinuousMap.zeroClass_def]

/-- *The relative Euler class of a section vanishing to order {lean}`m`.* Let {lean}`e` be a linear
trivialization of the oriented plane bundle {lean}`E` reading the orientation of every fibre over a
set {lean}`V` as the complex orientation of $`\mathbb{C}`, and let {lean}`s` be a continuous section
nonzero off {lean}`Z`. Let {lean}`Z'` be a set with $`V \cap Z \subseteq Z'`. If on {lean}`V` the
fibre coordinate of {lean}`s` is $`u \cdot g^m`, for continuous functions {lean}`u` vanishing
nowhere and {lean}`g` nonzero off {lean}`Z'`, then the relative Euler class
$`s^* U \in H^2(B, B \setminus Z; \mathbb{Z})`, restricted to the pair $`(V, V \setminus Z')`, is
{lean}`m` times the zero class of {lean}`g`. -/
theorem singularCohomologyMap_thomClass_eq_nsmul_zeroClass {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V Z' : Set B} (hVZ : V ∩ Z'ᶜ ⊆ Zᶜ) (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation)
    (u g : C(V, ℂ)) (hu : ∀ x, u x ≠ 0) (hgZ : ∀ x ∉ (Subtype.val ⁻¹' Z' : Set V), g x ≠ 0)
    (m : ℕ) (hsug : ∀ x : V, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      m • g.zeroClass hgZ := by
  have hfib : fiberCoord hs e hVe = u * g ^ m := ContinuousMap.ext fun x ↦ by simp [hsug]
  rw [o.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord hs e hZ hVZ hVe ho]
  simp_rw [hfib]
  exact ContinuousMap.zeroClass_mul_pow u g hu hgZ m

/-! ### Assembly over the components of the zero set -/

/-- *The relative Euler class of a section is the weighted sum of the zero classes of its
components.* Let {lean}`s` be a continuous section of the oriented plane bundle {lean}`E`, nonzero
off the union of finitely many pairwise disjoint closed sets $`Z_i`. Suppose that each $`Z_i` has an
open neighbourhood $`V_i` meeting the union of the $`Z_j` only in $`Z_i`, with a linear
trivialization $`e_i` over $`V_i` reading the orientation as the complex one, in which the fibre
coordinate of {lean}`s` is $`u_i \cdot g_i^{m_i}`, for $`u_i` vanishing nowhere and $`g_i` nonzero
off $`Z_i`. Let $`c_i \in H^2(B, B \setminus Z_i; \mathbb{Z})` be the class restricting to the zero
class of $`g_i` on $`(V i, V i \setminus Z i)`; it exists and is unique by excision
({name}`TopPair.surjective_singularCohomologyMap_excisionMap_of_isClosed_subset`,
{name}`TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset`). Then the relative
Euler class $`s^* U \in H^2(B, B \setminus \bigcup_i Z_i; \mathbb{Z})` is $`\sum_i m_i \cdot c_i`,
each $`c_i` restricted to $`H^2(B, B \setminus \bigcup_i Z_i; \mathbb{Z})`. -/
theorem singularCohomologyMap_thomClass_eq_sum_nsmul {ι : Type*} [Fintype ι] {Z : ι → Set B}
    (hZc : ∀ i, IsClosed (Z i)) (hZd : Pairwise (Disjoint on Z)) (hZ : ∀ b ∉ ⋃ i, Z i, s b ≠ 0)
    {V : ι → Set B} (hV : ∀ i, IsOpen (V i)) (hZV : ∀ i, Z i ⊆ V i)
    (hVZ : ∀ i, V i ∩ (Z i)ᶜ ⊆ (⋃ j, Z j)ᶜ) (e : ι → Trivialization ℂ (π ℂ E))
    [∀ i, (e i).IsLinear ℝ] (hVe : ∀ i, V i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ V i),
      (e i).mapOrientation (Fin 2) (hVe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(V i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' Z i : Set (V i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : V i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (c : ∀ i, (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hc : ∀ i, TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of B) (V i) (Z i)ᶜ) 2 (c i) =
      (g i).zeroClass (hg i)) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
        (o.thomClass Complex.finrank_real_complex) =
      ∑ i, m i • TopCat.singularCohomologyComplRestrict _ ℤ _ (Set.subset_iUnion Z i) 2 (c i) := by
  simp_rw [← map_nsmul]
  refine TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hZc hZd hV hZV hVZ _ _
    fun i ↦ ?_
  rw [map_nsmul, hc i, o.singularCohomologyMap_thomClass_eq_nsmul_zeroClass hs (e i) hZ (hVZ i)
    (hVe i) (ho i) (u i) (g i) (hu i) (hg i) (m i) (hsug i)]

/-- *The Euler class of a plane bundle is the weighted sum of the zero classes of a section.* Under
the hypotheses of
{name}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_sum_nsmul`, the Euler
class of {lean}`E` is $`\sum_i m_i \cdot c_i`, each $`c_i \in H^2(B, B \setminus Z_i; \mathbb{Z})`
mapped to $`H^2(B; \mathbb{Z})`: the Euler class is computed by the zeros of a section, counted with
their multiplicities, one component of the zero set at a time. -/
theorem eulerClass_eq_sum_nsmul (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b)) {ι : Type*}
    [Fintype ι] {Z : ι → Set B} (hZc : ∀ i, IsClosed (Z i)) (hZd : Pairwise (Disjoint on Z))
    (hZ : ∀ b ∉ ⋃ i, Z i, s b ≠ 0)
    {V : ι → Set B} (hV : ∀ i, IsOpen (V i)) (hZV : ∀ i, Z i ⊆ V i)
    (hVZ : ∀ i, V i ∩ (Z i)ᶜ ⊆ (⋃ j, Z j)ᶜ) (e : ι → Trivialization ℂ (π ℂ E))
    [∀ i, (e i).IsLinear ℝ] (hVe : ∀ i, V i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ V i),
      (e i).mapOrientation (Fin 2) (hVe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(V i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' Z i : Set (V i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : V i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (c : ∀ i, (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hc : ∀ i, TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of B) (V i) (Z i)ᶜ) 2 (c i) =
      (g i).zeroClass (hg i)) :
    o.eulerClass Complex.finrank_real_complex =
      ∑ i, m i • (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomologyπ _ ℤ _ 2
        (c i) := by
  rw [o.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero Complex.finrank_real_complex hs hZ,
    o.singularCohomologyMap_thomClass_eq_sum_nsmul hs hZc hZd hZ hV hZV hVZ e hVe ho u g hu hg m
      hsug c hc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul]
  -- The map to `H²(B; ℤ)` is taken in degree `1 + 1`, the restriction in degree `2`.
  exact congrArg (m i • ·) (TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply
    (Set.subset_iUnion Z i) 2 (c i))

/-- *The Thom class read in a continuous frame.* Let $`\Phi x : \mathbb{C} \simeq E_{g x}` be a
continuous frame of the oriented plane bundle {lean}`E` along a map $`g : X \to B`, carrying the
complex orientation of $`\mathbb{C}` to the orientation of every fibre. The frame is a map of pairs
$`(X \times \mathbb{C}, X \times (\mathbb{C} \setminus \{0\})) \longrightarrow (E, E_0)`,
$`(x, w) \mapsto \Phi x w`, and it pulls the Thom class back to the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation,
pulled back along the projection to $`\mathbb{C}`. -/
theorem singularCohomologyMap_frame_thomClass {X : Type} [TopologicalSpace X] (g : X → B)
    (Φ : ∀ x, ℂ ≃L[ℝ] E (g x))
    (hΦ : Continuous fun q : X × ℂ ↦ TotalSpace.mk' ℂ (g q.1) (Φ q.1 q.2))
    (hoΦ : ∀ x, Complex.orientation.map (Fin 2) (Φ x).toLinearEquiv = o (g x)) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of (X × ℂ)) (B := {p | p.2 ≠ 0}) (TopCat.ofHom ⟨_, hΦ⟩)
          fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq) :
          prodThomPair X ℂ ⟶ thomPair ℂ E) 2
        (o.thomClass Complex.finrank_real_complex) =
      TopPair.singularCohomologyMap (prodThomPairSnd X ℂ) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) := by
  set Ψ : prodThomPair X ℂ ⟶ thomPair ℂ E := TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hΦ⟩)
    fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq)
  -- Classes of the Thom pair in the top degree are determined on the fibres.
  refine singularCohomology_prodThomPair_ext_of_finrank_eq Complex.finrank_real_complex fun x ↦ ?_
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) (g x)
  set eb := (trivializationAt ℂ E (g x)).continuousLinearEquivAt ℝ (g x) hb
  -- On the fibre over `x`, the frame is the linear isomorphism `Φ x` onto the fibre over `g x`:
  -- both composites send `w` to `(x, w)`, then to `Φ x w` in the fibre over `g x`. The maps of
  -- pairs involved do not expose their bodies, so each step cites its evaluation lemma.
  have hfib : prodThomPairFiberMap ℂ x ≫ Ψ =
      (Φ x).complZeroPairIso.hom ≫ fiberThomPairMap ℂ E (g x) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun w ↦
      ((congrArg (TopPair.Hom.fst Ψ) (prodThomPairFiberMap_fst_apply ℂ x w)).trans
        (TopPair.ofSubsetMap_fst_apply (X := TopCat.of (X × ℂ)) _ _ (x, w))).trans
      ((congrArg (TopPair.Hom.fst (fiberThomPairMap ℂ E (g x)))
          ((Φ x).complZeroPairIso_hom_fst_apply w)).trans
        (fiberThomPairMap_fst_apply ℂ E (g x) _)).symm)
  have hmap : (trivializationAt ℂ E (g x)).mapOrientation (Fin 2) hb (o (g x)) =
      Complex.orientation.map (Fin 2) ((Φ x).trans eb).toLinearEquiv := by
    rw [Trivialization.mapOrientation_apply, ← hoΦ x]
    exact (Orientation.map_trans _ _ _).symm
  rw [← TopPair.singularCohomologyMap_comp_apply, hfib, TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_fiberThomPairMap_thomClass _ _ hb, hmap,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
    ← ContinuousLinearEquiv.complZeroPairIso_trans,
    Orientation.singularCohomologyMap_localCohomologyClass,
    ← TopPair.singularCohomologyMap_comp_apply, prodThomPairFiberMap_comp_prodThomPairSnd,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- *The relative Euler class of a map read in a continuous frame is the zero class of its
coordinate.* Let $`\psi : X \to E` be a continuous map to the total space of the oriented plane
bundle {lean}`E`, nonzero off a set {lean}`S`, and let
$`\Phi(x) : \mathbb{C} \simeq E_{\pi(\psi(x))}` be a continuous frame of {lean}`E` along {lean}`ψ`,
carrying the complex orientation of $`\mathbb{C}` to the orientation of every fibre, in which
$`\psi(x) = \Phi(x)(c(x))`. Then the pull-back $`\psi^* U \in H^2(X, X \setminus S; \mathbb{Z})` of
the Thom class along {lean}`ψ`, as a map of pairs $`(X, X \setminus S) \longrightarrow (E, E_0)`, is
the zero class of the coordinate {lean}`c`. No trivialization of {lean}`E` over the image of
{lean}`ψ` is needed. -/
theorem singularCohomologyMap_thomPairMapOfNeZero_thomClass_eq_zeroClass {X : Type}
    [TopologicalSpace X] (ψ : C(X, TotalSpace ℂ E)) {S : Set X} (hS : ∀ x ∉ S, (ψ x).snd ≠ 0)
    (Φ : ∀ x, ℂ ≃L[ℝ] E (ψ x).proj)
    (hΦ : Continuous fun q : X × ℂ ↦ TotalSpace.mk' ℂ (ψ q.1).proj (Φ q.1 q.2))
    (hoΦ : ∀ x, Complex.orientation.map (Fin 2) (Φ x).toLinearEquiv = o (ψ x).proj)
    (c : C(X, ℂ)) (hc : ∀ x, Φ x (c x) = (ψ x).snd) (hcS : ∀ x ∉ S, c x ≠ 0) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ψ hS) 2
        (o.thomClass Complex.finrank_real_complex) =
      c.zeroClass hcS := by
  -- `ψ` factors as `J : x ↦ (x, c x)` followed by the frame `(x, w) ↦ Φ x w`, and `J` followed by
  -- the projection to `ℂ` is `c`.
  let J : TopPair.ofSubset (Sᶜ : Set (TopCat.of X)) ⟶ prodThomPair X ℂ :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x ↦ (x, c x), by fun_prop⟩) fun x hx ↦ hcS x hx
  -- On the ambient spaces, `J` followed by the frame is `x ↦ Φ x (c x)`, which is `ψ` by `hc`, and
  -- `J` followed by the projection is `x ↦ (x, c x).2 = c x`.
  have hJΨ : J ≫ TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hΦ⟩)
      (fun q hq ↦ mem_zeroSectionCompl.2 ((Φ q.1).map_ne_zero_iff.2 hq)) =
      thomPairMapOfNeZero ψ hS :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := TopCat.ofHom ψ) _ _
      (fun x hx ↦ mem_zeroSectionCompl.2 (hS x hx)) (TopCat.ext fun x ↦
        (congrArg (TotalSpace.mk' ℂ (ψ x).proj) (hc x)).trans (TotalSpace.eta _))).trans
      (TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
        (thomPairMapOfNeZero_fst ψ hS).symm))
  have hJ : J ≫ prodThomPairSnd X ℂ = TopPair.ofSubsetMap (TopCat.ofHom c)
      (c.mapsTo_compl_compl_zero hcS) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ (prodThomPairSnd_fst_apply ℂ _).trans
      ((congrArg Prod.snd (TopPair.ofSubsetMap_fst_apply (X := TopCat.of X) _ _ x)).trans
        (TopPair.ofSubsetMap_fst_apply (X := TopCat.of X) _ _ x).symm))
  rw [← hJΨ, TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_frame_thomClass (fun x ↦ (ψ x).proj) Φ hΦ hoΦ,
    ← TopPair.singularCohomologyMap_comp_apply, hJ, ContinuousMap.zeroClass_def]

end VectorBundleOrientation

end TauCeti
