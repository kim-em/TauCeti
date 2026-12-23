/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.LocalIndex
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Topology.Homotopy.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero class of a complex function and its multiplicity law

Let $`g : B \to \mathbb{C}` be a continuous function on a space $`B`, nonzero off a set $`Z`. Then
$`g` is a map of pairs $`(B, B \setminus Z) \to (\mathbb{C}, \mathbb{C} \setminus \{0\})`, and the
*zero class* of $`g` ({forward}`ContinuousMap.zeroClass`) is the pull-back along it of the generator
of $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation of
$`\mathbb{C}`. It is a class of $`H^2(B, B \setminus Z; \mathbb{Z})` supported on $`Z`. Read as a
section of the trivial complex line $`B \times \mathbb{C}`, $`g` has this class as its relative
Euler class; more generally, the relative Euler class of a section of an oriented plane bundle is,
in a local trivialization, the zero class of its fibre coordinate
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity")}`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`).
This file proves the laws that make the zero class a cohomological count of the zeros of $`g` with
multiplicity, the analogues of those of the zero charge
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.ZeroCharge")}`ContinuousMap.zeroCharge`),
which counts the zeros of $`g` along a disc:

* *naturality*: pulling back along a map of pairs
  $`(B', B' \setminus Z') \longrightarrow (B, B \setminus Z)` gives the zero class of the composite
  ({forward}`ContinuousMap.singularCohomologyMap_zeroClass`);
* *vacuum*: it vanishes when $`g` vanishes nowhere
  ({forward}`ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero`);
* *homotopy invariance*: a homotopy from $`g_0` to $`g_1` through functions nonzero off $`Z` does
  not change it ({forward}`ContinuousMap.zeroClass_eq_of_homotopy`). With excision, this gives
  Rouché's principle for a closed $`Z`: if $`\|g_0 - g_1\| < \|g_1\|` on $`U \setminus Z` for an
  open neighbourhood $`U` of $`Z`, then $`g_0` and $`g_1` have the same zero class
  ({forward}`ContinuousMap.zeroClass_eq_of_forall_mem_norm_sub_lt`), since the straight-line
  homotopy between them on $`U` does not vanish off $`Z`;
* *gauge invariance*: multiplying $`g` by a function $`u` vanishing nowhere does not change it
  ({forward}`ContinuousMap.zeroClass_mul_left`), with no hypothesis on $`B`, although $`u` need not
  have a logarithm;
* *multiplicity*: the zero class of $`g^m` is $`m` times that of $`g`
  ({forward}`ContinuousMap.zeroClass_pow`), and so is the zero class of $`u \cdot g^m` for $`u`
  vanishing nowhere ({forward}`ContinuousMap.zeroClass_mul_pow`);
* *degree*: on an oriented surface, the zero class of a function with compact zero set pairs with
  the fundamental class along the zero set to the local degree of the function at the origin
  ({forward}`ContinuousMap.kronecker_zeroClass_fundamentalClassOn`); for a function vanishing at a
  single point, it pairs with the local orientation there to the local index of the function at that
  point ({forward}`ContinuousMap.kronecker_zeroClass_eq_localIndex`).

The multiplicity law is the local model for the line bundle of a divisor with multiplicities. A
section $`\alpha` of a complex line which, in a local trivialization, is $`u \cdot g^m` with $`u`
vanishing nowhere, vanishes to order $`m` along the zero set of $`g`, and its relative Euler class
there is $`m` times the zero class of the defining function $`g`. Summing over components through
the locality of relative Euler classes
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.DisjointZeros")}`TauCeti.VectorBundleOrientation.singularCohomologyMap_interPairMapOfSubset_thomClass`)
is how the first Chern class of a line is compared with the weighted zero divisor of a section, as
for the line $`E \simeq O(\Sigma m_a C_a)` of a limit of Seiberg–Witten solutions in Taubes's
analysis.

The multiplicity law is the action of the power map $`z \mapsto z^m` on
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})`, which is multiplication by its local
index $`m` at the origin ({forward}`TauCeti.singularCohomologyMap_pow_localCohomologyClass`, from
{name}`Orientation.singularCohomologyMap_localCohomologyClass_eq_localIndex_smul` and
{name}`TauCeti.HomologicalOrientation.localIndex_pow`). The zero class of the identity of
$`\mathbb{C}` is the generator itself ({forward}`ContinuousMap.zeroClass_id`). Gauge invariance
factors $`u \cdot g` through the pair
$`(\mathbb{C}^* \times \mathbb{C}, \mathbb{C}^* \times \mathbb{C}^*)`, the Thom pair of the product
bundle $`\mathbb{C}^* \times \mathbb{C} \to \mathbb{C}^*` ({name}`TauCeti.prodThomPair`), on which
multiplication $`(w, z) \mapsto w z` and the projection $`(w, z) \mapsto z` pull back the generator
to the same class: classes of that pair in degree two are determined on the fibres
({name}`TauCeti.singularCohomology_prodThomPair_ext`), and on the fibre over $`w` multiplication by
$`w \ne 0` has local index one.

## Main definitions

* {forward}`ContinuousMap.zeroClass`: the zero class
  $`g^* \gamma \in H^2(B, B \setminus Z; \mathbb{Z})` of $`g : B \to \mathbb{C}`.

## Main results

* {forward}`ContinuousMap.zeroClass_id`: the zero class of the identity of $`\mathbb{C}` is the
  generator.
* {forward}`ContinuousMap.singularCohomologyMap_zeroClass`: naturality.
* {forward}`ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero`: the vacuum law.
* {forward}`ContinuousMap.zeroClass_eq_of_homotopy`,
  {forward}`ContinuousMap.zeroClass_eq_of_forall_mem_norm_sub_lt`: homotopy invariance and Rouché's
  principle.
* {forward}`ContinuousMap.zeroClass_mul_left`: invariance under nowhere vanishing factors.
* {forward}`ContinuousMap.zeroClass_pow`, {forward}`ContinuousMap.zeroClass_mul_pow`: the
  multiplicity law.
* {forward}`ContinuousMap.kronecker_zeroClass_fundamentalClassOn`: the pairing with the fundamental
  class along the zero set is the local degree.
* {forward}`ContinuousMap.kronecker_zeroClass_eq_localIndex`: for a function vanishing at a single
  point, the pairing with the local orientation there is the local index.
* {forward}`TauCeti.singularCohomologyMap_pow_localCohomologyClass`: the power map $`z \mapsto z^m`
  acts on $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` by multiplication by $`m`.

## References

* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (Thom classes, Euler classes of sections and Poincaré duals of zero
  sets).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Set TauCeti

namespace ContinuousMap

variable {B : Type} [TopologicalSpace B]

/-- A function nonzero off {lean}`Z` maps the complement of {lean}`Z` into
$`\mathbb{C} \setminus \{0\}`. -/
theorem mapsTo_compl_compl_zero (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    MapsTo g Zᶜ ({0}ᶜ : Set ℂ) :=
  fun b hb ↦ hZ b hb

/-- *The zero class of a complex function.* For a continuous $`g : B \to \mathbb{C}` nonzero off
{lean}`Z`, the pull-back along the map of pairs
$`g : (B, B \setminus Z) \to (\mathbb{C}, \mathbb{C} \setminus \{0\})` of the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation of
$`\mathbb{C}`: the relative Euler class of {lean}`g`, read as a section of the trivial complex line,
in $`H^2(B, B \setminus Z; \mathbb{Z})`. -/
def zeroClass (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ)) 2
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)

theorem zeroClass_def (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    g.zeroClass hZ = TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ)) 2
      (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :=
  (rfl)

/-- The zero class of the identity of $`\mathbb{C}`, nonzero off the origin, is the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex orientation. -/
@[simp]
theorem zeroClass_id :
    (ContinuousMap.id ℂ).zeroClass (Z := {0}) (fun _ hz ↦ by simpa using hz) =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  rw [zeroClass_def, show TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id ℂ)) _ = 𝟙 _ from
    TopPair.ofSubsetMap_id _, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- *Naturality of the zero class.* Pulling the zero class of {lean}`g` back along a map of pairs
$`h : (B', B' \setminus Z') \longrightarrow (B, B \setminus Z)` gives the zero class of
$`g \circ h`. -/
theorem singularCohomologyMap_zeroClass {B' : Type} [TopologicalSpace B'] (h : C(B', B))
    {Z : Set B} {Z' : Set B'} (hh : MapsTo h Z'ᶜ Zᶜ) (g : C(B, ℂ)) (hZ : ∀ b ∉ Z, g b ≠ 0)
    (hZ' : ∀ b ∉ Z', g.comp h b ≠ 0) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of B') (Y := TopCat.of B) (TopCat.ofHom h) hh) 2
        (g.zeroClass hZ) =
      (g.comp h).zeroClass hZ' := by
  rw [zeroClass_def, zeroClass_def, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := TopCat.ofHom (g.comp h)) _ _
      ((g.comp h).mapsTo_compl_compl_zero hZ') (by ext; rfl)]

/-- *The vacuum law.* The zero class of a function vanishing nowhere is zero. -/
theorem zeroClass_eq_zero_of_forall_ne_zero (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0)
    (hg : ∀ b, g b ≠ 0) : g.zeroClass hZ = 0 := by
  -- The map of pairs factors through the pair `(ℂ ∖ {0}, ℂ ∖ {0})`, which has no relative
  -- cohomology.
  let g' : C(B, {z : ℂ // z ≠ 0}) := ⟨fun b ↦ ⟨g b, hg b⟩, by fun_prop⟩
  let i : C({z : ℂ // z ≠ 0}, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hg' : MapsTo g' Zᶜ (univ : Set {z : ℂ // z ≠ 0}) := mapsTo_univ _ _
  have hi : MapsTo i univ ({0}ᶜ : Set ℂ) := fun z _ ↦ z.property
  have hP : IsZero ((TopPair.ofSubset (univ : Set (TopCat.of {z : ℂ // z ≠ 0}))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :=
    TopPair.isZero_singularCohomology_of_surjective_map _ _ _ _
      (fun z ↦ ⟨(⟨z, mem_univ z⟩ : (univ : Set (TopCat.of {z : ℂ // z ≠ 0}))), rfl⟩) 2
  have := ModuleCat.isZero_iff_subsingleton.1 hP
  rw [zeroClass_def, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (X := TopCat.of B)
    (Y := TopCat.of {z : ℂ // z ≠ 0}) (g := TopCat.ofHom g') (g' := TopCat.ofHom i) hg' hi _
    (by ext; rfl), TopPair.singularCohomologyMap_comp_apply, Subsingleton.elim
    (TopPair.singularCohomologyMap _ 2 (Complex.orientation.localCohomologyClass _)) 0, map_zero]

/-- *Homotopy invariance of the zero class.* A homotopy from {lean}`g₀` to {lean}`g₁` through
functions that are nonzero off {lean}`Z` at every time does not change the zero class. -/
theorem zeroClass_eq_of_homotopy {g₀ g₁ : C(B, ℂ)} {Z : Set B} (hZ₀ : ∀ b ∉ Z, g₀ b ≠ 0)
    (hZ₁ : ∀ b ∉ Z, g₁ b ≠ 0) (F : g₀.Homotopy g₁) (hF : ∀ t, ∀ b ∉ Z, F (t, b) ≠ 0) :
    g₀.zeroClass hZ₀ = g₁.zeroClass hZ₁ := by
  rw [zeroClass_def, zeroClass_def]
  exact ConcreteCategory.congr_hom ((TopPair.ofSubsetHomotopy (X := TopCat.of B)
    (Y := TopCat.of ℂ) (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁) F
    fun t b hb ↦ hF t b hb).congr_singularCohomologyMap _ _ _ 2) _

/-- *Rouché's principle for the zero class.* Let {lean}`Z` be closed, with an open neighbourhood
{lean}`U`. If $`\|g_0 b - g_1 b\| < \|g_1 b\|` at every point $`b` of $`U \setminus Z`, then
{lean}`g₀` and {lean}`g₁` have the same zero class. The estimate is only needed on {lean}`U`. -/
theorem zeroClass_eq_of_forall_mem_norm_sub_lt {g₀ g₁ : C(B, ℂ)} {Z U : Set B}
    (hZ₀ : ∀ b ∉ Z, g₀ b ≠ 0) (hZ₁ : ∀ b ∉ Z, g₁ b ≠ 0) (hU : IsOpen U) (hZ : IsClosed Z)
    (hZU : Z ⊆ U) (h : ∀ b ∈ U, b ∉ Z → ‖g₀ b - g₁ b‖ < ‖g₁ b‖) :
    g₀.zeroClass hZ₀ = g₁.zeroClass hZ₁ := by
  rw [zeroClass_def, zeroClass_def]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_ofSubsetMap_eq_of_homotopy
    (X := TopCat.of B) (Y := TopCat.of ℂ) (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁) hU hZ hZU
    _ _ (.affine (g₀.comp ⟨Subtype.val, continuous_subtypeVal⟩)
      (g₁.comp ⟨Subtype.val, continuous_subtypeVal⟩))
    (fun t b hb ↦ Homotopy.affine_apply_ne_zero_of_norm_sub_lt (h b b.property hb)) 2) _

/-- *The zero class counts the zeros with their local degree.* Let {lean}`M` be a surface with
homological orientation {lean}`o`, and let $`g : M \to \mathbb{C}` be continuous with compact zero
set. The zero class of {lean}`g` pairs with the fundamental class $`[M]_{g^{-1}(0)}` of {lean}`M`
along the zero set to the local degree of {lean}`g` at the origin, for any homological orientation
{lean}`oℂ` of $`\mathbb{C}` selecting the complex orientation at the origin. -/
theorem kronecker_zeroClass_fundamentalClassOn {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex) (g : C(M, ℂ))
    (h : IsCompact (g ⁻¹' {0})) :
    (((TopPair.ofSubset ((g ⁻¹' {0})ᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
      (g.zeroClass fun _ hb ↦ hb)).hom (o.fundamentalClassOn hE h)).down =
      o.localDegree oℂ hE g 0 :=
  Complex.orientation.kronecker_singularCohomologyMap_localCohomologyClass_fundamentalClassOn
    Complex.finrank_real_complex o hE oℂ hoℂ g h

/-- *The zero class at an isolated zero is the local index.* Let {lean}`M` be a surface with
homological orientation {lean}`o`, and let $`g : M \to \mathbb{C}` be continuous, vanishing at
{lean}`x` and nowhere else. The zero class of {lean}`g` in $`H^2(M, M \setminus \{x\}; \mathbb{Z})`
pairs with the local orientation {lean}`o x` to the local index of {lean}`g` at {lean}`x`, for any
homological orientation {lean}`oℂ` of $`\mathbb{C}` selecting the complex orientation at the origin.
-/
theorem kronecker_zeroClass_eq_localIndex {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex) (g : C(M, ℂ))
    {x : M} (hg : g ⁻¹' {0} = {x}) :
    (((TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
      (g.zeroClass fun b hb h0 ↦ hb (hg ▸ h0 : b ∈ ({x} : Set M)))).hom (o x).val).down =
      o.localIndex oℂ g x := by
  -- The zero set is `{x}`, along which the fundamental class is the local orientation at `x` and
  -- the local degree at the origin is the local index at `x`.
  have key : ∀ (Z : Set M) (hZ : g ⁻¹' {0} = Z) (hc : IsCompact Z),
      (((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
        (g.zeroClass fun b hb h0 ↦ hb (hZ ▸ h0 : b ∈ Z))).hom (o.fundamentalClassOn hE hc)).down =
        o.localDegree oℂ hE g 0 := by
    rintro Z rfl hc
    exact kronecker_zeroClass_fundamentalClassOn o hE oℂ hoℂ g hc
  rw [← o.localDegree_eq_localIndex oℂ hE Complex.finrank_real_complex g hg,
    ← key {x} hg isCompact_singleton, HomologicalOrientation.fundamentalClassOn_singleton]

end ContinuousMap

namespace TauCeti

/-- A map $`f : \mathbb{C} \to \mathbb{C}` vanishing at the origin and nowhere else, whose local
index at the origin is {lean}`c` for every homological orientation of $`\mathbb{C}`, pulls the
generator of $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` selected by the complex
orientation back to {lean}`c` times that generator. -/
private theorem singularCohomologyMap_localCohomologyClass_of_localIndex (f : C(ℂ, ℂ))
    (hf₀ : f 0 = 0) (hf : f ⁻¹' {0} ⊆ {0}) {c : ℤ}
    (hc : ∀ o : HomologicalOrientation ℂ ℂ 2, o.localIndex o f 0 = c) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of ℂ) (Y := TopCat.of ℂ) (B := {0}ᶜ) (B' := {0}ᶜ)
          (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf))) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      c • Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  have h := Complex.orientation.singularCohomologyMap_localCohomologyClass_eq_localIndex_smul
    Complex.finrank_real_complex (.ofSimplyConnectedSpace 0
      (Complex.orientation.localOrientation Complex.finrank_real_complex))
    (HomologicalOrientation.ofSimplyConnectedSpace_apply_self _ _) f hf₀ hf
  rwa [hc] at h

/-- *The power map acts on $`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})` by {lean}`m`.*
The power map $`z \mapsto z^m` of the pair $`(\mathbb{C}, \mathbb{C} \setminus \{0\})` pulls the
generator selected by the complex orientation back to {lean}`m` times that generator: for $`m \ne 0`
it acts by its local index {lean}`m` at the origin. -/
theorem singularCohomologyMap_pow_localCohomologyClass (m : ℕ) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom ⟨(· ^ m), continuous_pow m⟩)
          (fun _ hz ↦ pow_ne_zero m hz)) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      (m : ℤ) • Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- The map `z ↦ z ^ 0` vanishes nowhere.
    rw [Nat.cast_zero, zero_smul]
    exact ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero ⟨(· ^ 0), continuous_pow 0⟩
      (Z := {0}) (fun _ hz ↦ pow_ne_zero 0 hz) fun _ ↦ by simp
  exact singularCohomologyMap_localCohomologyClass_of_localIndex ⟨(· ^ m), continuous_pow m⟩
    (zero_pow hm) (fun _ hz ↦ (pow_eq_zero_iff hm).1 hz) fun o ↦ o.localIndex_pow m

/-- Multiplication $`(w, z) \mapsto w z` on $`\mathbb{C}^* \times \mathbb{C}`. -/
private def mulMap : C({z : ℂ // z ≠ 0} × ℂ, ℂ) := ⟨fun p ↦ p.1.val * p.2, by fun_prop⟩

/-- Multiplication maps $`\mathbb{C}^* \times \mathbb{C}^*` into $`\mathbb{C} \setminus \{0\}`. -/
private theorem mapsTo_mulMap : MapsTo mulMap {p | p.2 ≠ 0} ({0}ᶜ : Set ℂ) :=
  fun p hp ↦ mul_ne_zero p.1.property hp

/-- On the fibre of $`\mathbb{C}^* \times \mathbb{C} \to \mathbb{C}^*` over $`w`, multiplication
$`(w, z) \mapsto w z` is multiplication by $`w \ne 0`, which fixes the generator of
$`H^2(\mathbb{C}, \mathbb{C} \setminus \{0\}; \mathbb{Z})`. So multiplication and the projection
$`(w, z) \mapsto z` pull the generator back to the same class of the Thom pair
$`(\mathbb{C}^* \times \mathbb{C}, \mathbb{C}^* \times \mathbb{C}^*)`. -/
private theorem singularCohomologyMap_mulMap_localCohomologyClass :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
          (TopCat.ofHom mulMap) mapsTo_mulMap) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      TopPair.singularCohomologyMap (prodThomPairSnd {z : ℂ // z ≠ 0} ℂ) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) := by
  -- Classes of the Thom pair in the top degree are determined on the fibres.
  refine singularCohomology_prodThomPair_ext_of_finrank_eq Complex.finrank_real_complex fun w ↦ ?_
  let μ : C(ℂ, ℂ) := ⟨(w.val * ·), continuous_const.mul continuous_id⟩
  have hμ : μ ⁻¹' {0} ⊆ {0} := fun z hz ↦ (mul_eq_zero.1 hz).resolve_left w.property
  have h := singularCohomologyMap_localCohomologyClass_of_localIndex μ (mul_zero _) hμ fun o ↦
    o.localIndex_eq_one_of_hasDerivAt ((hasDerivAt_id (0 : ℂ)).const_mul w.val)
      (by simpa using w.property)
  rw [one_smul] at h
  -- On the fibre over `w`, multiplication is the map of pairs of `μ`.
  have hfib : prodThomPairFiberMap ℂ w ≫
      TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
        (TopCat.ofHom mulMap) mapsTo_mulMap =
      TopPair.ofSubsetMap (TopCat.ofHom μ) ((mapsTo_preimage _ _).mono_left
        (compl_subset_compl.2 hμ)) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply]
      exact congrArg mulMap (prodThomPairFiberMap_fst_apply ℂ w x))
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    prodThomPairFiberMap_comp_prodThomPairSnd, TopPair.singularCohomologyMap_id, hfib, h,
    ConcreteCategory.id_apply]

end TauCeti

namespace ContinuousMap

variable {B : Type} [TopologicalSpace B]

/-- *Gauge invariance of the zero class.* Multiplying {lean}`g` by a function {lean}`u` vanishing
nowhere does not change its zero class. No hypothesis on {lean}`B` is needed: {lean}`u` need not
have a logarithm. -/
theorem zeroClass_mul_left (u g : C(B, ℂ)) (hu : ∀ b, u b ≠ 0) {Z : Set B}
    (hZ : ∀ b ∉ Z, g b ≠ 0) :
    (u * g).zeroClass (fun b hb ↦ mul_ne_zero (hu b) (hZ b hb)) = g.zeroClass hZ := by
  -- Factor both maps of pairs through `b ↦ (u b, g b) : (B, B ∖ Z) ⟶ (ℂ* × ℂ, ℂ* × ℂ*)`.
  let ug : C(B, {z : ℂ // z ≠ 0} × ℂ) := ⟨fun b ↦ (⟨u b, hu b⟩, g b), by fun_prop⟩
  have hug : MapsTo ug Zᶜ {p | p.2 ≠ 0} := fun b hb ↦ hZ b hb
  let ψ : TopPair.ofSubset (Zᶜ : Set (TopCat.of B)) ⟶ prodThomPair {z : ℂ // z ≠ 0} ℂ :=
    TopPair.ofSubsetMap (TopCat.ofHom ug) hug
  have hmul : TopPair.ofSubsetMap (TopCat.ofHom (u * g))
      ((u * g).mapsTo_compl_compl_zero fun b hb ↦ mul_ne_zero (hu b) (hZ b hb)) =
      ψ ≫ TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
        (TopCat.ofHom mulMap) mapsTo_mulMap :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext; rfl)).symm
  have hsnd : TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ) =
      ψ ≫ prodThomPairSnd {z : ℂ // z ≠ 0} ℂ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      simp only [ψ, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        TopPair.ofSubsetMap_fst_apply]
      exact (prodThomPairSnd_fst_apply ℂ (ug x)).symm)
  rw [zeroClass_def, zeroClass_def, hmul, hsnd, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, singularCohomologyMap_mulMap_localCohomologyClass]

/-- *The multiplicity law of the zero class.* The zero class of $`g^m` is {lean}`m` times the zero
class of {lean}`g`. -/
theorem zeroClass_pow (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) (m : ℕ) :
    (g ^ m).zeroClass (fun b hb ↦ by simpa using pow_ne_zero m (hZ b hb)) =
      m • g.zeroClass hZ := by
  -- The map of pairs of `g ^ m` is that of `g` followed by the power map of `ℂ`.
  rw [zeroClass_def, zeroClass_def, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
    (g := TopCat.ofHom g) (g' := TopCat.ofHom ⟨(· ^ m), continuous_pow m⟩)
    (g.mapsTo_compl_compl_zero hZ) (fun _ hz ↦ pow_ne_zero m hz) _ (by ext; simp),
    TopPair.singularCohomologyMap_comp_apply, singularCohomologyMap_pow_localCohomologyClass m,
    map_zsmul, natCast_zsmul]

/-- *The zero class of a section vanishing to order {lean}`m`.* If {lean}`u` vanishes nowhere, the
zero class of $`u \cdot g^m` is {lean}`m` times the zero class of {lean}`g`: a function which is, up
to a unit, the {lean}`m`-th power of a defining function of its zero set has {lean}`m` times the
zero class of that defining function. -/
theorem zeroClass_mul_pow (u g : C(B, ℂ)) (hu : ∀ b, u b ≠ 0) {Z : Set B}
    (hZ : ∀ b ∉ Z, g b ≠ 0) (m : ℕ) :
    (u * g ^ m).zeroClass
        (fun b hb ↦ by simpa using mul_ne_zero (hu b) (pow_ne_zero m (hZ b hb))) =
      m • g.zeroClass hZ := by
  rw [zeroClass_mul_left u (g ^ m) hu fun b hb ↦ by simpa using pow_ne_zero m (hZ b hb),
    zeroClass_pow g hZ m]

end ContinuousMap
