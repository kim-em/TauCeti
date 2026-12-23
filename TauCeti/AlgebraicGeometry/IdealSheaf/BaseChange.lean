/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of ideal sheaves

This file identifies the closed subscheme of an ideal sheaf pulled back along a fibre-product
projection with the corresponding base change. It also records the resulting preservation of
flatness and fibre rank for the closed subscheme, and the affine-local form of that flatness: over
affine opens $`W \subseteq S` and $`U \subseteq f^{-1} W`, the quotient $`\Gamma(X, U) / I(U)` is
flat over $`\Gamma(S, W)`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.flat_appLE_comp_ofHom_quotient_mk)}`flat_appLE_comp_ofHom_quotient_mk`).
Conversely, flatness of that quotient is exactly flatness of the restricted subscheme morphism
({forward}`TauCeti.flat_resLE_subschemeι_iff`).

The ideal sheaf of a closed immersion pulled back along any pullback square is the inverse image of
its ideal sheaf ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback`).
Pulling back along a monomorphism $`j` recovers the original ideal sheaf when its subscheme has
closed composite with $`j`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isClosedImmersion_comp`). Along a
closed immersion, this applies to kernel ideal sheaves
({forward}`AlgebraicGeometry.Scheme.Hom.comap_ker_comp_of_isClosedImmersion`). Pushing forward an
inverse image recovers the supremum with {name}`AlgebraicGeometry.Scheme.Hom.ker` of $`j`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion`). Consequently
the ideal sheaf of $`a` is nilpotent when a power of that of $`a \gg j` lies in
{name}`AlgebraicGeometry.Scheme.Hom.ker` of $`j`
({forward}`AlgebraicGeometry.Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le`). Analogously, the ideal
sheaf of any quasi-compact morphism pulled back along an open immersion is the inverse image of its
ideal sheaf
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion`).
In particular, for a section $`s` of $`f : X \longrightarrow S` which is a closed immersion, the
ideal sheaf of its base change $`T \longrightarrow X \times_S T` along $`g : T \longrightarrow S` is
the inverse image of the ideal sheaf of $`s`
({forward}`CategoryTheory.SplitEpi.ker_pullback_section`), and the same holds for the product of the
ideal sheaves of finitely many sections
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.prod_ker_pullback_section`). Taking the ideal
sheaf of a section, or of a finite family of sections, therefore commutes with arbitrary base
change, and for two closed-immersion sections $`\delta` and $`x_0` of the same morphism, pulling
$`\ker x_0` back along $`\delta` agrees with pulling $`\ker \delta` back along $`x_0`
({forward}`AlgebraicGeometry.Scheme.Hom.comap_ker_comm_of_comp_eq_id`).

The closed subscheme of the inverse image {name}`AlgebraicGeometry.Scheme.IdealSheafData.comap` of
$`I` by $`g` along $`g : X' \longrightarrow X` is the base change of the closed subscheme of $`I`
along $`g`. For any commutative square $`g \gg q = q' \gg f` it lies over the closed subscheme of
$`I` ({name}`AlgebraicGeometry.Scheme.IdealSheafData.comap_subschemeι_comp_comp`); when the square
is a pullback square, it is the base change over $`S` of the closed subscheme of $`I`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_subschemeMap_comap`, preserving
finiteness, flatness, and finite presentation over the base). If the composite into the base is a
closed immersion, its image ideal sheaf commutes with pullback by
{forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isPullback_of_isClosedImmersion_comp`.
Sections of $`V(I)` base-change to sections of $`V(\operatorname{comap}_g(I))` via
{forward}`AlgebraicGeometry.Scheme.IdealSheafData.pullbackSubschemeSection`. If the closed subscheme
of $`I` is finite over a base $`S` and $`g` is finite, so is the closed subscheme of
$`\operatorname{comap}_g(I)`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.isFinite_comap_subschemeι_comp`). If the closed
subscheme of $`I` is finite and flat over $`S` and $`g` is finite and flat of constant rank $`n`,
the rank over $`S` of the closed subscheme of $`\operatorname{comap}_g(I)` is $`n` times that of
$`I` ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`). For
relative effective Cartier divisors on relative curves, whose degree is this rank, this is the
statement that inverse images under finite flat morphisms of constant degree multiply degrees.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S T X : Scheme.{u}}

/-- The closed subscheme cut out by the pullback of an ideal sheaf along a fibre-product
projection is the base change of its original closed subscheme. -/
noncomputable def comapPullbackFstIso (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comap (pullback.fst f g)).subscheme ≅ pullback (I.subschemeι ≫ f) g :=
  I.comapIso (pullback.fst f g) ≪≫
    pullbackSymmetry (pullback.fst f g) I.subschemeι ≪≫
      pullbackRightPullbackFstIso f g I.subschemeι

/-- The base-change comparison preserves the projection to the original closed subscheme. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_hom_fst (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).hom ≫ pullback.fst (I.subschemeι ≫ f) g =
      subschemeMap _ _ (pullback.fst f g) (I.le_map_comap _) := by
  simp [comapPullbackFstIso, Category.assoc]

/-- The inverse base-change comparison preserves the projection to the original closed
subscheme. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_inv_fst (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).inv ≫
        subschemeMap _ _ (pullback.fst f g) (I.le_map_comap _) =
      pullback.fst (I.subschemeι ≫ f) g := by
  rw [← comapPullbackFstIso_hom_fst, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- The base-change comparison preserves the projection to the new base. -/
@[reassoc (attr := simp)]
theorem comapPullbackFstIso_hom_snd (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) :
    (I.comapPullbackFstIso f g).hom ≫ pullback.snd (I.subschemeι ≫ f) g =
      (I.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g := by
  simp [comapPullbackFstIso, Category.assoc]

/-- Flatness of the closed subscheme over the base is preserved by arbitrary base change. -/
theorem flat_comap_subschemeι_comp_snd (I : X.IdealSheafData) (f : X ⟶ S)
    (g : T ⟶ S) [Flat (I.subschemeι ≫ f)] :
    Flat ((I.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g) := by
  rw [← comapPullbackFstIso_hom_snd]
  infer_instance

/-- *Ideal sheaves of closed immersions are stable under base change.* If
$`i' : P \longrightarrow X` is the base change of a closed immersion $`i : Z \longrightarrow Y`
along $`f : X \longrightarrow Y`, then the ideal sheaf of {lean}`i'` is the inverse image of the
ideal sheaf of {lean}`i`. -/
theorem ker_eq_comap_of_isPullback {P Y Z : Scheme.{u}} {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y}
    (i : Z ⟶ Y) [IsClosedImmersion i] (h : IsPullback i' g f i) : i'.ker = i.ker.comap f := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso, ker_fst_of_isClosedImmersion]

/-- The defining ideal of a nilpotent closed immersion remains nilpotent after base change. -/
theorem isNilpotent_ker_of_isPullback {P Y Z : Scheme.{u}} {i' : P ⟶ X} {g : P ⟶ Z}
    {f : X ⟶ Y} (i : Z ⟶ Y) [IsClosedImmersion i] (h : IsPullback i' g f i)
    (hnil : IsNilpotent i.ker) : IsNilpotent i'.ker := by
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, ?_⟩
  simp only [ker_eq_comap_of_isPullback i h, ← comap_pow, hn, zero_eq_bot, comap_bot]

/-- Pulling a closed schematic image back along a monomorphism recovers the ideal sheaf. -/
@[simp]
theorem comap_map_of_isClosedImmersion_comp {Y : Scheme.{u}} (I : X.IdealSheafData) (j : X ⟶ Y)
    [Mono j] [IsClosedImmersion (I.subschemeι ≫ j)] : (I.map j).comap j = I := by
  have hsq : IsPullback I.subschemeι (𝟙 _) j (I.subschemeι ≫ j) :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := I.subschemeι)
      (f := I.subschemeι ≫ j) (g := j) ⟨by simp⟩).flip
  simpa [IdealSheafData.map] using (ker_eq_comap_of_isPullback (I.subschemeι ≫ j) hsq).symm

/-- Pulling the kernel ideal sheaf of $`i \gg j` back along a closed immersion {lean}`j` recovers
{lean}`i.ker`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.comap_ker_comp_of_isClosedImmersion {Y Z : Scheme.{u}}
    (i : Z ⟶ X) (j : X ⟶ Y) [IsClosedImmersion j] : (i ≫ j).ker.comap j = i.ker := by
  rw [Scheme.Hom.ker_comp, comap_map_of_isClosedImmersion_comp]

/-- If the {lean}`m`-th power of the ideal sheaf of $`a \gg j`, for a closed immersion {lean}`j`,
lies in the ideal sheaf of {lean}`j`, then the ideal sheaf of {lean}`a` has vanishing {lean}`m`-th
power. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le {Y Z : Scheme.{u}}
    (a : Z ⟶ X) (j : X ⟶ Y) [IsClosedImmersion j] {m : ℕ} (h : (a ≫ j).ker ^ m ≤ j.ker) :
    a.ker ^ m = ⊥ := by
  rw [← le_bot_iff, ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion a j, ← comap_pow,
    ← j.comap_ker_self]
  exact comap_mono j h

/-- For ideal sheaves $`I \le J`, the ideal sheaf of the inclusion $`V(J) \longrightarrow V(I)` is
the inverse image of {lean}`J` along $`V(I) \longrightarrow X`. -/
@[simp]
theorem ker_inclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    (inclusion h).ker = J.comap I.subschemeι := by
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion (inclusion h) I.subschemeι,
    inclusion_subschemeι, ker_subschemeι]

/-- Pushing the inverse image of {lean}`J` along a closed immersion {lean}`j` back forward along
{lean}`j` recovers {lean}`J ⊔ j.ker`. -/
@[simp]
theorem map_comap_of_isClosedImmersion {Y : Scheme.{u}} (J : Y.IdealSheafData) (j : X ⟶ Y)
    [IsClosedImmersion j] : (J.comap j).map j = J ⊔ j.ker := by
  let J' : Y.IdealSheafData := J ⊔ j.ker
  have hJ' : J'.comap j = J.comap j := by simp [J']
  let u : J'.subscheme ⟶ X :=
    IsClosedImmersion.lift j J'.subschemeι (le_sup_right.trans_eq J'.ker_subschemeι.symm)
  have hu : u ≫ j = J'.subschemeι :=
    IsClosedImmersion.lift_fac j J'.subschemeι (le_sup_right.trans_eq J'.ker_subschemeι.symm)
  have : IsClosedImmersion (u ≫ j) := hu.symm ▸ inferInstance
  have : IsClosedImmersion u := .of_comp_isClosedImmersion u j
  have huker : u.ker = (J.comap j).subschemeι.ker := by
    rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion u j, hu, J'.ker_subschemeι, hJ',
      ker_subschemeι]
  let e : (J.comap j).subscheme ⟶ J'.subscheme :=
    IsClosedImmersion.lift u (J.comap j).subschemeι huker.le
  have : IsIso e := IsClosedImmersion.isIso_lift u (J.comap j).subschemeι huker
  have he : e ≫ J'.subschemeι = (J.comap j).subschemeι ≫ j := by
    rw [← hu, ← Category.assoc, IsClosedImmersion.lift_fac]
  rw [IdealSheafData.map, ← he, Scheme.Hom.ker_comp_of_isIso, J'.ker_subschemeι]

/-- *Ideal sheaves of quasi-compact morphisms restrict to opens.* If $`f' : U \longrightarrow V` is
the base change of a quasi-compact morphism $`f : X \longrightarrow Y` along an open immersion
{lean}`iV : V ⟶ Y`, then the ideal sheaf of {lean}`f'` is the inverse image of the ideal sheaf of
{lean}`f`. -/
theorem ker_eq_comap_of_isPullback_of_isOpenImmersion {U V Y : Scheme.{u}} {f : X ⟶ Y}
    {f' : U ⟶ V} {iU : U ⟶ X} (iV : V ⟶ Y) [IsOpenImmersion iV] [QuasiCompact f]
    (H : IsPullback f' iU iV f) : f'.ker = f.ker.comap iV := by
  ext W : 2
  rw [ideal_comap_of_isOpenImmersion, ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV H]

/-- *Closed subschemes are stable under base change.* If $`X' \longrightarrow X` is the base change
of $`X \longrightarrow S` along $`S' \longrightarrow S`, then the closed subscheme of the inverse
image {lean}`I.comap g`, as a scheme over {lean}`S'`, is the base change along
$`S' \longrightarrow S` of the closed subscheme of {lean}`I`, as a scheme over {lean}`S`. -/
theorem isPullback_subschemeMap_comap {X' S' : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)
    {g : X' ⟶ X} {f' : X' ⟶ S'} {h : S' ⟶ S} (H : IsPullback g f' f h) :
    IsPullback (subschemeMap (I.comap g) I g (I.le_map_comap g))
      ((I.comap g).subschemeι ≫ f') (I.subschemeι ≫ f) h := by
  simpa [Category.assoc] using ((I.isPullback_comap_subschemeι g).paste_horiz H.flip).flip

/-- A closed schematic image commutes with arbitrary pullback of the ambient morphism. -/
lemma comap_map_of_isPullback_of_isClosedImmersion_comp {Y X' Y' : Scheme.{u}}
    (I : X.IdealSheafData) (j : X ⟶ Y)
    {p : X' ⟶ X} {q : Y' ⟶ Y} {j' : X' ⟶ Y'} (h : IsPullback p j' j q)
    [IsClosedImmersion (I.subschemeι ≫ j)] : (I.map j).comap q = (I.comap p).map j' :=
  (ker_eq_comap_of_isPullback (I.subschemeι ≫ j)
    (I.isPullback_subschemeMap_comap j h).flip).symm

/-- The degree of a finite flat closed subscheme is preserved by base change. More precisely, if
$`X' \longrightarrow X` is the base change of $`X \longrightarrow S` along $`S' \longrightarrow S`,
then the closed subscheme cut out by the inverse-image ideal sheaf has rank at $`s'` equal to the
original closed subscheme's rank at its image in {lean}`S`.

The hypothesis that the original closed subscheme is finite and flat is exactly what is needed
for the two rank functions. -/
theorem finrank_comap_of_isPullback {X' S' : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)
    (g : X' ⟶ X) (f' : X' ⟶ S') (h : S' ⟶ S)
    (H : IsPullback g f' f h) [Flat (I.subschemeι ≫ f)] [IsFinite (I.subschemeι ≫ f)]
    (s : S') :
    ((I.comap g).subschemeι ≫ f').finrank s = (I.subschemeι ≫ f).finrank (h s) :=
  Scheme.Hom.finrank_of_isPullback _ _ _ _ (I.isPullback_subschemeMap_comap f H) s

/-- *The ideal sheaf of a section commutes with base change.* For a section {lean}`h.section_` of
$`f : X \longrightarrow S` which is a closed immersion, as it is when {lean}`f` is separated, the
ideal sheaf of its base change $`T \longrightarrow X \times_S T` along
$`g : T \longrightarrow S` is the inverse image of the ideal sheaf of {lean}`h.section_` along the
projection $`X \times_S T \longrightarrow X`. -/
theorem _root_.CategoryTheory.SplitEpi.ker_pullback_section {f : X ⟶ S} (h : SplitEpi f)
    [IsClosedImmersion h.section_] (g : T ⟶ S) :
    (h.pullback g).section_.ker = h.section_.ker.comap (pullback.fst f g) :=
  ker_eq_comap_of_isPullback _ (h.isPullback_pullback_section g)

/-- The ideal sheaves of finitely many sections of $`f : X \longrightarrow S`, each a closed
immersion, commute with base change along $`g : T \longrightarrow S`: the product of the ideal
sheaves of the base-changed sections $`T \longrightarrow X \times_S T` is the inverse image of the
product of the original ideal sheaves. For sections through the smooth locus of a relative curve,
this is the statement that the divisor $`s_1 + \cdots + s_n` commutes with base change. -/
theorem prod_ker_pullback_section {ι : Type*} (t : Finset ι) {f : X ⟶ S}
    (h : ι → SplitEpi f) [∀ i, IsClosedImmersion (h i).section_] (g : T ⟶ S) :
    ∏ i ∈ t, ((h i).pullback g).section_.ker =
      (∏ i ∈ t, (h i).section_.ker).comap (pullback.fst f g) := by
  simp only [comap_prod, SplitEpi.ker_pullback_section]

/-- *Symmetry of section intersection.* For two closed-immersion sections {lean}`x₀` and {lean}`δ`
of a morphism $`f : X \longrightarrow S` (for instance, any two sections when {lean}`f` is
separated), pulling the ideal sheaf of {lean}`x₀` back along {lean}`δ` agrees with pulling the ideal
sheaf of {lean}`δ` back along {lean}`x₀`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.comap_ker_comm_of_comp_eq_id
    (x₀ δ : S ⟶ X) [IsClosedImmersion x₀] [IsClosedImmersion δ] {f : X ⟶ S}
    (hx₀ : x₀ ≫ f = 𝟙 S) (hδ : δ ≫ f = 𝟙 S) :
    x₀.ker.comap δ = δ.ker.comap x₀ := by
  have hp : pullback.fst δ x₀ = pullback.snd δ x₀ := by
    simpa [hδ, hx₀] using congrArg (· ≫ f) (pullback.condition (f := δ) (g := x₀))
  rw [← ker_eq_comap_of_isPullback x₀ (IsPullback.of_hasPullback δ x₀),
    ← ker_eq_comap_of_isPullback δ (IsPullback.of_hasPullback δ x₀).flip, hp]

/-- If the closed subscheme of {lean}`I` is flat over {lean}`S`, then over an affine open {lean}`W`
of {lean}`S`, the quotient $`\Gamma(X, U) / I(U)` is flat over $`\Gamma(S, W)` for every affine open
$`U \subseteq f^{-1} W`. -/
theorem flat_appLE_comp_ofHom_quotient_mk (I : X.IdealSheafData) (f : X ⟶ S)
    [Flat (I.subschemeι ≫ f)] {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))).hom.Flat := by
  have h := (I.subschemeι ≫ f).flat_appLE hW (U.property.preimage I.subschemeι)
    ((Scheme.Hom.preimage_mono _ hUW).trans_eq rfl)
  rw [← Scheme.Hom.appLE_comp_appLE I.subschemeι f W U.val _ hUW le_rfl,
    ← Scheme.Hom.app_eq_appLE, subschemeι_app, ← Category.assoc] at h
  exact (RingHom.Flat.respectsIso.cancel_right_isIso _ _).mp h

/-- *Inverse images of finite closed subschemes are finite.* If the closed subscheme of {lean}`I` is
finite over {lean}`S` through $`f : X \longrightarrow S` and $`g : X' \longrightarrow X` is finite,
then the closed subscheme of the inverse image {lean}`I.comap g`, which is $`X' \times_X`
{lean}`I.subscheme`, is finite over {lean}`S`. -/
theorem isFinite_comap_subschemeι_comp (I : X.IdealSheafData) (f : X ⟶ S)
    [IsFinite (I.subschemeι ≫ f)] {X' : Scheme.{u}} (g : X' ⟶ X) [IsFinite g] :
    IsFinite ((I.comap g).subschemeι ≫ g ≫ f) := by
  rw [← comapIso_hom_fst, Category.assoc, pullback.condition_assoc]
  infer_instance

/-- *Inverse images multiply ranks.* Suppose the closed subscheme of {lean}`I` is finite and flat
over {lean}`S` through $`f : X \longrightarrow S`, and $`g : X' \longrightarrow X` is finite and
flat of constant rank {lean}`n`. Then the rank over {lean}`S` of the closed subscheme of the inverse
image {lean}`I.comap g` is {lean}`n` times the rank of the closed subscheme of {lean}`I`.

For a relative effective Cartier divisor $`D` on {lean}`X` over {lean}`S` that is finite over
{lean}`S`, the inverse image $`g^{-1} D` is again a relative effective Cartier divisor
({name (scope := "TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic")}`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeEffectiveCartier.comap_of_flat`),
and this says $`\deg(g^{-1}(D)) = n \cdot \deg D`. -/
theorem finrank_comap_subschemeι_comp (I : X.IdealSheafData) (f : X ⟶ S)
    [Flat (I.subschemeι ≫ f)] [IsFinite (I.subschemeι ≫ f)] {X' : Scheme.{u}} (g : X' ⟶ X)
    [Flat g] [IsFinite g] {n : ℕ} (hg : ∀ x, g.finrank x = n) (s : S) :
    ((I.comap g).subschemeι ≫ g ≫ f).finrank s = n * (I.subschemeι ≫ f).finrank s := by
  -- The closed subscheme of `I.comap g` is `X' ×_X I.subscheme`, finite flat of rank `n` over
  -- `I.subscheme`.
  rw [← comapIso_hom_fst, Category.assoc, pullback.condition_assoc,
    Scheme.Hom.finrank_comp_left_of_isIso]
  exact Scheme.Hom.finrank_comp _ _ (fun x ↦ by rw [Scheme.Hom.finrank_pullback_snd, hg]) s

/-- Variant of {name}`isPullback_subschemeMap_comap` when {lean}`D' = D.comap pX`. -/
theorem isPullback_subschemeMap_of_eq {X' S' : Scheme.{u}} {f : X ⟶ S} {pX : X' ⟶ X}
    {f' : X' ⟶ S'} {t : S' ⟶ S} {D : X.IdealSheafData} {D' : X'.IdealSheafData}
    (hD' : D' = D.comap pX) (H : IsPullback pX f' f t) :
    IsPullback (subschemeMap D' D pX (hD' ▸ D.le_map_comap pX)) (D'.subschemeι ≫ f')
      (D.subschemeι ≫ f) t := by subst hD'; exact D.isPullback_subschemeMap_comap f H

/-- *The ideal sheaf of a section pulled back along a pullback square.* -/
theorem _root_.CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id {X' S' : Scheme.{u}}
    {f : X ⟶ S} {pX : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S} (H : IsPullback pX f' f t) {x : S ⟶ X}
    [IsClosedImmersion x] (hx : x ≫ f = 𝟙 S) {x' : S' ⟶ X'} (hx' : x' ≫ f' = 𝟙 S')
    (hcomm : x' ≫ pX = t ≫ x) : x'.ker = x.ker.comap pX :=
  ker_eq_comap_of_isPullback x
    (IsPullback.of_right (by rw [hx', hx]; exact .id_horiz t) hcomm H.flip)

section PullbackSubschemeSection

variable (I : X.IdealSheafData) {X' S' : Scheme.{u}} {f : X ⟶ S} {pX : X' ⟶ X} {f' : X' ⟶ S'}
  {t : S' ⟶ S} (H : IsPullback pX f' f t)

section
include H

/-- Finiteness of a closed subscheme over the base is preserved along any pullback square. -/
theorem isFinite_comap_subschemeι_comp_of_isPullback [IsFinite (I.subschemeι ≫ f)] :
    IsFinite ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

/-- Flatness of a closed subscheme over the base is preserved along any pullback square. -/
theorem flat_comap_subschemeι_comp_of_isPullback [Flat (I.subschemeι ≫ f)] :
    Flat ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

/-- Finite presentation of a closed subscheme over the base is preserved along any pullback
square. -/
theorem locallyOfFinitePresentation_comap_subschemeι_comp_of_isPullback
    [LocallyOfFinitePresentation (I.subschemeι ≫ f)] :
    LocallyOfFinitePresentation ((I.comap pX).subschemeι ≫ f') :=
  MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) ‹_›

end

variable {ι : Type*} (s : ι → (S ⟶ I.subscheme)) (hs : ∀ i, s i ≫ (I.subschemeι ≫ f) = 𝟙 S)

/-- *Base change of sections of a closed subscheme* along a pullback square {lean}`H`. -/
noncomputable def pullbackSubschemeSection (i : ι) : S' ⟶ (I.comap pX).subscheme :=
  (I.isPullback_subschemeMap_comap f H).flip.lift (𝟙 S') (t ≫ s i) (by simp [hs i])

/-- Each {name}`pullbackSubschemeSection` is a section of
$`V(\operatorname{comap}_{pX}(I)) \longrightarrow S'`. -/
@[reassoc (attr := simp)] theorem pullbackSubschemeSection_comp (i : ι) :
    I.pullbackSubschemeSection H s hs i ≫ ((I.comap pX).subschemeι ≫ f') = 𝟙 S' :=
  (I.isPullback_subschemeMap_comap f H).flip.lift_fst _ _ _

/-- Composing {name}`pullbackSubschemeSection` with
{lean}`subschemeMap (I.comap pX) I pX (I.le_map_comap pX)`, from $`V` of {lean}`I.comap pX` to
$`V(I)` recovers {lean}`t ≫ s i`.
-/
@[reassoc (attr := simp)] theorem pullbackSubschemeSection_subschemeMap (i : ι) :
    I.pullbackSubschemeSection H s hs i ≫ subschemeMap (I.comap pX) I pX (I.le_map_comap pX) =
      t ≫ s i :=
  (I.isPullback_subschemeMap_comap f H).flip.lift_snd _ _ _

/-- Over a separated $`f : X \longrightarrow S`, the product of the kernels of
{name}`pullbackSubschemeSection` is the inverse image along {lean}`pX` of
{lean}`∏ i, (s i ≫ I.subschemeι).ker`. -/
theorem prod_ker_pullbackSubschemeSection [IsSeparated f] [Fintype ι] :
    ∏ i, (I.pullbackSubschemeSection H s hs i ≫ (I.comap pX).subschemeι).ker =
      (∏ i, (s i ≫ I.subschemeι).ker).comap pX := by
  rw [comap_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx : (s i ≫ I.subschemeι) ≫ f = 𝟙 S := by rw [Category.assoc, hs i]
  have hx' : (I.pullbackSubschemeSection H s hs i ≫ (I.comap pX).subschemeι) ≫ f' = 𝟙 S' := by
    rw [Category.assoc, pullbackSubschemeSection_comp]
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id (s i ≫ I.subschemeι) hx
  refine H.ker_eq_comap_of_comp_eq_id hx hx' ?_
  rw [Category.assoc, ← subschemeMap_subschemeι (I.comap pX) I pX (I.le_map_comap pX),
    pullbackSubschemeSection_subschemeMap_assoc]

end PullbackSubschemeSection

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

variable {S X : Scheme.{u}}

/-- Flatness of the closed subscheme cut out by {lean}`I` over a pair of affine opens is equivalent
to flatness of its quotient algebra of sections over the base. -/
theorem flat_resLE_subschemeι_iff {I : X.IdealSheafData} {f : X ⟶ S}
    {W : S.Opens} (hW : IsAffineOpen W) (U : X.affineOpens)
    (hUW : U.val ≤ f ⁻¹ᵁ W) :
    Flat ((I.subschemeι ≫ f).resLE W (I.subschemeι ⁻¹ᵁ U.val)
      ((Scheme.Hom.preimage_mono I.subschemeι hUW).trans_eq rfl)) ↔
      (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))).hom.Flat := by
  have : IsAffine W.toScheme := hW
  have : IsAffine (I.subschemeι ⁻¹ᵁ U.val).toScheme := U.property.preimage I.subschemeι
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat),
    RingHom.Flat.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso _ _ _ _),
    ← Scheme.Hom.appLE_comp_appLE I.subschemeι f W U.val _ hUW le_rfl,
    ← Scheme.Hom.app_eq_appLE, subschemeι_app, ← Category.assoc]
  exact RingHom.Flat.respectsIso.cancel_right_isIso _ _

/-- Flatness of an affine section map followed by a quotient is module flatness for the
induced quotient algebra. The ideal may be arbitrary. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff (f : X ⟶ S)
    (W : S.Opens) (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W)
    (J : Ideal Γ(X, U)) :
    (f.appLE W U hUW ≫ CommRingCat.ofHom (Ideal.Quotient.mk J)).hom.Flat ↔
      let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
      Module.Flat Γ(S, W) (Γ(X, U) ⧸ J) := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  rw [← RingHom.flat_algebraMap_iff, IsScalarTower.algebraMap_eq Γ(S, W) Γ(X, U),
    Ideal.Quotient.algebraMap_eq, RingHom.algebraMap_toAlgebra,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom]

/-- Flatness of a closed subscheme can be checked on affine quotient neighbourhoods of its
points over each affine base open. No neighbourhoods of points outside the subscheme are needed. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.flat_subschemeι_comp_of_forall_exists
    (I : X.IdealSheafData) (f : X ⟶ S)
    (hI : ∀ (W : S.affineOpens) (x : I.subscheme), f (I.subschemeι x) ∈ W.val →
      ∃ (U : X.affineOpens) (hUW : U.val ≤ f ⁻¹ᵁ W.val), I.subschemeι x ∈ U.val ∧
        let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
        Module.Flat Γ(S, W) (Γ(X, U) ⧸ I.ideal U)) :
    Flat (I.subschemeι ≫ f) := by
  let : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  let : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{u}) (Q := @RingHom.Flat)
  let : MorphismProperty.RespectsRight (@Flat.{u}) (@IsOpenImmersion.{u}) :=
    MorphismProperty.Respects.toRespectsRight
  apply (IsZariskiLocalAtSource.iff_exists_resLE (P := @Flat.{u})).mpr
  intro x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (I.subschemeι x))) TopologicalSpace.isOpen_univ
  obtain ⟨U, hUW, hxU, hflat⟩ := hI ⟨W, hW⟩ x hxW
  refine ⟨W, I.subschemeι ⁻¹ᵁ U.val, hxU,
    (Scheme.Hom.preimage_mono _ hUW).trans_eq rfl, ?_⟩
  rw [flat_resLE_subschemeι_iff hW U hUW,
    Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff f W U hUW]
  exact hflat

end TauCeti
