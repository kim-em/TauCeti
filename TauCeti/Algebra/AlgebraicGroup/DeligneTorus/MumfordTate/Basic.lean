/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group of a homomorphism from the Deligne torus

Let $`G` be an affine group over $`\mathbb{Q}` with coordinate Hopf algebra $`H`, and let
$`h : S \to G_{\mathbb{R}}` be a homomorphism of real algebraic groups from the Deligne torus
$`S = \operatorname{Res}_{\mathbb{C}/\mathbb{R}} \mathbb{G}_m`. On coordinate rings $`h` is a
morphism of commutative Hopf $`\mathbb{R}`-algebras
$`\mathbb{R} \otimes_{\mathbb{Q}} H \longrightarrow O(S)`. For $`G = \operatorname{GL}(V)` with $`V`
a finite-dimensional $`\mathbb{Q}`-vector space, such an $`h` whose weight is defined over
$`\mathbb{Q}` is a rational Hodge structure on $`V`; for a Shimura datum $`(G, X)` it is a point
$`h \in X`.

The *Mumford–Tate group* $`\operatorname{MT}(h)` is the smallest closed subgroup of $`G`, defined
over $`\mathbb{Q}`, through whose real extension $`h` factors. Closed $`\mathbb{Q}`-subgroups of
$`G` correspond to Hopf ideals of $`H`, and $`h` factors through the real extension of the subgroup
cut out by a Hopf ideal $`I` exactly when $`h` kills the base change $`I_{\mathbb{R}}`. So
$`\operatorname{MT}(h)` is cut out by the largest Hopf ideal of $`H` whose real extension $`h`
kills: the contraction to $`\mathbb{Q}` of the largest Hopf ideal of
$`\mathbb{R} \otimes_{\mathbb{Q}} H` killed by $`h`
({name}`TauCeti.CommHopfAlgCat.contractHopfIdeal`). As a supremum of Hopf ideals it needs no
argument that the kernel of $`H \to \mathbb{R} \otimes_{\mathbb{Q}} H \to O(S)` is itself a Hopf
ideal.

## Main declarations

* {forward_lean}`TauCeti.DeligneTorus.mumfordTateHopfIdeal h`: the Hopf ideal of $`H` cutting out
  $`\operatorname{MT}(h)`, the Hopf-ideal contraction of the largest Hopf ideal contained in the
  kernel of the coordinate map of $`h` ({forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_def`).
* {forward}`TauCeti.DeligneTorus.le_mumfordTateHopfIdeal_iff`: *minimality*; $`\operatorname{MT}(h)`
  is contained in the closed $`\mathbb{Q}`-subgroup cut out by $`I` exactly when $`h` kills
  $`I_{\mathbb{R}}`.
* {forward}`TauCeti.DeligneTorus.mumfordTateLift`,
  {forward}`TauCeti.DeligneTorus.baseChangeMap_mkQuotient_comp_mumfordTateLift` and
  {forward}`TauCeti.DeligneTorus.mumfordTateLift_unique`: $`h` factors uniquely through the
  real extension of $`\operatorname{MT}(h)`.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_toIdeal_le_ker`: a homomorphism into $`G`
  defined over $`\mathbb{Q}` whose real extension factors through $`h` lands in
  $`\operatorname{MT}(h)`.
* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_eq_augmentation_iff`: $`\operatorname{MT}(h)`
  is trivial exactly when $`h` is trivial.
* {forward}`TauCeti.DeligneTorus.comapOfSurjective_mumfordTateHopfIdeal`: an isomorphism of affine
  groups over $`\mathbb{Q}` carries the Mumford–Tate group of $`h` to that of its composite with
  $`h`.
* {forward}`TauCeti.DeligneTorus.mumfordTateQuotientIsoOfIso`: for an isomorphism $`e : H \cong L`
  of coordinate Hopf algebras, the coordinate isomorphism between the Mumford–Tate group of $`h` and
  that of its twist by $`e`.
* {forward}`TauCeti.DeligneTorus.exists_finset_sup_eq_mumfordTateHopfIdeal`: for noetherian $`H`,
  $`\operatorname{MT}(h)` is the intersection of finitely many closed $`\mathbb{Q}`-subgroups
  through which $`h` factors.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, p. 31 (the aside after Definition 2.16),
  for the Mumford–Tate group of a rational Hodge structure, and §5, for that of a point of a
  Shimura datum.
* P. Deligne, _Hodge cycles on abelian varieties_ (notes by J. S. Milne), §3, pp. 24–25.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.DeligneTorus

variable {H L : _root_.CommHopfAlgCat.{0} ℚ}

/-- *The Mumford–Tate group* of a homomorphism $`h : S \to G_{\mathbb{R}}` from the Deligne torus to
the real extension of an affine group $`G` over $`\mathbb{Q}` with coordinate Hopf algebra
{lean}`H`, as the Hopf ideal of {lean}`H` cutting it out: the largest Hopf ideal of {lean}`H` whose
real extension is killed by {lean}`h`. Contravariantly, $`\operatorname{MT}(h)` is the smallest
closed $`\mathbb{Q}`-subgroup of $`G` through whose real extension {lean}`h` factors
({forward}`TauCeti.DeligneTorus.le_mumfordTateHopfIdeal_iff`). -/
noncomputable def mumfordTateHopfIdeal
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) : HopfIdeal ℚ H :=
  contractHopfIdeal (commonKernelHopfIdeal fun _ : Unit ↦ h)

/-- The Mumford–Tate ideal is the contraction to $`\mathbb{Q}` of the largest Hopf ideal killed by
{lean}`h`. -/
theorem mumfordTateHopfIdeal_def
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateHopfIdeal h = contractHopfIdeal (commonKernelHopfIdeal fun _ : Unit ↦ h) := by
  rw [mumfordTateHopfIdeal]

/-- *Minimality of the Mumford–Tate group.* A Hopf ideal {lean}`I` lies below the Mumford–Tate ideal
of {lean}`h` exactly when {lean}`h` kills its real extension: the closed $`\mathbb{Q}`-subgroup cut
out by {lean}`I` contains $`\operatorname{MT}(h)` exactly when {lean}`h` factors through its real
extension. -/
theorem le_mumfordTateHopfIdeal_iff
    {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S} {I : HopfIdeal ℚ H} :
    I ≤ mumfordTateHopfIdeal h ↔
      (baseChangeHopfIdeal (K := ℝ) I).toIdeal ≤ RingHom.ker h.hom.toAlgHom.toRingHom := by
  rw [mumfordTateHopfIdeal, le_contractHopfIdeal_commonKernelHopfIdeal_iff, forall_const]

/-- {lean}`h` kills the real extension of the Mumford–Tate ideal: {lean}`h` factors through the real
extension of $`\operatorname{MT}(h)`. -/
theorem baseChangeHopfIdeal_mumfordTateHopfIdeal_toIdeal_le_ker
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    (baseChangeHopfIdeal (K := ℝ) (mumfordTateHopfIdeal h)).toIdeal ≤
      RingHom.ker h.hom.toAlgHom.toRingHom :=
  le_mumfordTateHopfIdeal_iff.mp le_rfl

/-- *The factorization of {lean}`h` through its Mumford–Tate group*: the homomorphism
$`S \to \operatorname{MT}(h)_{\mathbb{R}}` whose composite with the inclusion
$`\operatorname{MT}(h)_{\mathbb{R}} \to G_{\mathbb{R}}` is {lean}`h`
({forward}`TauCeti.DeligneTorus.baseChangeMap_mkQuotient_comp_mumfordTateLift`). -/
noncomputable def mumfordTateLift (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    baseChange (K := ℝ) (quotient H (mumfordTateHopfIdeal h)) ⟶ _root_.CommHopfAlgCat.of ℝ S :=
  baseChangeLiftQuotient _ h (baseChangeHopfIdeal_mumfordTateHopfIdeal_toIdeal_le_ker h)

/-- Composing the factorization through $`\operatorname{MT}(h)_{\mathbb{R}}` with the inclusion into
$`G_{\mathbb{R}}` gives {lean}`h`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_mumfordTateLift
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    baseChangeMap (K := ℝ) (mkQuotient H (mumfordTateHopfIdeal h)) ≫ mumfordTateLift h = h :=
  baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient _ _ _

/-- The factorization through $`\operatorname{MT}(h)_{\mathbb{R}}` is the only morphism whose
composite with the inclusion $`\operatorname{MT}(h)_{\mathbb{R}} \to G_{\mathbb{R}}` is {lean}`h`.
-/
theorem mumfordTateLift_unique (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S)
    (g : baseChange (K := ℝ) (quotient H (mumfordTateHopfIdeal h)) ⟶ _root_.CommHopfAlgCat.of ℝ S)
    (hg : baseChangeMap (K := ℝ) (mkQuotient H (mumfordTateHopfIdeal h)) ≫ g = h) :
    g = mumfordTateLift h :=
  baseChangeLiftQuotient_unique _ _ _ g hg

/-- *Homomorphisms defined over $`\mathbb{Q}` through {lean}`h` land in the Mumford–Tate group.* Let
$`f : M \to G` be a homomorphism of affine groups over $`\mathbb{Q}` whose real extension factors
through {lean}`h`, as $`M_{\mathbb{R}} \to S \to G_{\mathbb{R}}`. Then {lean}`f` lands in
$`\operatorname{MT}(h)`: it kills the Mumford–Tate ideal. This applies for instance to a weight
cocharacter $`\mathbb{G}_m \to G` defined over $`\mathbb{Q}`. -/
theorem mumfordTateHopfIdeal_toIdeal_le_ker
    {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    {N : _root_.CommHopfAlgCat.{0} ℚ} (f : H ⟶ N)
    (g : _root_.CommHopfAlgCat.of ℝ S ⟶ baseChange (K := ℝ) N)
    (hfg : h ≫ g = baseChangeMap (K := ℝ) f) :
    (mumfordTateHopfIdeal h).toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom := by
  refine contractHopfIdeal_toIdeal_le_ker (algebraMap ℚ ℝ).injective _ f fun x hx ↦ ?_
  have hx := BialgHom.mem_ker_toAlgHom_toRingHom.mp (commonKernelHopfIdeal_toIdeal_le_ker _ () hx)
  rw [BialgHom.mem_ker_toAlgHom_toRingHom, ← hfg, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, hx, map_zero]

/-- *The Mumford–Tate group is trivial exactly when {lean}`h` is trivial*: the Mumford–Tate ideal is
the augmentation ideal, cutting out the trivial subgroup, exactly when {lean}`h` is the trivial
homomorphism $`x \mapsto \varepsilon(x) \cdot 1`. For a rational Hodge structure this says that
$`\operatorname{MT}(V)` is trivial exactly when $`V` is purely of type $`(0, 0)`. -/
theorem mumfordTateHopfIdeal_eq_augmentation_iff
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateHopfIdeal h = HopfIdeal.augmentation ℚ H ↔
      ∀ x, h.hom x = algebraMap ℝ S (Coalgebra.counit (R := ℝ) x) := by
  rw [mumfordTateHopfIdeal, contractHopfIdeal_eq_augmentation_iff,
    le_commonKernelHopfIdeal_iff, forall_const]
  refine ⟨fun hh ↦ AlgHom.apply_eq_counit_of_augmentation_le_ker h.hom.toAlgHom hh,
    fun hh x hx ↦ ?_⟩
  have hx0 : Coalgebra.counit (R := ℝ) x = 0 :=
    (HopfIdeal.mem_augmentation _ _).mp (HopfIdeal.mem_toIdeal.mp hx)
  rw [BialgHom.mem_ker_toAlgHom_toRingHom, hh, hx0, map_zero]

/-- *Invariance under isomorphisms.* Let $`e : H \cong L` be an isomorphism of coordinate Hopf
algebras, contravariantly an isomorphism $`G' \cong G` of affine groups over $`\mathbb{Q}`, and let
$`h : S \to G'_{\mathbb{R}}`. The Mumford–Tate group of the composite
$`S \to G'_{\mathbb{R}} \to G_{\mathbb{R}}` is the image of that of {lean}`h`: its ideal is the
pullback of the Mumford–Tate ideal of {lean}`h` along {lean}`e`. For $`G = \operatorname{GL}(V)` and
$`G' = \operatorname{GL}(V')`, this is the transport of $`\operatorname{MT}(V)` to
$`\operatorname{MT}(V')` by conjugation along a $`\mathbb{Q}`-linear isomorphism $`V \cong V'`
intertwining the Hodge structures. -/
theorem comapOfSurjective_mumfordTateHopfIdeal (e : H ≅ L)
    (h : baseChange (K := ℝ) L ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    (mumfordTateHopfIdeal h).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 =
      mumfordTateHopfIdeal (baseChangeMap (K := ℝ) e.hom ≫ h) := by
  rw [mumfordTateHopfIdeal, mumfordTateHopfIdeal, comapOfSurjective_contractHopfIdeal,
    comapOfSurjective_commonKernelHopfIdeal]

/-- *The Mumford–Tate groups of {lean}`h` and of its twist by an isomorphism are isomorphic.* For an
isomorphism $`e : H \cong L` of coordinate Hopf algebras, contravariantly an isomorphism
$`G' \cong G` of affine groups over $`\mathbb{Q}`, and $`h : S \to G'_{\mathbb{R}}`, the coordinate
isomorphism between the Mumford–Tate group of the composite
$`S \to G'_{\mathbb{R}} \to G_{\mathbb{R}}` and that of {lean}`h`, induced by {lean}`e`. -/
noncomputable def mumfordTateQuotientIsoOfIso (e : H ≅ L)
    (h : baseChange (K := ℝ) L ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    quotient H (mumfordTateHopfIdeal (baseChangeMap (K := ℝ) e.hom ≫ h)) ≅
      quotient L (mumfordTateHopfIdeal h) :=
  quotientIsoOfComapEq e _ (comapOfSurjective_mumfordTateHopfIdeal e h)

/-- The isomorphism of Mumford–Tate groups induced by {lean}`e` commutes with their embeddings into
the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_mumfordTateQuotientIsoOfIso_hom (e : H ≅ L)
    (h : baseChange (K := ℝ) L ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mkQuotient H (mumfordTateHopfIdeal (baseChangeMap (K := ℝ) e.hom ≫ h)) ≫
        (mumfordTateQuotientIsoOfIso e h).hom =
      e.hom ≫ mkQuotient L (mumfordTateHopfIdeal h) :=
  mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- The inverse of the isomorphism of Mumford–Tate groups induced by {lean}`e` commutes with their
embeddings into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_mumfordTateQuotientIsoOfIso_inv (e : H ≅ L)
    (h : baseChange (K := ℝ) L ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mkQuotient L (mumfordTateHopfIdeal h) ≫ (mumfordTateQuotientIsoOfIso e h).inv =
      e.inv ≫ mkQuotient H (mumfordTateHopfIdeal (baseChangeMap (K := ℝ) e.hom ≫ h)) :=
  mkQuotient_comp_quotientIsoOfComapEq_inv _ _ _

/-- *Finiteness of the Mumford–Tate group.* For a noetherian coordinate Hopf algebra {lean}`H`, for
instance $`H = O(\operatorname{GL}(V))`, the Mumford–Tate ideal of {lean}`h` is the supremum of
finitely many Hopf ideals whose real extensions {lean}`h` kills: $`\operatorname{MT}(h)` is the
intersection of finitely many closed $`\mathbb{Q}`-subgroups through whose real extensions {lean}`h`
factors. -/
theorem exists_finset_sup_eq_mumfordTateHopfIdeal [IsNoetherianRing H]
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    ∃ t : Finset (HopfIdeal ℚ H),
      (∀ I ∈ t, (baseChangeHopfIdeal (K := ℝ) I).toIdeal ≤
        RingHom.ker h.hom.toAlgHom.toRingHom) ∧
      t.sup id = mumfordTateHopfIdeal h := by
  obtain ⟨t, ht, hsup⟩ := exists_finset_sup_eq_contractHopfIdeal (K := ℝ)
    (commonKernelHopfIdeal fun _ : Unit ↦ h)
  exact ⟨t, fun I hI ↦ (le_commonKernelHopfIdeal_iff _ _).mp (ht I hI) (), hsup⟩

end TauCeti.DeligneTorus
