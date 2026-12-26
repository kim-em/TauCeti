/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.RepresentationTheory.Coinduced.Spherical
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth induction and Frobenius reciprocity

Let $`G` be a topological group, $`H` a subgroup of $`G` and $`\sigma` a smooth representation of
$`H` over a ring $`A`. The _smooth induction_ $`\operatorname{Ind}_H^G \sigma` is the smooth part of
Mathlib's algebraic coinduction {name}`Representation.coind` of $`\sigma` along
{name}`Subgroup.subtype`: the functions $`f : G \to V` with $`f(h \cdot g) = \sigma(h, f(g))` for
$`h \in H` that are right invariant under some open subgroup of $`G`, with $`G` acting by right
translation, $`(g' \cdot f)(g) = f(g \cdot g')`. No modulus character enters; this is unnormalized
induction.

Over a commutative ring, smooth induction satisfies *Frobenius reciprocity*: for a smooth
representation $`\pi` of $`G`, an $`H`-map $`f : \pi|_H \to \sigma` corresponds to the $`G`-map
$`\pi \to \operatorname{Ind}_H^G \sigma` sending $`v` to $`g \mapsto f(\pi(g, v))`, and conversely a
$`G`-map into $`\operatorname{Ind}_H^G \sigma` corresponds to its composite with evaluation at $`1`,
naturally in $`\pi` and $`\sigma`. This is Mathlib's reciprocity between restriction and coinduction
in {name}`Rep`, followed by corestriction to the smooth vectors, through which every map from a
smooth representation factors.

Evaluation at $`1` is an $`H`-map $`\operatorname{Ind}_H^G \sigma \to \sigma`. It vanishes on no
nonzero $`G`-subrepresentation of $`\operatorname{Ind}_H^G \sigma`, since $`(g \cdot f) 1 = f g`.
When $`G` has a basis of open subgroups at $`1` (a nonarchimedean group, such as a locally profinite
group), it is surjective: a vector $`v` of $`\sigma` fixed by $`H \cap K` for an open subgroup $`K`
of $`G` is the value at $`1` of the function supported on $`H \cdot K` with value $`\sigma h v` on
$`h \cdot K`.

## Main definitions

* {forward}`TauCeti.SmoothRep.indFunctor` $`A` $`H`: smooth induction a functor from
  $`\operatorname{SmoothRep}(A, H)` to $`\operatorname{SmoothRep}(A, G)`, the smooth part of
  coinduction along the inclusion of $`H`. It is additive, and $`A`-linear for commutative $`A`
  ({forward}`TauCeti.SmoothRep.linear_indFunctor`).
* {forward}`TauCeti.SmoothRep.resIndHomEquiv` applied to π and σ: Frobenius reciprocity
  $`\operatorname{Hom}_H(\pi|_H, \sigma) \simeq \operatorname{Hom}_G(\pi, \operatorname{Ind}_H^G \sigma)`.
* {forward}`TauCeti.SmoothRep.indEvalOne` applied to H and σ: evaluation at $`1`, the $`H`-map
  $`\operatorname{Ind}_H^G \sigma \to \sigma`.
* {forward}`TauCeti.SmoothRep.resIndAdjunction` $`A` $`H`: Frobenius reciprocity as the adjunction
  $`\operatorname{Res}_H^G \dashv \operatorname{Ind}_H^G`, whose counit is evaluation at $`1`
  ({forward}`TauCeti.SmoothRep.resIndAdjunction_counit_app_hom`).

## Main results

* {forward}`TauCeti.SmoothRep.resIndHomEquiv_apply_hom_hom_apply_val_val` and
  {forward}`TauCeti.SmoothRep.resIndHomEquiv_symm_apply`: the two directions of Frobenius
  reciprocity, $`f \mapsto (v \mapsto (g \mapsto f(\pi(g, v))))` and composition with evaluation at
  $`1`.
* {forward}`TauCeti.SmoothRep.hom_hom_apply_val_val_eq_hom_hom_ρ_apply_val_val_one`: a morphism to
  $`\operatorname{Ind}_H^G \sigma` is determined by its values at $`1`.
* {forward}`TauCeti.SmoothRep.resIndHomEquiv_symm_comp` and
  {forward}`TauCeti.SmoothRep.resIndHomEquiv_comp`: naturality of Frobenius reciprocity in $`\pi`
  and in $`\sigma`.
* {forward}`TauCeti.SmoothRep.eq_bot_of_forall_mem_indEvalOne_eq_zero`: evaluation at $`1` vanishes
  on no nonzero subrepresentation of $`\operatorname{Ind}_H^G \sigma`.
* {forward}`Representation.exists_mem_smoothVectors_coind_val_one_eq` and
  {forward}`TauCeti.SmoothRep.indEvalOne_surjective`: for a nonarchimedean group, evaluation at $`1`
  is surjective.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4, Theorem 2.4.1.
* C. Bushnell and G. Henniart, _The local Langlands conjecture for GL(2)_, §2.4.
-/

public section

open CategoryTheory

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G} (σ : Representation A H V)

section Surjective

variable [TopologicalSpace G] [NonarchimedeanGroup G]

/-- *Evaluation at $`1` on smooth coinduction is surjective onto the smooth vectors.* If {lean}`G`
is nonarchimedean and the stabilizer of {lean}`v` in {lean}`H` is open, then {lean}`v` is the value
at $`1` of a smooth vector of the coinduction from {lean}`H`: the function supported on
$`H \cdot K`, with value $`\sigma h v` on $`h \cdot K`, for an open subgroup $`K` of {lean}`G` with
$`H \cap K` fixing {lean}`v`. -/
theorem exists_mem_smoothVectors_coind_val_one_eq {v : V}
    (hv : IsOpen (σ.stabilizer v : Set H)) :
    ∃ f ∈ (σ.coind H.subtype).smoothVectors, f.val 1 = v := by
  -- An open subgroup `K` of `G` with `H ∩ K` in the stabilizer of `v`.
  obtain ⟨U, hU, hUv⟩ := isOpen_induced_iff.1 hv
  have hU1 : (1 : G) ∈ U := by
    have : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := by rw [hUv]; exact (σ.stabilizer v).one_mem
    simpa using this
  obtain ⟨K, hKU⟩ := NonarchimedeanGroup.is_nonarchimedean U (hU.mem_nhds hU1)
  have hK : ∀ h : H, (h : G) ∈ K → σ h v = v := fun h hh ↦ by
    have : h ∈ (Subtype.val ⁻¹' U : Set H) := hKU hh
    rw [hUv] at this
    exact this
  obtain ⟨f, hf, h1⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hK
  exact ⟨f, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hf⟩, h1⟩

end Surjective

end Representation

namespace TauCeti.SmoothRep

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

section Induction

variable (A : Type u) [Ring A] (H : Subgroup G)

/-- *Smooth induction* $`\operatorname{Ind}_H^G`, the functor {lean}`SmoothRep A H ⥤ SmoothRep A G`
taking a smooth representation $`\sigma` of {lean}`H` to the smooth part of its coinduction to
{lean}`G`: the left {lean}`H`-covariant functions $`G \to \sigma` with open stabilizer under right
translation. On morphisms it is postcomposition. -/
-- An abbreviation, so that the object reduces to the smooth vectors of coinduction.
noncomputable abbrev indFunctor : SmoothRep.{max v w} A H ⥤ SmoothRep.{max v w} A G where
  obj X := SmoothRep.of (V := (X.obj.ρ.coind H.subtype).smoothVectors.toSubmodule)
    (X.obj.ρ.coind H.subtype).smoothVectors.toRepresentation
  map f := ObjectProperty.homMk <| Rep.ofHom <|
    (Representation.coindMap H.subtype f.hom.hom).restrictSmoothVectors
  map_id X := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    ext
    simp
  map_comp f g := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    ext
    simp

variable {A H}

-- The evaluation lemmas below are not `@[simp]`: `simp` first normalizes the functor objects in
-- the types of their left-hand sides, after which they no longer match.

/-- Smooth induction acts on morphisms by postcomposition. -/
theorem indFunctor_map_hom_hom_apply_val_val {X Y : SmoothRep.{max v w} A H} (f : X ⟶ Y)
    (x : ((indFunctor A H).obj X).obj) (g : G) :
    (((indFunctor A H).map f).hom.hom x).val.val g = f.hom.hom (x.val.val g) := by
  simp

/-- The group acts on smooth induction by right translation. -/
theorem indFunctor_obj_ρ_apply_val_val (X : SmoothRep.{max v w} A H) (g : G)
    (f : ((indFunctor A H).obj X).obj) (x : G) :
    ((((indFunctor A H).obj X).obj.ρ g) f).val.val x = f.val.val (x * g) := (rfl)

/-- A morphism {lean}`φ` to a smooth induction is determined by its values at $`1`: the value of
{lean}`φ x` at {lean}`g` is the value of $`\varphi(\pi(g, x))` at $`1`. -/
theorem hom_hom_apply_val_val_eq_hom_hom_ρ_apply_val_val_one {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (φ : X ⟶ (indFunctor A H).obj Y) (x : X.obj) (g : G) :
    (φ.hom.hom x).val.val g = (φ.hom.hom (X.obj.ρ g x)).val.val 1 := by
  rw [Rep.hom_comm_apply, indFunctor_obj_ρ_apply_val_val, one_mul]

/-- Two vectors of $`\operatorname{Ind}_H^G \sigma` are equal if they are equal as functions on
{lean}`G`. -/
@[ext]
theorem indFunctor_obj_ext {X : SmoothRep.{max v w} A H} {f f' : ((indFunctor A H).obj X).obj}
    (h : ∀ g, f.val.val g = f'.val.val g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

variable (A H)

/-- Smooth induction preserves addition of morphisms. -/
instance additive_indFunctor : (indFunctor.{u, v, w} A H).Additive where
  map_add {_ _ f k} := by
    have h : (f + k).hom = f.hom + k.hom := (ι A H).map_add
    apply (ι A G).map_injective
    rw [(ι A G).map_add (f := (indFunctor A H).map f) (g := (indFunctor A H).map k)]
    apply Rep.hom_ext
    ext x
    refine indFunctor_obj_ext fun g ↦ ?_
    simp [h, Rep.add_hom]

variable {A} in
/-- *Evaluation at $`1`*, the {lean}`H`-map $`\operatorname{Ind}_H^G \sigma \to \sigma`. Over a
commutative ring it corresponds to the identity of $`\operatorname{Ind}_H^G \sigma` under Frobenius
reciprocity ({forward}`resIndHomEquiv_symm_apply`). -/
noncomputable def indEvalOne (Y : SmoothRep.{max v w} A H) :
    Rep.res H.subtype ((indFunctor A H).obj Y).obj ⟶ Y.obj :=
  Rep.ofHom ⟨LinearMap.proj 1 ∘ₗ (Y.obj.ρ.coindV H.subtype).subtype ∘ₗ
      (Y.obj.ρ.coind H.subtype).smoothVectors.toSubmodule.subtype, fun h ↦ by
    ext f
    simpa using f.val.property h 1⟩

variable {A H}

/-- Evaluation at $`1` sends {lean}`f` to $`f(1)`. -/
theorem indEvalOne_hom_apply (Y : SmoothRep.{max v w} A H)
    (f : ((indFunctor A H).obj Y).obj) : (indEvalOne H Y).hom f = f.val.val 1 :=
  (rfl)

/-- *Evaluation at $`1` is nonzero on every nonzero subrepresentation of
$`\operatorname{Ind}_H^G \sigma`.* -/
theorem eq_bot_of_forall_mem_indEvalOne_eq_zero (Y : SmoothRep.{max v w} A H)
    (P : Subrepresentation ((indFunctor A H).obj Y).obj.ρ)
    (hP : ∀ f ∈ P, (indEvalOne H Y).hom f = 0) : P = ⊥ := by
  ext f
  refine ⟨fun hf ↦ Subrepresentation.mem_bot.2 ?_,
    fun hf ↦ (Subrepresentation.mem_bot.1 hf) ▸ P.toSubmodule.zero_mem⟩
  ext g
  -- The value of `f` at `g` is the value at `1` of its translate `g • f`, which lies in `P`.
  have h := hP _ (P.apply_mem_toSubmodule g hf)
  rw [indEvalOne_hom_apply, indFunctor_obj_ρ_apply_val_val, one_mul] at h
  simpa using h

/-- *Evaluation at $`1` on $`\operatorname{Ind}_H^G \sigma` is surjective* when {lean}`G` is
nonarchimedean. -/
theorem indEvalOne_surjective [NonarchimedeanGroup G] (Y : SmoothRep.{max v w} A H) :
    Function.Surjective (indEvalOne H Y).hom := fun v ↦ by
  obtain ⟨f, hf, hf1⟩ := Y.obj.ρ.exists_mem_smoothVectors_coind_val_one_eq
    (Representation.IsSmooth.isOpen_stabilizer v)
  exact ⟨⟨f, hf⟩, (indEvalOne_hom_apply Y _).trans hf1⟩

end Induction

section Frobenius

variable (A : Type u) [CommRing A] (H : Subgroup G)

/-- Smooth induction is linear over a commutative coefficient ring. -/
instance linear_indFunctor : (indFunctor.{u, v, w} A H).Linear A where
  map_smul f r := by
    have h : (r • f).hom = r • f.hom := (ι A H).map_smul r f
    apply (ι A G).map_injective
    rw [(ι A G).map_smul r ((indFunctor A H).map f)]
    apply Rep.hom_ext
    ext x
    refine indFunctor_obj_ext fun g ↦ ?_
    simp [h, Rep.smul_hom]

variable {A H}

/-- *Frobenius reciprocity for smooth induction.* For a smooth representation $`\pi` of {lean}`G`
and a smooth representation $`\sigma` of {lean}`H`, an {lean}`H`-map $`f : \pi|_H \to \sigma`
corresponds to the {lean}`G`-map $`v \mapsto (g \mapsto f(\pi(g, v)))` into
$`\operatorname{Ind}_H^G \sigma`; conversely a {lean}`G`-map $`F` into
$`\operatorname{Ind}_H^G \sigma` corresponds to $`v \mapsto F v 1`. It is the
restriction–coinduction reciprocity {name}`Rep.resCoindHomEquiv`, followed by the adjunction
{name}`smoothPartAdjunction` between the inclusion of smooth representations and the smooth part. -/
noncomputable def resIndHomEquiv (X : SmoothRep.{max v w} A G) (Y : SmoothRep.{max v w} A H) :
    (Rep.res H.subtype X.obj ⟶ Y.obj) ≃ (X ⟶ (indFunctor A H).obj Y) :=
  (Rep.resCoindHomEquiv.{w} H.subtype X.obj Y.obj).toEquiv.trans
    ((smoothPartAdjunction A G).homEquiv X (Rep.coind H.subtype Y.obj))

/-- Frobenius reciprocity sends an {lean}`H`-map $`f : \pi|_H \to \sigma` to
$`v \mapsto (g \mapsto f(\pi(g, v)))`.
-/
theorem resIndHomEquiv_apply_hom_hom_apply_val_val {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (f : Rep.res H.subtype X.obj ⟶ Y.obj) (x : X.obj) (g : G) :
    ((resIndHomEquiv X Y f).hom.hom x).val.val g = f.hom (X.obj.ρ g x) := by
  rw [resIndHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
  simp [Rep.resCoindHomEquiv_apply.{w}, Rep.resCoindToHom_hom_apply_coe.{u, v, v, w}]

/-- Inverse Frobenius reciprocity evaluates at $`1`: a {lean}`G`-map
$`F : \pi \to \operatorname{Ind}_H^G \sigma` corresponds to the {lean}`H`-map $`v \mapsto F v 1`. -/
theorem resIndHomEquiv_symm_apply_hom_apply {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (F : X ⟶ (indFunctor A H).obj Y) (x : X.obj) :
    ((resIndHomEquiv X Y).symm F).hom x = (F.hom.hom x).val.val 1 := by
  rw [resIndHomEquiv, Equiv.symm_trans_apply, Adjunction.homEquiv_counit]
  simp

/-- Frobenius reciprocity is natural in the representation $`\pi` of {lean}`G`. -/
theorem resIndHomEquiv_symm_comp {X' X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A H}
    (f : X' ⟶ X) (F : X ⟶ (indFunctor A H).obj Y) :
    (resIndHomEquiv X' Y).symm (f ≫ F) =
      Rep.resMap H.subtype f.hom ≫ (resIndHomEquiv X Y).symm F := by
  rw [resIndHomEquiv, resIndHomEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_left_symm]
  exact (Rep.resCoindAdjunction.{w} A H.subtype).homEquiv_naturality_left_symm _ _

/-- Frobenius reciprocity is natural in the representation $`\sigma` of {lean}`H`. -/
theorem resIndHomEquiv_comp {X : SmoothRep.{max v w} A G} {Y Y' : SmoothRep.{max v w} A H}
    (f : Rep.res H.subtype X.obj ⟶ Y.obj) (g : Y ⟶ Y') :
    resIndHomEquiv X Y' (f ≫ g.hom) = resIndHomEquiv X Y f ≫ (indFunctor A H).map g := by
  simp only [resIndHomEquiv, Equiv.trans_apply]
  refine (congrArg _ ((Rep.resCoindAdjunction.{w} A H.subtype).homEquiv_naturality_right
    f g.hom)).trans <| ((smoothPartAdjunction A G).homEquiv_naturality_right _ _).trans ?_
  -- The smooth part of postcomposition with `g` is smooth induction of `g`.
  congr 1
  apply ObjectProperty.hom_ext
  ext
  simp

/-- Inverse Frobenius reciprocity is composition with evaluation at $`1`. -/
theorem resIndHomEquiv_symm_apply {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A H}
    (F : X ⟶ (indFunctor A H).obj Y) :
    (resIndHomEquiv X Y).symm F = Rep.resMap H.subtype F.hom ≫ indEvalOne H Y := by
  ext x
  exact resIndHomEquiv_symm_apply_hom_apply F x

variable (A H) in
/-- *Frobenius reciprocity for smooth induction*, as an adjunction: restriction from {lean}`G` to
{lean}`H` is left adjoint to smooth induction $`\operatorname{Ind}_H^G` :
{lean}`SmoothRep A H ⥤ SmoothRep A G`. Its bijection on morphisms is {name}`resIndHomEquiv`
({forward}`resIndAdjunction_homEquiv_apply`). -/
noncomputable def resIndAdjunction :
    resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⊣ indFunctor.{u, v, w} A H :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y := (ObjectProperty.fullyFaithfulι _).homEquiv.trans (resIndHomEquiv X Y)
      homEquiv_naturality_left_symm f g := ObjectProperty.hom_ext _ (resIndHomEquiv_symm_comp f g)
      homEquiv_naturality_right f g := resIndHomEquiv_comp f.hom g }

/-- The bijection on morphisms of {name}`resIndAdjunction` is {name}`resIndHomEquiv`. -/
@[simp]
theorem resIndAdjunction_homEquiv_apply {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H}
    (f : (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X ⟶ Y) :
    (resIndAdjunction A H).homEquiv X Y f = resIndHomEquiv X Y f.hom := by
  simp only [resIndAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (Equiv.trans_apply _ _ f).trans (congrArg _
    (((ObjectProperty.fullyFaithfulι _).homEquiv_apply f).trans (ObjectProperty.ι_map _)))

/-- The inverse bijection on morphisms of {name}`resIndAdjunction` is the inverse of
{name}`resIndHomEquiv`. -/
@[simp]
theorem resIndAdjunction_homEquiv_symm_apply_hom {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (F : X ⟶ (indFunctor A H).obj Y) :
    (((resIndAdjunction A H).homEquiv X Y).symm F).hom = (resIndHomEquiv X Y).symm F := by
  apply (resIndHomEquiv X Y).injective
  rw [← resIndAdjunction_homEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The counit of {name}`resIndAdjunction` is evaluation at $`1`. -/
@[simp]
theorem resIndAdjunction_counit_app_hom (Y : SmoothRep.{max v w} A H) :
    ((resIndAdjunction A H).counit.app Y).hom = indEvalOne H Y := by
  rw [← Adjunction.homEquiv_symm_id]
  ext x
  exact resIndHomEquiv_symm_apply_hom_apply (𝟙 _) x

/-- The counit of {name}`resIndAdjunction` sends {lean}`f` to $`f(1)`. -/
theorem resIndAdjunction_counit_app_hom_hom_apply (Y : SmoothRep.{max v w} A H)
    (f : ((indFunctor A H).obj Y).obj) :
    ((resIndAdjunction A H).counit.app Y).hom.hom f = f.val.val 1 := by
  rw [resIndAdjunction_counit_app_hom]
  exact indEvalOne_hom_apply Y f

end Frobenius

end TauCeti.SmoothRep
