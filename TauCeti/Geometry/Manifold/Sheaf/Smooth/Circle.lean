/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaf of smooth circle-valued functions and the exponential sequence

Let $`M` be a smooth manifold. Mathlib's {name}`smoothSheafCommGroup` makes the smooth functions
from the open sets of $`M` to the unit circle $`\operatorname{Circle} \subseteq \mathbb{C}`, under
pointwise multiplication, a sheaf of multiplicative abelian groups. Read additively, through
Mathlib's equivalence {name}`commGroupAddCommGroupEquivalence` of multiplicative and additive
abelian groups, it is the sheaf of abelian groups {forward}`TauCeti.smoothSheafCircle` applied to
$`IM` and $`M`, whose sections over $`U` are
$`\operatorname{Additive} C^\infty(U, \operatorname{Circle})`. The transition functions
$`g_{ij} : U_i \cap U_j \to \operatorname{Circle}` of a principal circle bundle are sections of this
sheaf.

*The comparison.* For $`p > 0`, the map {forward_lean}`AddCircle.toCircle : AddCircle p → Circle`,
$`[t] \mapsto \exp(2\pi i t / p)`, is a group isomorphism from addition to multiplication and a
diffeomorphism ({name}`AddCircle.diffeomorphCircle`). Composing with it identifies the smooth
functions with values in $`\operatorname{AddCircle}(p)` with those with values in {name}`Circle`,
compatibly with the group structures and with restriction. This gives an isomorphism of sheaves of
abelian groups

$`C^\infty(-, \operatorname{AddCircle}(p)) \cong C^\infty(-, \operatorname{Circle})`

({forward}`TauCeti.smoothSheafAddCommGroup.addCircleIsoCircle`), sending a section $`f` to
$`x \mapsto \operatorname{toCircle}(f(x))`
({forward}`TauCeti.smoothSheafAddCommGroup.addCircleIsoCircle_hom_app_apply`).

*The exponential sequence.* Transported along this isomorphism, the smooth exponential sequence
of {module}`TauCeti.Geometry.Manifold.Sheaf.Smooth.Exponential` becomes

$`0 \to \mathbb{Z}_M \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle}) \to 0`,

with first map $`n \mapsto n \cdot p` and second map $`f \mapsto \exp(2\pi i f / p)`
({forward}`TauCeti.smoothSheafAddCommGroup.circleExp`,
{forward}`TauCeti.smoothSheafAddCommGroup.circleExp_app_apply`); for $`p = 1` it is
$`f \mapsto \exp(2\pi i f)`. It is a short exact sequence of sheaves of abelian groups
({forward}`TauCeti.smoothSheafAddCommGroup.circleExponentialShortComplex_shortExact`). On a
Hausdorff, $`\sigma`-compact, finite-dimensional manifold its connecting maps
$`H^n(M; C^\infty(-, \operatorname{Circle})) \to H^{n+1}(M; \mathbb{Z}_M)` are surjective in every
degree and bijective for $`n \ge 1`
({forward}`TauCeti.smoothSheafAddCommGroup.δ_circleExponentialShortComplex_surjective`,
{forward}`TauCeti.smoothSheafAddCommGroup.circleExponentialδAddEquiv`). For $`n = 1` this is the map
through which the first Chern class of a principal circle bundle is read off the class of its
circle-valued transition functions.

## Main definitions

* {forward}`TauCeti.smoothSheafCircle` applied to $`IM` and $`M`: the sheaf of smooth
  {name}`Circle`-valued functions on $`M`, as a sheaf of abelian groups.
* {forward}`TauCeti.smoothSheafAddCommGroup.addCircleIsoCircle`: the isomorphism
  $`C^\infty(-, \operatorname{AddCircle}(p)) \cong C^\infty(-, \operatorname{Circle})` induced by
  {name}`AddCircle.toCircle`.
* {forward}`TauCeti.smoothSheafAddCommGroup.circleExp`: the morphism
  $`C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle})`,
  $`f \mapsto \exp(2\pi i f / p)`.
* {forward}`TauCeti.smoothSheafAddCommGroup.circleExponentialShortComplex`: the exponential sequence
  $`\mathbb{Z}_M \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle})`.
* {forward}`TauCeti.smoothSheafAddCommGroup.circleExponentialδAddEquiv`: for $`n \ge 1`, the
  connecting isomorphism
  $`H^n(M; C^\infty(-, \operatorname{Circle})) \simeq_{+} H^{n+1}(M; \mathbb{Z}_M)`.

## Main results

* {forward}`TauCeti.smoothSheafAddCommGroup.circleExponentialShortComplex_shortExact`: the
  exponential sequence with values in {name}`Circle` is short exact.
* {forward}`TauCeti.smoothSheafAddCommGroup.circleExp_hom_comp_smoothSheafCommGroupHom`: the
  exponential map commutes with pullback of functions along a smooth map.
* {forward}`TauCeti.smoothSheafAddCommGroup.δ_circleExponentialShortComplex_surjective`,
  {forward}`TauCeti.smoothSheafAddCommGroup.δ_circleExponentialShortComplex_bijective`: its
  connecting maps are surjective in every degree and bijective in positive degrees.

## References

* Liviu I. Nicolaescu, _Lectures on the Geometry of Manifolds_, third edition, World Scientific,
  2021, Remark 8.2.2 (the smooth exponential sequence).
* Raoul Bott, Loring W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in
  Mathematics 82, Springer, 1982, §6 (the first Chern class through the exponential sequence).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold Real

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) (M : Type) [TopologicalSpace M]
  [ChartedSpace HM M]

/-- *The sheaf of smooth circle-valued functions* on {lean}`M`, as a sheaf of abelian groups:
Mathlib's sheaf {name}`smoothSheafCommGroup` of smooth {name}`Circle`-valued functions under
pointwise multiplication, read additively through {name}`commGroupAddCommGroupEquivalence`. Its
sections over $`U` are $`\operatorname{Additive} C^\infty(U, \operatorname{Circle})`. -/
abbrev smoothSheafCircle : TopCat.Sheaf AddCommGrpCat (TopCat.of M) :=
  (sheafCompose _ commGroupAddCommGroupEquivalence.functor).obj
    (smoothSheafCommGroup IM (𝓡 1) M Circle)

namespace smoothSheafAddCommGroup

variable (p : ℝ) [Fact (0 < p)]

/-- Composition with {lean}`AddCircle.toCircle : AddCircle p → Circle`,
$`[t] \mapsto \exp(2\pi i t / p)`, as an isomorphism from the smooth {lean}`AddCircle p`-valued
functions on {lean}`U` to the smooth {name}`Circle`-valued functions on {lean}`U`, read additively.
Its inverse composes with the inverse diffeomorphism. -/
def toCircleAddEquiv (U : Opens (TopCat.of M)) :
    C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯ ≃+ Additive C^∞⟮IM, U; 𝓡 1, Circle⟯ where
  toFun f := Additive.ofMul ⟨AddCircle.diffeomorphCircle p ∞ ∘ f,
    (AddCircle.diffeomorphCircle p ∞).contMDiff.comp f.contMDiff⟩
  invFun g := ⟨(AddCircle.diffeomorphCircle p ∞).symm ∘ g.toMul,
    (AddCircle.diffeomorphCircle p ∞).symm.contMDiff.comp g.toMul.contMDiff⟩
  left_inv f := ContMDiffMap.ext fun x ↦ (AddCircle.diffeomorphCircle p ∞).symm_apply_apply (f x)
  right_inv g := congrArg Additive.ofMul <| ContMDiffMap.ext fun x ↦
    (AddCircle.diffeomorphCircle p ∞).apply_symm_apply (g.toMul x)
  map_add' f g := Additive.toMul.injective <| ContMDiffMap.ext fun x ↦ by
    -- `Additive.toMul` undoes `Additive.ofMul` and smooth maps multiply pointwise.
    change AddCircle.diffeomorphCircle p ∞ ((f + g) x) =
      AddCircle.diffeomorphCircle p ∞ (f x) * AddCircle.diffeomorphCircle p ∞ (g x)
    rw [AddCircle.coe_diffeomorphCircle, ContMDiffMap.coe_add, Pi.add_apply,
      AddCircle.toCircle_add]

variable {IM M p}

/-- {name}`toCircleAddEquiv` composes with {name}`AddCircle.toCircle`, pointwise. -/
@[simp]
theorem toCircleAddEquiv_apply {U : Opens (TopCat.of M)} (f : C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯)
    (x : U) :
    @DFunLike.coe (no_index C^∞⟮IM, U; 𝓡 1, Circle⟯) (no_index ↥U) (fun _ ↦ Circle) _
        (no_index (toCircleAddEquiv IM M p U f).toMul) x = AddCircle.toCircle (f x) :=
  congrFun (AddCircle.coe_diffeomorphCircle p ∞) (f x)

/-- The inverse of {name}`toCircleAddEquiv` is characterized by
$`\operatorname{toCircle}(f(x)) = g(x)`. -/
@[simp]
theorem toCircle_toCircleAddEquiv_symm_apply {U : Opens (TopCat.of M)}
    (g : Additive C^∞⟮IM, U; 𝓡 1, Circle⟯) (x : U) :
    AddCircle.toCircle
        (@DFunLike.coe (no_index C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯) (no_index ↥U)
          (fun _ ↦ AddCircle p) _ (no_index ((toCircleAddEquiv IM M p U).symm g)) x) =
      g.toMul x := by
  rw [← toCircleAddEquiv_apply, AddEquiv.apply_symm_apply]

variable (IM M p)

/-- *The comparison of the additive and multiplicative circle sheaves.* Composition with
{lean}`AddCircle.toCircle : AddCircle p → Circle`, $`[t] \mapsto \exp(2\pi i t / p)`, an isomorphism
of groups and a diffeomorphism, is an isomorphism of sheaves of abelian groups from the smooth
{lean}`AddCircle p`-valued functions to the smooth {name}`Circle`-valued functions. -/
def addCircleIsoCircle :
    smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p) ≅ smoothSheafCircle IM M :=
  -- Naturality holds by `rfl`: both sheaves restrict a section by precomposing it with the
  -- inclusion of open sets, and `toCircleAddEquiv` postcomposes with `AddCircle.toCircle`.
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦ (toCircleAddEquiv IM M p U.unop).toAddCommGrpIso) fun _ ↦ rfl

variable {IM M p}

/-- The comparison {name}`addCircleIsoCircle` composes a section with {name}`AddCircle.toCircle`,
pointwise. -/
@[simp]
theorem addCircleIsoCircle_hom_app_apply {U : Opens (TopCat.of M)}
    (f : C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯) (x : U) :
    @DFunLike.coe (no_index C^∞⟮IM, U; 𝓡 1, Circle⟯) (no_index ↥U) (fun _ ↦ Circle) _
        (no_index ((@Additive.toMul C^∞⟮IM, U; 𝓡 1, Circle⟯)
          ((addCircleIsoCircle IM M p).hom.hom.app (op U) f))) x =
      AddCircle.toCircle (f x) :=
  toCircleAddEquiv_apply f x

/-- The inverse of {name}`addCircleIsoCircle` lifts a smooth {name}`Circle`-valued section {lean}`g`
to the section $`f` of $`C^\infty(-, \operatorname{AddCircle}(p))` with
$`\operatorname{toCircle}(f(x)) = g(x)`. -/
@[simp]
theorem toCircle_addCircleIsoCircle_inv_app_apply {U : Opens (TopCat.of M)}
    (g : Additive C^∞⟮IM, U; 𝓡 1, Circle⟯) (x : U) :
    AddCircle.toCircle
        (@DFunLike.coe (no_index C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯) (no_index ↥U)
          (fun _ ↦ AddCircle p) _ (no_index ((addCircleIsoCircle IM M p).inv.hom.app (op U) g))
          x) =
      g.toMul x :=
  toCircle_toCircleAddEquiv_symm_apply g x

/-! ### The exponential sequence with values in the circle -/

variable (IM M p)

/-- *The exponential map with values in the circle*, the morphism
$`C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle})` of sheaves of abelian groups
sending a smooth real function $`f` to $`\exp(2\pi i f / p)`. It is the quotient map
$`C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{AddCircle}(p))` followed by the comparison
{name}`addCircleIsoCircle`. -/
def circleExp : smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ ⟶ smoothSheafCircle IM M :=
  coeAddCircle IM M p ≫ (addCircleIsoCircle IM M p).hom

/-- {name}`circleExp` is the quotient map
$`C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{AddCircle}(p))` followed by the comparison
{name}`addCircleIsoCircle`. -/
@[reassoc (attr := simp)]
theorem coeAddCircle_comp_addCircleIsoCircle_hom :
    coeAddCircle IM M p ≫ (addCircleIsoCircle IM M p).hom = circleExp IM M p :=
  (rfl)

variable {IM M p}

/-- The morphism {name}`circleExp` sends a smooth real function {lean}`f` to $`\exp(2\pi i f / p)`,
pointwise. -/
@[simp]
theorem circleExp_app_apply {U : Opens (TopCat.of M)} (f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯) (x : U) :
    @DFunLike.coe (no_index C^∞⟮IM, U; 𝓡 1, Circle⟯) (no_index ↥U) (fun _ ↦ Circle) _
        (no_index ((@Additive.toMul C^∞⟮IM, U; 𝓡 1, Circle⟯)
          ((circleExp IM M p).hom.app (op U) f))) x =
      Circle.exp (2 * π / p * f x) := by
  rw [← coeAddCircle_comp_addCircleIsoCircle_hom, ← AddCircle.toCircle_apply_mk,
    ← coeAddCircle_app_apply f x]
  -- The component of a composite of sheaf morphisms at `U` is the composite of the components,
  -- and a composite in `AddCommGrpCat` applies its factors in turn, both by definition.
  exact addCircleIsoCircle_hom_app_apply _ x

variable (IM M p)

/-- The composite $`\mathbb{Z}_M \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle})`
vanishes: $`\exp(2\pi i n) = 1` for an integer $`n`. -/
theorem ofLocallyConstant_comp_circleExp : ofLocallyConstant IM M p ≫ circleExp IM M p = 0 := by
  rw [← coeAddCircle_comp_addCircleIsoCircle_hom, ← Category.assoc,
    ofLocallyConstant_comp_coeAddCircle, Limits.zero_comp]

/-- *The smooth exponential sequence with values in the circle*
$`\mathbb{Z}_M \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle})` of sheaves of
abelian groups on {lean}`M`, with first map $`n \mapsto n \cdot p` and second map
$`f \mapsto \exp(2\pi i f / p)`. -/
@[expose, simps]
def circleExponentialShortComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of M)) :=
  ShortComplex.mk (ofLocallyConstant IM M p) (circleExp IM M p)
    (ofLocallyConstant_comp_circleExp IM M p)

/-- The exponential sequences with values in {lean}`AddCircle p` and in {name}`Circle` are
isomorphic, by the identity on $`\mathbb{Z}_M` and $`C^{\infty}(-, \mathbb{R})` and by
{name}`addCircleIsoCircle` on the third term. -/
@[expose, simps! hom_τ₁ hom_τ₂ hom_τ₃ inv_τ₁ inv_τ₂ inv_τ₃]
def exponentialShortComplexIsoCircle :
    exponentialShortComplex IM M p ≅ circleExponentialShortComplex IM M p :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (addCircleIsoCircle IM M p)
    (by cat_disch) (by cat_disch)

/-- *The smooth exponential sequence with values in the circle is short exact*:
$`0 \to \mathbb{Z}_M \to C^\infty(-, \mathbb{R}) \to C^\infty(-, \operatorname{Circle}) \to 0` is a
short exact sequence of sheaves of abelian groups on {lean}`M`. -/
theorem circleExponentialShortComplex_shortExact :
    (circleExponentialShortComplex IM M p).ShortExact :=
  ShortComplex.shortExact_of_iso (exponentialShortComplexIsoCircle IM M p)
    (exponentialShortComplex_shortExact IM M p)

section Pullback

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

variable {IM M p} in
/-- *$`f \mapsto \exp(2\pi i f / p)` commutes with pullback.* For a smooth map $`f : N \to M`,
applying {name}`circleExp` and then pulling the smooth circle-valued function back along {lean}`f`
is pulling the smooth real function back along {lean}`f` and then applying {name}`circleExp`. -/
theorem circleExp_hom_comp_smoothSheafCommGroupHom {f : N → M} (hf : ContMDiff IN IM ∞ f) :
    (circleExp IM M p).hom ≫
        Functor.whiskerRight (hf.smoothSheafCommGroupHom IN IM (𝓡 1) Circle).hom
          commGroupAddCommGroupEquivalence.functor =
      (hf.smoothSheafAddCommGroupHom IN IM 𝓘(ℝ) ℝ).hom ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (circleExp IN N p).hom := by
  refine NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun (g : C^∞⟮IM, U.unop; 𝓘(ℝ), ℝ⟯) ↦
    Additive.toMul.injective <| ContMDiffMap.ext fun x ↦ ?_
  -- `rw` cannot match the pointwise lemmas inside the composite components, whose types only
  -- agree up to unfolding, so both sides are evaluated by chaining the lemmas themselves.
  refine (((hf.smoothSheafCommGroupHom_hom_app_apply _ x).trans
    (circleExp_app_apply g ⟨f x, x.property⟩)).trans ?_).trans
      (circleExp_app_apply ((hf.smoothSheafAddCommGroupHom IN IM 𝓘(ℝ) ℝ).hom.app U g) x).symm
  congr 2
  exact (hf.smoothSheafAddCommGroupHom_hom_app_apply g x).symm

end Pullback

/-! ### The connecting maps in sheaf cohomology -/

section Cohomology

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- *The connecting maps of the circle exponential sequence are surjective.* On a Hausdorff,
$`\sigma`-compact finite-dimensional manifold, every class of $`H^{n+1}(M; \mathbb{Z}_M)` is the
image under the connecting map of a class of $`H^n(M; C^\infty(-, \operatorname{Circle}))`, since
$`H^{n+1}(M; C^\infty(-, \mathbb{R})) = 0`. -/
theorem δ_circleExponentialShortComplex_surjective (n : ℕ) :
    Function.Surjective
      (Sheaf.H.δ (circleExponentialShortComplex_shortExact IM M p) n (n + 1) rfl) :=
  Sheaf.H.δ_surjective _ n (n + 1) rfl (subsingleton_H_of_pos IM (n + 1) n.succ_pos)

/-- *The connecting maps of the circle exponential sequence are bijective in positive degrees.* On a
Hausdorff, $`\sigma`-compact finite-dimensional manifold, the connecting map
$`H^n(M; C^\infty(-, \operatorname{Circle})) \to H^{n+1}(M; \mathbb{Z}_M)` is bijective for
$`n \ge 1`, since $`H^n(M; C^\infty(-, \mathbb{R})) = 0` and
$`H^{n+1}(M; C^\infty(-, \mathbb{R})) = 0`. -/
theorem δ_circleExponentialShortComplex_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective
      (Sheaf.H.δ (circleExponentialShortComplex_shortExact IM M p) n (n + 1) rfl) :=
  Sheaf.H.δ_bijective _ n (n + 1) rfl (subsingleton_H_of_pos IM n hn)
    (subsingleton_H_of_pos IM (n + 1) n.succ_pos)

/-- *The circle exponential connecting isomorphism.* On a Hausdorff, $`\sigma`-compact
finite-dimensional manifold {lean}`M` and for $`n \ge 1`, the connecting map of the smooth
exponential sequence with values in {name}`Circle` is an isomorphism
$`H^n(M; C^\infty(-, \operatorname{Circle})) \simeq_{+} H^{n+1}(M; \mathbb{Z}_M)`. For $`n = 1` and
$`p = 1` this is the map
$`H^1(M; C^\infty(-, \operatorname{Circle})) \simeq_{+} H^2(M; \mathbb{Z}_M)` through which the
first Chern class of a principal circle bundle is read off the class of its transition functions. -/
def circleExponentialδAddEquiv {n : ℕ} (hn : 0 < n) :
    (smoothSheafCircle IM M).H n ≃+
      (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).H (n + 1) :=
  AddEquiv.ofBijective (Sheaf.H.δ (circleExponentialShortComplex_shortExact IM M p) n (n + 1) rfl)
    (δ_circleExponentialShortComplex_bijective IM M p hn)

/-- The circle exponential connecting isomorphism is the connecting map of the sequence. -/
@[simp]
theorem circleExponentialδAddEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : (smoothSheafCircle IM M).H n) :
    circleExponentialδAddEquiv IM M p hn x =
      Sheaf.H.δ (circleExponentialShortComplex_shortExact IM M p) n (n + 1) rfl x :=
  (rfl)

end Cohomology

end smoothSheafAddCommGroup

end TauCeti
