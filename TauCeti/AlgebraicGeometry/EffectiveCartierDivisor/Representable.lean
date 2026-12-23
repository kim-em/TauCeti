/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.One
public import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.Hilbert.Basic
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative effective Cartier divisors of degree zero and one are representable

Let $`f : X \longrightarrow S` be a proper family of curves. The symmetric power
$`\operatorname{Sym}^d X` should represent the functor $`\operatorname{Div}^d_{X/S}` of relative
effective Cartier divisors of degree $`d`. This file proves the two cases $`d = 0` and $`d = 1`,
where $`\operatorname{Sym}^0 X = S` and $`\operatorname{Sym}^1 X = X`.

* *Degree zero.* A relative effective Cartier divisor $`D` on $`X_T` over $`T` is finite flat over
  $`T`, and its rank vanishes exactly off its image. So $`D` has degree zero exactly when it is
  empty, and $`\operatorname{Div}^0_{X/S}` is the one-point functor, represented by $`S`.
* *Degree one.* When $`f` is moreover smooth of relative dimension one, sending a $`T`-point $`x` of
  $`X` over $`S` to its graph $`\Gamma_x \subseteq X_T` is a natural transformation
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`graphDivisor` from the functor of points of $`X`
  to $`\operatorname{Div}_{X/S}`. It is injective, and its image is exactly
  $`\operatorname{Div}^1_{X/S}` (a degree-one divisor is the image of a unique section of
  $`X_T \longrightarrow T`). So it corestricts to a natural isomorphism
  $`\operatorname{Hom}_S(-, X) \cong \operatorname{Div}^1_{X/S}`, and $`X` represents
  $`\operatorname{Div}^1_{X/S}`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff`:
  the divisors of degree zero are the empty divisor;
* the instances {name}`Unique` on the values of $`\operatorname{Div}^0_{X/S}` and
  {lean}`∀ {S X : AlgebraicGeometry.Scheme} (f : X ⟶ S) [AlgebraicGeometry.IsProper f] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 f], (TauCeti.AlgebraicGeometry.relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.IsRepresentable`;
* {forward (full := TauCeti.AlgebraicGeometry.isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero)}`isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero`,
  in the namespace TauCeti.AlgebraicGeometry: any scheme representing $`\operatorname{Div}^0_{X/S}`
  is isomorphic to $`S` over $`S`;
* {forward}`TauCeti.AlgebraicGeometry.range_graphDivisor`: the image of the graph divisor is
  $`\operatorname{Div}^1_{X/S}`;
* {forward}`TauCeti.AlgebraicGeometry.graphDivisorDegreeOne`: the graph divisor as a natural
  transformation $`\operatorname{Hom}_S(-, X) \longrightarrow \operatorname{Div}^1_{X/S}`, which is
  an isomorphism;
* {forward}`TauCeti.AlgebraicGeometry.graphDivisorDegreeOne_app_basePoint`: under it, the base point
  given by a section $`x_0` corresponds to the degree-one divisor $`{x_0}_T` on every base change;
* the instance the representability of the functor underlying the degree-one subfunctor
  $`\operatorname{Div}^1_{X/S}` of $`f`.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3.
* The Stacks Project, _Picard Schemes of Curves_, section _Moduli of divisors on smooth curves_.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [RelativeDimensionLE 1 f]

section DegreeZero

/-- *The only divisor of degree zero is the empty divisor.* For a proper $`f : X \longrightarrow S`
with fibres of dimension at most one, a relative effective Cartier divisor on $`X_T` over {lean}`T`
has degree zero exactly when it is the empty divisor
{lean}`(⊤ : (pullback T.unop.hom f).IdealSheafData)`. -/
lemma mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff {T : (Over S)ᵒᵖ}
    {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T} :
    D ∈ (relativeEffectiveCartierDegreeSubfunctor f 0).obj T ↔
      D.val = (⊤ : (pullback T.unop.hom f).IdealSheafData) := by
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  rw [mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff,
    ← Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff,
    Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff]
  exact ⟨fun h ↦ ⟨hD.isFinite, hD.flat, h⟩, fun h ↦ h.2.2⟩

/-- On every base change, the empty divisor is the unique divisor of degree zero. -/
instance (T : (Over S)ᵒᵖ) :
    Unique ((relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.obj T) where
  default := ⟨⟨(⊤ : (pullback T.unop.hom f).IdealSheafData),
      top_mem_relativeEffectiveCartierSubfunctor_obj f T⟩,
    (mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mpr rfl⟩
  uniq D := Subtype.ext <| Subtype.ext <|
    (mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp D.property

/-- *{lean}`S` represents $`\operatorname{Div}^0_{X/S}`*: the functor of divisors of degree zero is
represented by the terminal object {lean}`S` of the category of {lean}`S`-schemes. -/
instance : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.IsRepresentable :=
  (Functor.RepresentableBy.ofIsTerminal
    (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor Over.mkIdTerminal).isRepresentable

variable {f} in
/-- *A representing object of $`\operatorname{Div}^0_{X/S}` is {lean}`S`*: the structure morphism of
a scheme representing the functor of divisors of degree zero is an isomorphism. -/
lemma isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero {H : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy H) :
    IsIso H.hom := by
  let i : H ≅ Over.mk (𝟙 S) := e.uniqueUpToIso
    (Functor.RepresentableBy.ofIsTerminal _ Over.mkIdTerminal)
  -- `(Over.mk (𝟙 S)).hom` is `𝟙 S` by definition (`Over.mk_hom`).
  have : IsIso (Over.mk (𝟙 S)).hom := inferInstanceAs (IsIso (𝟙 S))
  rw [← Over.w i.hom]
  infer_instance

end DegreeZero

section DegreeOne

variable [SmoothOfRelativeDimension 1 f]

/-- *The graphs of points are exactly the divisors of degree one*: for a smooth proper {lean}`f` of
relative dimension one, the image of the graph divisor
$`\operatorname{Hom}_S(-, X) \longrightarrow \operatorname{Div}_{X/S}` is the subfunctor
$`\operatorname{Div}^1_{X/S}` of relative effective Cartier divisors of degree one. -/
theorem range_graphDivisor :
    Subfunctor.range (graphDivisor f) = relativeEffectiveCartierDegreeSubfunctor f 1 := by
  have := SmoothOfRelativeDimension.smooth 1 f
  ext T D
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  simp only [Subfunctor.range_obj, Set.mem_range,
    mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff]
  rw [← Pi.one_def, ← exists_ker_graphSection_eq_iff_finrank_eq_one hD]
  refine exists_congr fun x ↦ ?_
  rw [Subtype.ext_iff, graphDivisor_app_apply_val]

/-- The *graph divisor of degree one*: for a smooth proper $`f : X \longrightarrow S` of relative
dimension one, the natural transformation from the functor of points
$`T \mapsto \operatorname{Hom}_S(T, X)` of {lean}`X` to the functor $`\operatorname{Div}^1_{X/S}` of
relative effective Cartier divisors of degree one, sending a $`T`-point to its graph. It is an
isomorphism, so {lean}`X` represents $`\operatorname{Div}^1_{X/S}`. -/
def graphDivisorDegreeOne :
    yoneda.obj (Over.mk f) ⟶ (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor :=
  Subfunctor.lift (graphDivisor f) (range_graphDivisor f).le

/-- Composing the graph divisor of degree one with the inclusion
$`\operatorname{Div}^1_{X/S} \longrightarrow \operatorname{Div}_{X/S}` gives the graph divisor. -/
@[reassoc (attr := simp)]
lemma graphDivisorDegreeOne_ι :
    graphDivisorDegreeOne f ≫ (relativeEffectiveCartierDegreeSubfunctor f 1).ι = graphDivisor f :=
  Subfunctor.lift_ι _ _

-- As for `graphDivisor_app_apply_val`, the source and target are spelled out in their
-- simp-normal form, so that the left-hand side passes the `simpNF` linter.
/-- The divisor underlying the graph divisor of degree one of {lean}`x` is the graph divisor of
{lean}`x`. -/
@[simp]
lemma graphDivisorDegreeOne_app_apply_val {T : (Over S)ᵒᵖ} (x : T.unop ⟶ Over.mk f) :
    (ConcreteCategory.hom (C := Type u) (X := T.unop ⟶ Over.mk f)
      (Y := (relativeEffectiveCartierDegreeSubfunctor f 1).obj T)
      ((graphDivisorDegreeOne f).app T) x).val = (graphDivisor f).app T x :=
  (rfl)

/-- *{lean}`X` represents $`\operatorname{Div}^1_{X/S}`*: the graph divisor of degree one is an
isomorphism. -/
instance : IsIso (graphDivisorDegreeOne f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ graphDivisor_app_injective T (congrArg Subtype.val h), fun D ↦ ?_⟩
  obtain ⟨x, hx⟩ := (range_graphDivisor f).ge T D.property
  exact ⟨x, Subtype.ext hx⟩

/-- *{lean}`X` represents $`\operatorname{Div}^1_{X/S}`*, through the graph divisor of degree one.
-/
instance : (relativeEffectiveCartierDegreeSubfunctor f 1).toFunctor.IsRepresentable :=
  .mk' (asIso (graphDivisorDegreeOne f))

/-- Under the isomorphism $`\operatorname{Hom}_S(-, X) \cong \operatorname{Div}^1_{X/S}`, the base
point $`T \longrightarrow S \longrightarrow X` given by a section {lean}`x₀` of {lean}`f`
corresponds to the degree-one divisor of the base-changed section
$`{x_0}_T : T \longrightarrow X_T`. -/
lemma graphDivisorDegreeOne_app_basePoint {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (T : Over S) :
    (graphDivisorDegreeOne f).app (op T) (basePoint hx₀ T) =
      relativeEffectiveCartierDegreeOneSection f x₀ hx₀ (op T) :=
  Subtype.ext <| Subtype.ext <| by
    rw [graphDivisorDegreeOne_app_apply_val, graphDivisor_app_apply_val, graphSection_basePoint,
      relativeEffectiveCartierDegreeOneSection_val]

end DegreeOne

end

end TauCeti.AlgebraicGeometry
