/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Exact.LongSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.FiveLemma
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport and exactness lemmas for $`\operatorname{Ext}` groups

This file collects general $`\operatorname{Ext}` API that Mathlib does not state in this form:

* the transport of $`\operatorname{Ext}^n(X, Y)` along isomorphisms $`X \cong X'` and $`Y \cong Y'`,
  additively as {forward}`TauCeti.extAddEquivOfIso` and $`R`-linearly as
  {forward}`TauCeti.extLinearEquivOfIso`;
* {forward}`CategoryTheory.Abelian.Ext.mk₀_sub`, {forward}`CategoryTheory.Abelian.Ext.mk₀_nsmul`,
  {forward}`CategoryTheory.Abelian.Ext.sub_comp`, {forward}`CategoryTheory.Abelian.Ext.nsmul_comp`,
  {forward}`CategoryTheory.Abelian.Ext.zsmul_comp`, and
  {forward}`CategoryTheory.Abelian.Ext.comp_zsmul`:
  {name (full := CategoryTheory.Abelian.Ext.mk₀)}`Ext.mk₀` and composition of $`\operatorname{Ext}`
  classes respect differences, $`\mathbb{N}`-multiples, and $`\mathbb{Z}`-scalar multiplication,
  complementing Mathlib's {name (full := CategoryTheory.Abelian.Ext.mk₀_add)}`mk₀_add`,
  {name (full := CategoryTheory.Abelian.Ext.mk₀_neg)}`mk₀_neg`,
  {name (full := CategoryTheory.Abelian.Ext.add_comp)}`add_comp` and
  {name (full := CategoryTheory.Abelian.Ext.neg_comp)}`neg_comp`;
* {forward}`CategoryTheory.Abelian.Ext.comp_assoc_of_first_deg_zero`: associativity of composition
  when the first class has degree zero, complementing Mathlib's
  {name (full := CategoryTheory.Abelian.Ext.comp_assoc_of_second_deg_zero)}`comp_assoc_of_second_deg_zero`
  and
  {name (full := CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero)}`comp_assoc_of_third_deg_zero`,
  and {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_comp`: precomposition with the class of a
  composite is the composite of the precompositions;
* the functor $`\operatorname{Ext}^n(X, -)` of {name}`CategoryTheory.Abelian.linearExtFunctorObj` is
  $`R`-linear ({forward}`CategoryTheory.Abelian.linearExtFunctorObj_linear`), so that results about
  linear functors, such as their preservation of almost-pro-zero diagrams, apply to it;
* in degree zero, {name}`CategoryTheory.Abelian.Ext.addEquiv₀` is left inverse to
  {name}`CategoryTheory.Abelian.Ext.mk₀` ({forward}`CategoryTheory.Abelian.Ext.addEquiv₀_mk₀`), and
  composition with {name}`CategoryTheory.Abelian.Ext.mk₀` $`f` corresponds under
  {name}`CategoryTheory.Abelian.Ext.addEquiv₀` to composition with $`f`
  ({forward}`TauCeti.ext_addEquiv₀_mk₀_comp` and {forward}`TauCeti.ext_addEquiv₀_comp_mk₀`);
* the vanishing of $`\operatorname{Ext}^n(X, Y)` when either of the two objects is a zero object,
  and its transport along an isomorphism of the first argument
  ({forward}`TauCeti.ext_eq_zero_of_iso`);
* precomposition with a morphism that factors through a projective object kills
  $`\operatorname{Ext}^{n+1}` ({forward}`TauCeti.ext_mk₀_comp_eq_zero_of_projective`), so $`r`
  annihilates $`\operatorname{Ext}^{n+1}(X, Z)` when $`r \cdot 𝟙 X` factors through a projective
  object ({forward}`TauCeti.ext_smul_eq_zero_of_projective`);
* short exact cokernel sequences, the cokernel sequence of the chosen embedding into an injective
  object, a dimension-shift criterion for vanishing of the next $`\operatorname{Ext}` group, and
  dimension-shifting induction on $`\operatorname{Ext}`
  ({forward}`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives` and
  {forward}`CategoryTheory.Abelian.Ext.induction_of_enoughProjectives`);
* Mathlib's long exact $`\operatorname{Ext}` sequences of a short exact sequence $`S`, repackaged as
  {forward}`CategoryTheory.ShortComplex.ShortExact.extContravariantLongExactSeq` (a
  {name}`TauCeti.LongExactSeq`) and as {name}`Function.Exact` statements about the composition maps:
  {forward}`TauCeti.exact_postcomp` and {forward}`TauCeti.exact_precomp` for
  {name}`CategoryTheory.Abelian.Ext.postcomp` and {name}`CategoryTheory.Abelian.Ext.precomp`, and
  {forward}`TauCeti.exact_postcompOfLinear` and {forward}`TauCeti.exact_precompOfLinear` for their
  $`R`-linear forms; {forward}`TauCeti.exact_precomp₁` and {forward}`TauCeti.exact_precompOfLinear₁`
  (respectively {forward}`TauCeti.exact_precomp₃` and {forward}`TauCeti.exact_precompOfLinear₃`) are
  the same repackaging one step further along the contravariant sequence, where the outgoing
  (respectively incoming) map is precomposition with the extension class; the covariant connecting
  positions are {forward}`TauCeti.exact_postcomp₁` and {forward}`TauCeti.exact_postcomp₃`, with
  $`R`-linear forms {forward}`TauCeti.exact_postcompOfLinear₁` and
  {forward}`TauCeti.exact_postcompOfLinear₃`;
* dimension shifting: the connecting map
  $`\operatorname{Ext}^{n+1}(P, X_3) \to \operatorname{Ext}^{n+2}(P, X_1)` of a short exact sequence
  $`S` is bijective when $`\operatorname{Ext}^{n+1}(P, X_2)` and $`\operatorname{Ext}^{n+2}(P, X_2)`
  vanish ({forward}`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective`), in
  particular when the middle object $`X_2` of $`S` is injective
  ({forward}`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective_of_injective`);
* in degree one, the connecting map kills the class of $`a : X \to X_3` exactly when $`a` lifts
  along the map $`g : X_2 \to X_3` of $`S`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.mk₀_comp_extClass_eq_zero_iff`), and every class
  of $`\operatorname{Ext}^1(X, X_1)` comes from such a morphism when the middle object $`X_2` of
  $`S` is injective ({forward}`CategoryTheory.ShortComplex.ShortExact.exists_mk₀_comp_extClass_eq`);
* restriction along the map $`f : X_1 \to X_2` of $`S` is a bijection
  $`\operatorname{Ext}^{n+1}(X_2, Y) \to \operatorname{Ext}^{n+1}(X_1, Y)` when the cokernel $`X_3`
  is projective
  ({forward}`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_f_bijective_of_projective`);
* the right-exact case of the five lemma for covariant $`\operatorname{Ext}` along a morphism of
  short exact sequences: when $`\operatorname{Ext}^{j+1}(P, -)` of the middle object of $`S_1` and
  $`\operatorname{Ext}^{j+1}(P, -)` of the middle object of $`S_2` vanish, surjectivity on the
  second and bijectivity on the third terms in degree $`j` give bijectivity on the first terms in
  degree $`j + 1` ({forward}`CategoryTheory.ShortComplex.ShortExact.postcomp_mk₀_τ₁_bijective`);
* precomposition with the map $`g : X_2 \to X_3` of $`S` is injective on
  $`\operatorname{Ext}^n(-, Y)` when precomposition with the map $`f : X_1 \to X_2` of $`S` is onto
  $`\operatorname{Ext}^{n-1}(X_1, Y)`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_g_injective`);
* extension of morphisms along a short exact sequence $`S` whose cokernel $`X_3` has
  $`\operatorname{Ext}^1(X_3, Y) = 0`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.exists_f_comp_eq_of_ext_eq_zero`), and
  conversely when the middle object $`X_2` of $`S` is projective
  ({forward}`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`);
* the vanishing of morphisms from $`X` placed in degree $`n` to $`Y` placed in degree zero in the
  derived category when $`\operatorname{Ext}^n(X, Y) = 0`
  ({forward}`DerivedCategory.singleFunctor_hom_eq_zero_of_ext`).

The exactness statements are {name}`CategoryTheory.Abelian.Ext.covariant_sequence_exact₂` and
{name}`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂` with the vanishing of the composite
supplied, which is what makes them usable with the {name}`Function.Exact` API.

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.4--2.7, for $`\operatorname{Ext}`
  and its long exact sequences.
* grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  src/Lib/Cohomology/Etale/Basic.lean (the source's dimension-shift induction lemma for H), from
  which {forward}`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives` and its projective dual
  are adapted.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-! ### Transport along isomorphisms -/

variable {X X' Y Y' : C}

/-- Isomorphisms $`e : X \cong X'` and $`f : Y \cong Y'` induce an isomorphism
$`\operatorname{Ext}^n(X, Y) \simeq \operatorname{Ext}^n(X', Y')`, by composing with {lean}`e.inv`
on the left and with {lean}`f.hom` on the right. This is the action of an isomorphism through
{name}`CategoryTheory.Abelian.extFunctor`, spelled out so that
{forward}`TauCeti.extLinearEquivOfIso` can refine it to an $`R`-linear equivalence. -/
noncomputable def extAddEquivOfIso (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) :
    Ext.{w} X Y n ≃+ Ext.{w} X' Y' n where
  toFun x := (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n)
  invFun y := (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ f.inv) (add_zero n)) (zero_add n)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp

/-- {name}`TauCeti.extAddEquivOfIso` composes with {lean}`e.inv` and {lean}`f.hom`. -/
@[simp]
theorem extAddEquivOfIso_apply (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) (x : Ext.{w} X Y n) :
    extAddEquivOfIso e f n x =
      (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n) :=
  (rfl)

/-- *{name}`Ext` vanishing transports along an isomorphism* of the first argument: if
$`\operatorname{Ext}^n(X', Y) = 0` and $`X \cong X'`, then $`\operatorname{Ext}^n(X, Y) = 0`. -/
theorem ext_eq_zero_of_iso (e : X ≅ X') {n : ℕ} (h : ∀ x : Ext.{w} X' Y n, x = 0)
    (x : Ext.{w} X Y n) : x = 0 :=
  (extAddEquivOfIso e (Iso.refl Y) n).map_eq_zero_iff.1 (h _)

/-- The {lean}`R`-linear refinement of {name}`TauCeti.extAddEquivOfIso`: in an {lean}`R`-linear
abelian category, isomorphisms $`X \cong X'` and $`Y \cong Y'` identify
$`\operatorname{Ext}^n(X, Y)` and $`\operatorname{Ext}^n(X', Y')` as {lean}`R`-modules. -/
noncomputable def extLinearEquivOfIso (R : Type t) [Ring R] [Linear R C] (e : X ≅ X')
    (f : Y ≅ Y') (n : ℕ) : Ext.{w} X Y n ≃ₗ[R] Ext.{w} X' Y' n where
  __ := extAddEquivOfIso e f n
  map_smul' r x := by simp [extAddEquivOfIso_apply]

/-- {name}`TauCeti.extLinearEquivOfIso` composes with {lean}`e.inv` and {lean}`f.hom`. -/
@[simp]
theorem extLinearEquivOfIso_apply (R : Type t) [Ring R] [Linear R C] (e : X ≅ X')
    (f : Y ≅ Y') (n : ℕ) (x : Ext.{w} X Y n) :
    extLinearEquivOfIso R e f n x =
      (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero n)) (zero_add n) :=
  (rfl)

/-! ### Composition in degree zero -/

/-- In degree zero, precomposing with {lean}`Ext.mk₀ f` is precomposing with {lean}`f` in the
category. -/
theorem ext_addEquiv₀_mk₀_comp {Z : C} (f : X ⟶ Y) (x : Ext.{w} Y Z 0) :
    Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0)) = f ≫ Ext.addEquiv₀ x := by
  apply (Ext.mk₀_bijective _ _).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-- In degree zero, postcomposing with {lean}`Ext.mk₀ f` is postcomposing with {lean}`f` in the
category. -/
theorem ext_addEquiv₀_comp_mk₀ {Z : C} (x : Ext.{w} X Y 0) (f : Y ⟶ Z) :
    Ext.addEquiv₀ (x.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ x ≫ f := by
  apply (Ext.mk₀_bijective _ _).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-! ### Vanishing against a zero object -/

/-- There is no {name}`Ext` out of a zero object, in any degree. -/
theorem subsingleton_ext_of_isZero_left (hX : IsZero X) (Y : C) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.mk₀_id_comp x, hX.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- There is no {name}`Ext` into a zero object, in any degree. -/
theorem subsingleton_ext_of_isZero_right (X : C) (hY : IsZero Y) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.comp_mk₀_id x, hY.eq_of_src (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]

/-! ### Morphisms factoring through a projective object -/

/-- Precomposition with a morphism $`f \gg g` that factors through a projective object {lean}`P`
kills {name}`Ext` in positive degree, since $`\operatorname{Ext}^{n+1}(P, Z) = 0`. -/
theorem ext_mk₀_comp_eq_zero_of_projective {P Z : C} [Projective P] (f : X ⟶ P) (g : P ⟶ Y)
    {n : ℕ} (x : Ext.{w} Y Z (n + 1)) :
    (Ext.mk₀ (f ≫ g)).comp x (zero_add _) = 0 := by
  rw [← Ext.mk₀_comp_mk₀_assoc, Ext.eq_zero_of_projective ((Ext.mk₀ g).comp x _), Ext.comp_zero]

/-- If $`r \cdot 𝟙 X` factors through a projective object, then {lean}`r` annihilates
$`\operatorname{Ext}^{n+1}(X, Z)`. For modules over a ring this applies when a submodule annihilated
by {lean}`r` has projective quotient, for instance to an abelian group whose torsion has exponent
{lean}`r` and whose torsion-free quotient is free. -/
theorem ext_smul_eq_zero_of_projective (R : Type t) [Ring R] [Linear R C] {P Z : C}
    [Projective P] {r : R} (f : X ⟶ P) (g : P ⟶ X) (hfg : f ≫ g = r • 𝟙 X) {n : ℕ}
    (x : Ext.{w} X Z (n + 1)) :
    r • x = 0 := by
  rw [← ext_mk₀_comp_eq_zero_of_projective f g x, hfg, Ext.mk₀_smul, Ext.smul_comp,
    Ext.mk₀_id_comp]

/-! ### Dimension shifting along an injective embedding -/

section DimensionShift

/-- The middle object in a cokernel sequence is injective when the target of its first map is. -/
instance injective_cokernelSequence_X₂ {X Y : C} (f : X ⟶ Y) [Injective Y] :
    Injective (ShortComplex.cokernelSequence f).X₂ :=
  (inferInstance : Injective Y)

/-- A dimension-shift criterion along a short exact sequence with injective middle term: if
composition with its extension class vanishes, then the next {name}`Ext` group is subsingleton. -/
lemma subsingleton_ext_succ_of_comp_extClass_eq_zero {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] (X : C) (n : ℕ)
    (hzero : ∀ x₃ : Ext X S.X₃ n, x₃.comp hS.extClass rfl = 0) :
    Subsingleton (Ext X S.X₁ (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ X hS y
    (Ext.eq_zero_of_injective _) rfl
  exact hzero x₃

variable [EnoughInjectives C]

/-- The cokernel sequence {lean}`Y` $`\to` {lean}`Injective.under Y` $`\to`
{lean}`cokernel (Injective.ι Y)` of the chosen embedding of an object into an injective object. It
is written with {name}`ShortComplex.mk`, so that its three objects are reducibly {lean}`Y`,
{lean}`Injective.under Y` and {lean}`cokernel (Injective.ι Y)`. -/
noncomputable abbrev injectiveCokernelSequence (Y : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)

omit [HasExt C] in
/-- The cokernel sequence of the chosen embedding into an injective object is short exact. -/
lemma injectiveCokernelSequence_shortExact (Y : C) :
    (injectiveCokernelSequence Y).ShortExact :=
  cokernelSequence_shortExact _

/-- The dimension-shift criterion specialised to the chosen embedding into an injective object. -/
lemma subsingleton_ext_succ_of_injectiveCokernelSequence (X Y : C) (n : ℕ)
    (hzero : ∀ x₃ : Ext X (injectiveCokernelSequence Y).X₃ n,
      x₃.comp (injectiveCokernelSequence_shortExact Y).extClass rfl = 0) :
    Subsingleton (Ext X Y (n + 1)) :=
  subsingleton_ext_succ_of_comp_extClass_eq_zero
    (injectiveCokernelSequence_shortExact Y) X n hzero

/-- Dimension-shifting induction on {lean}`Ext X Y n` using enough injectives. -/
theorem _root_.CategoryTheory.Abelian.Ext.induction_of_enoughInjectives
    {X : C} {P : ∀ {Y : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (Y : C) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} X S.X₃ n),
      P y → P (y.comp hS.extClass rfl))
    {Y : C} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x
    exact h₀ Y f
  | succ n ih =>
    obtain ⟨y, rfl⟩ := x.covariant_sequence_exact₁ X (injectiveCokernelSequence_shortExact Y)
      (Ext.eq_zero_of_injective _) rfl
    exact h _ (injectiveCokernelSequence_shortExact Y) n y (ih y)

end DimensionShift

/-- Dual dimension-shifting induction on {lean}`Ext X Y n` using enough projectives. -/
theorem _root_.CategoryTheory.Abelian.Ext.induction_of_enoughProjectives [EnoughProjectives C]
    {Y : C} {P : ∀ {X : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (h₀ : ∀ (X : C) (f : X ⟶ Y), P (Ext.mk₀ f))
    (h : ∀ (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) (y : Ext.{w} S.X₁ Y n),
      P y → P (hS.extClass.comp y (add_comm 1 n)))
    {X : C} {n : ℕ} (x : Ext.{w} X Y n) : P x := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective x
    exact h₀ X f
  | succ n ih =>
    obtain ⟨y, rfl⟩ :=
      Ext.contravariant_sequence_exact₃ (Projective.kernelShortComplex_shortExact X) Y x
        (Ext.eq_zero_of_projective _) (add_comm 1 n)
    exact h _ (Projective.kernelShortComplex_shortExact X) n y (ih y)

/-! ### The long exact sequences as {name}`Function.Exact` statements -/

variable {S : ShortComplex C}

/-- Exactness of $`\operatorname{Ext}^n(X, -)` applied to {lean}`S.X₁`, {lean}`S.X₂` and
{lean}`S.X₃` at the middle term, for a short exact sequence {lean}`S`. This is
{name}`CategoryTheory.Abelian.Ext.covariant_sequence_exact₂` packaged as a {name}`Function.Exact`
statement about the postcomposition maps. -/
theorem exact_postcomp (hS : S.ShortExact) (X : C) (n : ℕ) :
    Function.Exact (Ext.postcomp (Ext.mk₀ S.f) X (add_zero n))
      (Ext.postcomp (Ext.mk₀ S.g) X (add_zero n)) := fun x₂ ↦
  ⟨fun hx ↦ Ext.covariant_sequence_exact₂ X hS x₂ hx, by
    rintro ⟨x₁, rfl⟩
    simp [S.zero]⟩

/-- Exactness of $`\operatorname{Ext}^n(-, Y)` applied to {lean}`S.X₃`, {lean}`S.X₂` and
{lean}`S.X₁` at the middle term, for a short exact sequence {lean}`S`. This is
{name}`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂` packaged as a
{name}`Function.Exact` statement about the precomposition maps. -/
theorem exact_precomp (hS : S.ShortExact) (Y : C) (n : ℕ) :
    Function.Exact (Ext.precomp (Ext.mk₀ S.g) Y (zero_add n))
      (Ext.precomp (Ext.mk₀ S.f) Y (zero_add n)) := fun x₂ ↦
  ⟨fun hx ↦ Ext.contravariant_sequence_exact₂ hS Y x₂ hx, by
    rintro ⟨x₃, rfl⟩
    simp [S.zero]⟩

/-- The linear postcomposition map has {name}`CategoryTheory.Abelian.Ext.postcomp` as its underlying
function. -/
@[simp]
theorem coe_postcompOfLinear (R : Type t) [CommRing R] [Linear R C] {Y Z : C} {n a b : ℕ}
    (beta : Ext.{w} Y Z n) (X : C) (h : a + n = b) :
    ⇑(Ext.postcompOfLinear beta R X h) = Ext.postcomp beta X h :=
  rfl

/-- The linear precomposition map has {name}`CategoryTheory.Abelian.Ext.precomp` as its underlying
function. -/
@[simp]
theorem coe_precompOfLinear (R : Type t) [CommRing R] [Linear R C] {X Y : C} {n a b : ℕ}
    (alpha : Ext.{w} X Y n) (Z : C) (h : n + a = b) :
    ⇑(Ext.precompOfLinear alpha R Z h) = Ext.precomp alpha Z h :=
  rfl

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_postcomp`. -/
theorem exact_postcompOfLinear (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (X : C)
    (n : ℕ) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.f) R X (add_zero n))
      (Ext.postcompOfLinear (Ext.mk₀ S.g) R X (add_zero n)) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp hS X n

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_precomp`. -/
theorem exact_precompOfLinear (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n : ℕ) :
    Function.Exact (Ext.precompOfLinear (Ext.mk₀ S.g) R Y (zero_add n))
      (Ext.precompOfLinear (Ext.mk₀ S.f) R Y (zero_add n)) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp hS Y n

/-- Exactness of
$`\mathrm{Ext}^{n_0}(X, S.X_3) \to \mathrm{Ext}^{n_1}(X, S.X_1) \to \mathrm{Ext}^{n_1}(X, S.X_2)`
for $`n_1 = n_0 + 1`. The first map is postcomposition with the extension class of {lean}`S`. -/
theorem exact_postcomp₁ (hS : S.ShortExact) (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcomp hS.extClass X h)
      (Ext.postcomp (Ext.mk₀ S.f) X (add_zero n₁)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₁' X hS n₀ n₁ h)

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_postcomp₁`. -/
theorem exact_postcompOfLinear₁ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact)
    (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcompOfLinear hS.extClass R X h)
      (Ext.postcompOfLinear (Ext.mk₀ S.f) R X (add_zero n₁)) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp₁ hS X n₀ n₁ h

/-- Exactness of
$`\mathrm{Ext}^{n_0}(X, S.X_2) \to \mathrm{Ext}^{n_0}(X, S.X_3) \to \mathrm{Ext}^{n_1}(X, S.X_1)`
for $`n_1 = n_0 + 1`. The second map is postcomposition with the extension class of {lean}`S`. -/
theorem exact_postcomp₃ (hS : S.ShortExact) (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcomp (Ext.mk₀ S.g) X (add_zero n₀))
      (Ext.postcomp hS.extClass X h) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.covariant_sequence_exact₃' X hS n₀ n₁ h)

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_postcomp₃`. -/
theorem exact_postcompOfLinear₃ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact)
    (X : C) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.g) R X (add_zero n₀))
      (Ext.postcompOfLinear hS.extClass R X h) := by
  simp only [coe_postcompOfLinear]
  exact exact_postcomp₃ hS X n₀ n₁ h

/-- Exactness of
$`\mathrm{Ext}^{n_0}(S.X_1, Y) \to \mathrm{Ext}^{n_1}(S.X_3, Y) \to \mathrm{Ext}^{n_1}(S.X_2, Y)`
at the middle term, for a short exact sequence {lean}`S` and $`n_1 = 1 + n_0`. The first map is
precomposition with the extension class of {lean}`S`. This is
{name}`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₃'` with its
{name}`AddCommGrpCat` wrapper removed. -/
theorem exact_precomp₃ (hS : S.ShortExact) (Y : C) (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precomp hS.extClass Y h)
      (Ext.precomp (Ext.mk₀ S.g) Y (zero_add n₁)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.contravariant_sequence_exact₃' hS Y n₀ n₁ h)

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_precomp₃`. -/
theorem exact_precompOfLinear₃ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precompOfLinear hS.extClass R Y h)
      (Ext.precompOfLinear (Ext.mk₀ S.g) R Y (zero_add n₁)) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp₃ hS Y n₀ n₁ h

/-- Exactness of
$`\mathrm{Ext}^{n_0}(S.X_2, Y) \to \mathrm{Ext}^{n_0}(S.X_1, Y) \to \mathrm{Ext}^{n_1}(S.X_3, Y)`
at the middle term, for a short exact sequence {lean}`S` and $`n_1 = 1 + n_0`. The second map is
precomposition with the extension class of {lean}`S`. This is
{name}`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₁'` with its
{name}`AddCommGrpCat` wrapper removed. -/
theorem exact_precomp₁ (hS : S.ShortExact) (Y : C) (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precomp (Ext.mk₀ S.f) Y (zero_add n₀))
      (Ext.precomp hS.extClass Y h) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (Ext.contravariant_sequence_exact₁' hS Y n₀ n₁ h)

/-- The {lean}`R`-linear form of {name}`TauCeti.exact_precomp₁`. -/
theorem exact_precompOfLinear₁ (R : Type t) [CommRing R] [Linear R C] (hS : S.ShortExact) (Y : C)
    (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    Function.Exact (Ext.precompOfLinear (Ext.mk₀ S.f) R Y (zero_add n₀))
      (Ext.precompOfLinear hS.extClass R Y h) := by
  simp only [coe_precompOfLinear]
  exact exact_precomp₁ hS Y n₀ n₁ h

end TauCeti

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- {name}`Ext.addEquiv₀` is left inverse to {name}`Ext.mk₀`. -/
@[simp]
theorem addEquiv₀_mk₀ {X Y : C} (f : X ⟶ Y) : addEquiv₀ (mk₀ f) = f := by
  rw [← addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

/-- {name}`Ext.mk₀` takes differences of morphisms to differences. -/
@[simp]
theorem mk₀_sub {X Y : C} (f g : X ⟶ Y) : mk₀ (f - g) = mk₀ f - mk₀ g := by
  rw [sub_eq_add_neg, mk₀_add, mk₀_neg, ← sub_eq_add_neg]

/-- {name}`Ext.mk₀` respects $`\mathbb{N}`-scalar multiplication. -/
@[simp]
theorem mk₀_nsmul {X Y : C} (n : ℕ) (f : X ⟶ Y) : mk₀.{w} (n • f) = n • mk₀.{w} f :=
  map_nsmul (addEquiv₀ (X := X) (Y := Y)).symm n f

/-- Composition of {name}`Ext` classes is additive in the first argument: differences. -/
@[simp]
theorem sub_comp {X Y Z : C} {n : ℕ} (α β : Ext.{w} X Y n) {m : ℕ} (γ : Ext.{w} Y Z m) {p : ℕ}
    (h : n + m = p) : (α - β).comp γ h = α.comp γ h - β.comp γ h := by
  rw [sub_eq_add_neg, add_comp, neg_comp, ← sub_eq_add_neg]

/-- Composition of {name}`Ext` classes is $`\mathbb{N}`-linear in the first argument. -/
@[simp]
theorem nsmul_comp {X Y Z : C} {n m p : ℕ} (k : ℕ) (α : Ext.{w} X Y n) (β : Ext.{w} Y Z m)
    (h : n + m = p) : (k • α).comp β h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_nsmul, AddMonoidHom.nsmul_apply, bilinearComp_apply_apply]

/-- Composition of {name}`Ext` classes is $`\mathbb{Z}`-linear in the first argument. -/
@[simp]
theorem zsmul_comp {X Y Z : C} {n m p : ℕ} (k : ℤ) (α : Ext.{w} X Y n) (β : Ext.{w} Y Z m)
    (h : n + m = p) : (k • α).comp β h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, AddMonoidHom.zsmul_apply, bilinearComp_apply_apply]

/-- Composition of {name}`Ext` classes is $`\mathbb{Z}`-linear in the second argument. -/
@[simp]
theorem comp_zsmul {X Y Z : C} {n m p : ℕ} (α : Ext.{w} X Y n) (k : ℤ) (β : Ext.{w} Y Z m)
    (h : n + m = p) : α.comp (k • β) h = k • α.comp β h := by
  rw [← bilinearComp_apply_apply, map_zsmul, bilinearComp_apply_apply]

/-- Precomposing with {lean}`Ext.mk₀ (r • 𝟙 N)` is scalar multiplication by {lean}`r`. -/
@[simp]
theorem mk₀_smul_id_comp {R : Type*} [Ring R] [Linear R C] {N M : C} {n : ℕ} (r : R)
    (y : Ext.{w} N M n) : (Ext.mk₀ (r • 𝟙 N)).comp y (zero_add n) = r • y := by
  rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

/-- If $`r \cdot 𝟙 M = 0`, then {lean}`r` annihilates $`\operatorname{Ext}^n(N, M)` for every
{lean}`N` and {lean}`n`. -/
theorem smul_eq_zero_of_smul_id_eq_zero {R : Type*} [Ring R] [Linear R C] {N M : C} {r : R}
    {n : ℕ} (hM : r • 𝟙 M = 0) (y : Ext.{w} N M n) : r • y = 0 := by
  rw [Ext.smul_eq_comp_mk₀, hM, Ext.mk₀_zero, Ext.comp_zero]

/-- If $`\mathcal{l} \cdot 𝟙 M = 0`, then {lean}`ℓ` annihilates $`\operatorname{Ext}^n(N, M)` for
every {lean}`N` and {lean}`n`. -/
theorem nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ n : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : Ext.{w} N M n) : ℓ • y = 0 := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  -- Pin `Ext.instModule` (from `Linear ℤ C`) so `Nat.cast_smul_eq_nsmul` matches `smul_eq_zero_*`.
  rw [← @Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ y]
  exact smul_eq_zero_of_smul_id_eq_zero hM y

/-- Composition of {name}`Ext` classes is associative when the first class has degree zero. -/
theorem comp_assoc_of_first_deg_zero {X Y Z T : C} {a₂ a₃ a₂₃ : ℕ} (α : Ext.{w} X Y 0)
    (β : Ext.{w} Y Z a₂) (γ : Ext.{w} Z T a₃) (h₂₃ : a₂ + a₃ = a₂₃) :
    (α.comp β (zero_add a₂)).comp γ h₂₃ = α.comp (β.comp γ h₂₃) (zero_add a₂₃) :=
  comp_assoc _ _ _ (zero_add a₂) h₂₃ (by lia)

/-- Precomposition with the class of a composite $`\alpha' \gg \alpha` is precomposition with the
class of {lean}`α` followed by precomposition with the class of {lean}`α'`. -/
theorem precomp_mk₀_comp {X X' X'' : C} (Y : C) (α' : X'' ⟶ X') (α : X' ⟶ X) (n : ℕ) :
    ⇑((mk₀ (α' ≫ α)).precomp Y (zero_add n)) =
      (mk₀ α').precomp Y (zero_add n) ∘ (mk₀ α).precomp Y (zero_add n) := by
  ext x
  simp [mk₀_comp_mk₀_assoc]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The functor $`\operatorname{Ext}^n(X, -)` is {lean}`R`-linear: postcomposition with the class of
$`r \cdot f` is $`r` times postcomposition with the class of $`f`. -/
instance linearExtFunctorObj_linear (R : Type t) [CommRing R] [Linear R C] (X : C) (n : ℕ) :
    (linearExtFunctorObj R X n).Linear R where
  map_smul f r := by
    ext1
    simp only [linearExtFunctorObj_map, Ext.mk₀_smul, Ext.postcompOfLinear, LinearMap.map_smul,
      ModuleCat.hom_ofHom, ModuleCat.hom_smul]
    -- The two sides differ only in how the `R`-module structure of `Extⁿ(X, Y)` is reached:
    -- directly on the left, through `ModuleCat.of` on the right.
    rfl

end CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}
  (hS : S.ShortExact)
include hS

/-- *Dimension shifting.* If $`0 \to X_1 \to X_2 \to X_3 \to 0` is short exact and
$`\operatorname{Ext}^{n+1}(P, X_2)` and $`\operatorname{Ext}^{n+2}(P, X_2)` vanish, then the
connecting map $`\operatorname{Ext}^{n+1}(P, X_3) \to \operatorname{Ext}^{n+2}(P, X_1)` is
bijective. -/
theorem extClass_postcomp_bijective (P : C) {n m : ℕ} (h : n + 1 + 1 = m)
    (h₁ : Subsingleton (Ext.{w} P S.X₂ (n + 1))) (h₂ : Subsingleton (Ext.{w} P S.X₂ m)) :
    Function.Bijective (hS.extClass.postcomp P h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ P hS x h hx
    rw [Subsingleton.elim z 0, Ext.zero_comp]
  · exact Ext.covariant_sequence_exact₁ P hS x (Subsingleton.elim _ _) h

/-- *Dimension shifting along an injective middle term.* If $`0 \to X_1 \to X_2 \to X_3 \to 0` is
short exact and {lean}`S.X₂` is injective, the connecting map
$`\operatorname{Ext}^{n+1}(P, X_3) \to \operatorname{Ext}^{n+2}(P, X_1)` is bijective. -/
theorem extClass_postcomp_bijective_of_injective [Injective S.X₂] (P : C) {n m : ℕ}
    (h : n + 1 + 1 = m) : Function.Bijective (hS.extClass.postcomp P h) := by
  subst h
  exact hS.extClass_postcomp_bijective P rfl (Ext.subsingleton_of_injective P S.X₂ n)
    (Ext.subsingleton_of_injective P S.X₂ (n + 1))

/-- *Degree-one classes into the kernel of an injective copresentation.* If
$`0 \to X_1 \to X_2 \to X_3 \to 0` is short exact and {lean}`S.X₂` is injective, every class of
$`\operatorname{Ext}^1(X, X_1)` is the image of a morphism {lean}`X ⟶ S.X₃` under the connecting
map. -/
theorem exists_mk₀_comp_extClass_eq [Injective S.X₂] {X : C} (e : Ext.{w} X S.X₁ 1) :
    ∃ a : X ⟶ S.X₃, (Ext.mk₀ a).comp hS.extClass (zero_add 1) = e := by
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _) rfl
  exact ⟨Ext.addEquiv₀ a, by simpa using ha⟩

/-- *Lifting along the quotient map.* If {lean}`S` is short exact, the connecting map kills the
class of a morphism {lean}`a : X ⟶ S.X₃` exactly when {lean}`a` lifts along {lean}`S.g`. -/
theorem mk₀_comp_extClass_eq_zero_iff {X : C} (a : X ⟶ S.X₃) :
    (Ext.mk₀ a).comp hS.extClass (zero_add 1) = 0 ↔ ∃ b : X ⟶ S.X₂, b ≫ S.g = a := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ a) rfl h
    refine ⟨Ext.addEquiv₀ b, (Ext.mk₀_bijective _ _).1 ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply] using hb
  · rw [← hb, ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

/-- *Restriction to a subobject with projective quotient*: if $`0 \to X_1 \to X_2 \to X_3 \to 0` is
short exact and {lean}`S.X₃` is projective, precomposition with {lean}`S.f` is a bijection
$`\operatorname{Ext}^{n+1}(X_2, Y) \to \operatorname{Ext}^{n+1}(X_1, Y)`, since
$`\operatorname{Ext}^{n+1}(X_3, Y)` and $`\operatorname{Ext}^{n+2}(X_3, Y)` vanish. -/
theorem precomp_mk₀_f_bijective_of_projective [Projective S.X₃] (Y : C) (n : ℕ) :
    Function.Bijective (Ext.precomp (Ext.mk₀ S.f) Y (zero_add (n + 1))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y x hx
    rw [Ext.eq_zero_of_projective z, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS Y x (n₁ := n + 2) (by lia)
      (Ext.eq_zero_of_projective _)

/-- *Injectivity of restriction along the quotient map*: if {lean}`S` is short exact, precomposition
with {lean}`S.g` is injective on $`\operatorname{Ext}^n(-, Y)` as soon as precomposition with
{lean}`S.f` is onto $`\operatorname{Ext}^{n-1}(X_1, Y)`: in degree zero because {lean}`S.g` is an
epimorphism, and in positive degree because the connecting map then vanishes. -/
theorem precomp_mk₀_g_injective (Y : C) {n : ℕ}
    (h : ∀ m, m + 1 = n → Function.Surjective ((Ext.mk₀ S.f).precomp Y (zero_add m))) :
    Function.Injective ((Ext.mk₀ S.g).precomp Y (zero_add n)) := by
  cases n with
  | zero =>
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x hx (add_comm 1 n)
    obtain ⟨z, rfl⟩ := h n rfl y
    simp

/-- *Extension along a monomorphism with orthogonal cokernel*: if {lean}`S` is short exact and
$`\operatorname{Ext}^1(X_3, Y) = 0`, every morphism {lean}`S.X₁ ⟶ Y` extends along {lean}`S.f`. -/
lemma exists_f_comp_eq_of_ext_eq_zero {Y : C} (h : ∀ x : Ext.{w} S.X₃ Y 1, x = 0)
    (ψ : S.X₁ ⟶ Y) : ∃ g : S.X₂ ⟶ Y, S.f ≫ g = ψ := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ ψ) (n₁ := 1) rfl (h _)
  refine ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact hx

/-- *Extension along a monomorphism kills $`\operatorname{Ext}^1` of the cokernel*: if {lean}`S` is
short exact with projective middle term and every morphism {lean}`S.X₁ ⟶ Y` extends along
{lean}`S.f`, then $`\operatorname{Ext}^1(X_3, Y) = 0`. This is the converse of
{name}`exists_f_comp_eq_of_ext_eq_zero`. -/
lemma ext_eq_zero_of_exists_f_comp_eq [Projective S.X₂] {Y : C}
    (h : ∀ φ : S.X₁ ⟶ Y, ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = φ) (x : Ext.{w} S.X₃ Y 1) : x = 0 := by
  have := (Ext.one_subsingleton_iff_of_projective Y S hS inferInstance).2 fun x₁ ↦ by
    obtain ⟨ψ, hψ⟩ := h (Ext.addEquiv₀ x₁)
    refine ⟨Ext.mk₀ ψ, ?_⟩
    -- `Ext.precomp` is an abbreviation for composition, with no simp lemma for its application.
    change (Ext.mk₀ S.f).comp (Ext.mk₀ ψ) (add_zero 0) = x₁
    rw [Ext.mk₀_comp_mk₀, hψ, Ext.mk₀_addEquiv₀_apply]
  exact Subsingleton.elim _ _

/-- The contravariant long exact sequence in $`\operatorname{Ext}(-, F)` induced by a short exact
sequence {lean}`hS` in an abelian category with {name}`HasExt`. -/
@[expose] noncomputable def extContravariantLongExactSeq (F : C) : TauCeti.LongExactSeq where
  A n := Ext.{w} S.X₃ F n
  B n := Ext.{w} S.X₂ F n
  C n := Ext.{w} S.X₁ F n
  f n := (Ext.mk₀ S.g).precomp F (zero_add n)
  g n := (Ext.mk₀ S.f).precomp F (zero_add n)
  δ n := hS.extClass.precomp F (add_comm 1 n)
  exact_f_g n := TauCeti.exact_precomp hS F n
  exact_g_delta n := TauCeti.exact_precomp₁ hS F n (n + 1) (add_comm 1 n)
  exact_delta_f n := TauCeti.exact_precomp₃ hS F n (n + 1) (add_comm 1 n)
  injective_f := have := hS.epi_g; Ext.precomp_mk₀_injective_of_epi F S.g

/-- The {name}`f` map of {name}`extContravariantLongExactSeq` is precomposition with
{lean}`Ext.mk₀ S.g`. -/
@[simp]
lemma extContravariantLongExactSeq_f (F : C) (n : ℕ) (x : Ext.{w} S.X₃ F n) :
    (hS.extContravariantLongExactSeq F).f n x = (Ext.mk₀ S.g).comp x (zero_add n) :=
  rfl

/-- The {name}`g` map of {name}`extContravariantLongExactSeq` is precomposition with
{lean}`Ext.mk₀ S.f`. -/
@[simp]
lemma extContravariantLongExactSeq_g (F : C) (n : ℕ) (x : Ext.{w} S.X₂ F n) :
    (hS.extContravariantLongExactSeq F).g n x = (Ext.mk₀ S.f).comp x (zero_add n) :=
  rfl

/-- The connecting map {name}`δ` of {name}`extContravariantLongExactSeq` is precomposition by
{lean}`hS.extClass`. -/
@[simp]
lemma extContravariantLongExactSeq_δ (F : C) (n : ℕ) (x : Ext.{w} S.X₁ F n) :
    (hS.extContravariantLongExactSeq F).δ n x = hS.extClass.comp x (add_comm 1 n) :=
  rfl

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A morphism $`\varphi : S_1 \longrightarrow S_2` of short exact sequences, with
$`\operatorname{Ext}^{j+1}(P, -)` of {lean}`S₁.X₂` and $`\operatorname{Ext}^{j+1}(P, -)` of
{lean}`S₂.X₂` trivial, induces a bijection
$`\operatorname{Ext}^{j+1}(P, S_1.X_1) \to \operatorname{Ext}^{j+1}(P, S_2.X_1)` as soon as
{lean}`(Ext.mk₀ φ.τ₂).postcomp P (add_zero j)` is surjective and
{lean}`(Ext.mk₀ φ.τ₃).postcomp P (add_zero j)` is bijective (right-exact case of the five lemma for
the long exact {name}`Ext` sequences). -/
theorem postcomp_mk₀_τ₁_bijective {S₁ S₂ : ShortComplex C}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (P : C) (j : ℕ)
    [Subsingleton (Ext.{w} P S₁.X₂ (j + 1))] [Subsingleton (Ext.{w} P S₂.X₂ (j + 1))]
    (hτ₂ : Function.Surjective ((Ext.mk₀ φ.τ₂).postcomp P (add_zero j) :
      Ext.{w} P S₁.X₂ j →+ Ext.{w} P S₂.X₂ j))
    (hτ₃ : Function.Bijective ((Ext.mk₀ φ.τ₃).postcomp P (add_zero j) :
      Ext.{w} P S₁.X₃ j →+ Ext.{w} P S₂.X₃ j)) :
    Function.Bijective ((Ext.mk₀ φ.τ₁).postcomp P (add_zero (j + 1)) :
      Ext.{w} P S₁.X₁ (j + 1) →+ Ext.{w} P S₂.X₁ (j + 1)) := by
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (AddMonoidHom.ext fun y ↦ ?_) (AddMonoidHom.ext fun y ↦ ?_)
    (TauCeti.exact_postcomp₃ hS₁ P j (j + 1) rfl) (TauCeti.exact_postcomp₃ hS₂ P j (j + 1) rfl)
    hτ₂ hτ₃ (fun x ↦ Ext.covariant_sequence_exact₁ _ hS₁ x (Subsingleton.elim _ _) rfl)
    (fun x ↦ Ext.covariant_sequence_exact₁ _ hS₂ x (Subsingleton.elim _ _) rfl)
  · simp [φ.comm₂₃]
  · simp [ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ]

end CategoryTheory.ShortComplex.ShortExact

namespace DerivedCategory

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]

/-- If $`\operatorname{Ext}^n(X, Y) = 0`, there are no nonzero morphisms from {lean}`X` placed in
degree {lean}`n` to {lean}`Y` placed in degree zero. -/
lemma singleFunctor_hom_eq_zero_of_ext {X Y : C} {n : ℕ} (h : ∀ e : Ext.{w} X Y n, e = 0)
    (f : (singleFunctor C n).obj X ⟶ (singleFunctor C 0).obj Y) : f = 0 := by
  -- Shifting by `n` turns `f` into a morphism `X ⟶ Y⟦n⟧`, which is the image of an `Ext` class.
  apply (shiftFunctor (DerivedCategory C) (n : ℤ)).map_injective
  obtain ⟨e, he⟩ := Ext.homEquiv.surjective
    (((singleFunctors C).shiftIso (n : ℤ) 0 n (add_zero _)).inv.app X ≫
      (shiftFunctor (DerivedCategory C) (n : ℤ)).map f)
  rw [h e, ← Ext.hom, Ext.zero_hom] at he
  rw [Functor.map_zero, ← cancel_epi (((singleFunctors C).shiftIso (n : ℤ) 0 n
    (add_zero _)).inv.app X), ← he, comp_zero]

end DerivedCategory
