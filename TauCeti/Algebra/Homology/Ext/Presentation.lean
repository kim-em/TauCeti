/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.HomCokernel.Basic
public import TauCeti.Algebra.Homology.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.LinearAlgebra.Isomorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# Computing Ext¹ from a projective presentation

For a short exact sequence $`S : 0 \to P_1 \to P_0 \to M \to 0` with $`P_0` projective,
{forward (full := TauCeti.homCokernelEquivExt)}`homCokernelEquivExt` identifies the explicit
quotient $`\operatorname{Hom}(P_1, Y) / im(\operatorname{Hom}(P_0, Y))` with
$`\operatorname{Ext}^1(M, Y)`. The quotient is defined independently of derived categories in
{module}`TauCeti.CategoryTheory.Linear.HomCokernel.Basic`. The comparison is natural in $`Y` and
identifies the quotients obtained from any two projective presentations of $`M`. No projectivity of
$`P_1` is needed to compute degree one.

Mathlib's extension class defines the connecting morphism in the contravariant long exact Ext
sequence. For a projective middle term, this morphism is surjective with kernel the maps extending
to that term, giving the quotient identification. If all restrictions vanish, the connecting map is
bijective ({forward}`TauCeti.homBoundary_bijective`). The connecting map is also linear over the
endomorphisms of $`Y` ({forward}`TauCeti.homBoundaryEnd`). In higher degrees, composition with the
extension class of such a sequence is a bijection
$`\operatorname{Ext}^{n+1}(P_1, Y) \longrightarrow \operatorname{Ext}^{n+2}(M, Y)`
({forward}`TauCeti.precomp_extClass_bijective`). Its two halves transfer vanishing between
$`\operatorname{Ext}^{n+1}(P_1, Y)` and $`\operatorname{Ext}^{n+2}(M, Y)`
({forward}`CategoryTheory.ShortComplex.ShortExact.ext_X₃_eq_zero_of_ext_X₁_eq_zero` and
{forward}`CategoryTheory.ShortComplex.ShortExact.ext_X₁_eq_zero_of_ext_X₃_eq_zero`), and iterating
them along a chain of short exact sequences gives
{forward}`TauCeti.ext_X₃_eq_zero_of_forall_exists_f_comp_eq`. When $`P_1` is projective too, all of
$`\operatorname{Ext}^*(M, Y)` vanishes exactly when restriction
$`\operatorname{Hom}(P_0, Y) \to \operatorname{Hom}(P_1, Y)` is bijective
({forward}`CategoryTheory.ShortComplex.ShortExact.forall_subsingleton_ext_X₃_iff_bijective`).

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Sections 2.4--2.7.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S T : ShortComplex C}

section Ring

variable (R : Type t) [Ring R] [Linear R C] (hS : S.ShortExact) (Y : C)

/-- The connecting map $`\operatorname{Hom}(X_1, Y) \to \operatorname{Ext}^1(X_3, Y)` of a short
exact sequence. -/
noncomputable def homBoundary : (S.X₁ ⟶ Y) →ₗ[R] Ext.{w} S.X₃ Y 1 where
  toFun f := hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
  map_add' := by simp [Ext.mk₀_add]
  map_smul' := by simp [Ext.mk₀_smul]

/-- The Hom connecting map pushes the extension class forward along its argument. -/
@[simp]
theorem homBoundary_apply (f : S.X₁ ⟶ Y) :
    homBoundary R hS Y f = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) :=
  (rfl)

/-- The kernel of the connecting map consists exactly of maps extending to {lean}`S.X₂`. -/
theorem ker_homBoundary :
    (homBoundary R hS Y).ker = (Linear.leftComp R Y S.f).range := by
  ext f
  simp only [LinearMap.mem_ker, homBoundary_apply, LinearMap.mem_range,
    Linear.leftComp_apply]
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) rfl hf
    refine ⟨Ext.linearEquiv₀ (R := R) g, ?_⟩
    apply (Ext.mk₀_bijective _ _).1
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
    exact hg
  · rintro ⟨g, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc (Ext.mk₀ g)

/-- If the middle term is projective, every extension class is a Hom boundary. -/
theorem homBoundary_surjective [Projective S.X₂] :
    Function.Surjective (homBoundary R hS Y) := by
  intro e
  obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ hS Y e (n₀ := 0)
    (Ext.eq_zero_of_projective _) rfl
  exact ⟨Ext.linearEquiv₀ (R := R) f, by simpa using hf⟩

/-- For a projective middle term, the boundary is bijective if every map to {lean}`Y`
restricts to zero on the first term. -/
theorem homBoundary_bijective [Projective S.X₂] (h : ∀ g : S.X₂ ⟶ Y, S.f ≫ g = 0) :
    Function.Bijective (homBoundary R hS Y) := by
  refine ⟨?_, homBoundary_surjective R hS Y⟩
  rw [← LinearMap.ker_eq_bot, ker_homBoundary, eq_bot_iff]
  rintro _ ⟨g, rfl⟩
  exact h g

/-- The Hom cokernel of a projective presentation computes $`\operatorname{Ext}^1` as an
{lean}`R`-module. -/
noncomputable def homCokernelEquivExt [Projective S.X₂] :
    HomCokernel R S.f Y ≃ₗ[R] Ext.{w} S.X₃ Y 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_homBoundary R hS Y).symm).trans
    ((homBoundary R hS Y).quotKerEquivOfSurjective (homBoundary_surjective R hS Y))

/-- The comparison sends the class of a map to the corresponding pushout extension class. -/
@[simp]
theorem homCokernelEquivExt_mk [Projective S.X₂] (f : S.X₁ ⟶ Y) :
    homCokernelEquivExt R hS Y (Submodule.Quotient.mk f) =
      hS.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  simp [homCokernelEquivExt]

/-- Under the inverse comparison, a pushout extension is represented by its defining map. -/
@[simp]
theorem homCokernelEquivExt_symm_comp_mk₀ [Projective S.X₂] (f : S.X₁ ⟶ Y) :
    (homCokernelEquivExt R hS Y).symm
        (hS.extClass.comp (Ext.mk₀ f) (add_zero 1)) = Submodule.Quotient.mk f := by
  rw [← homCokernelEquivExt_mk R hS Y, LinearEquiv.symm_apply_apply]

variable {Y}

/-- The Hom-cokernel computation of $`\operatorname{Ext}^1` is natural in the target object. -/
@[simp]
theorem homCokernelEquivExt_naturality [Projective S.X₂] {Z : C} (g : Y ⟶ Z)
    (x : HomCokernel R S.f Y) :
    homCokernelEquivExt R hS Z (HomCokernel.map R S.f g x) =
      (homCokernelEquivExt R hS Y x).comp (Ext.mk₀ g) (add_zero 1) := by
  induction x using Submodule.Quotient.induction_on with
  | _ f => simp

variable (Y)

/-- Projective presentations of isomorphic objects give canonically equivalent Hom cokernels.
The comparison identifies the extension classes represented in the two presentations. -/
noncomputable def homCokernelEquiv (hT : T.ShortExact) [Projective S.X₂] [Projective T.X₂]
    (e : S.X₃ ≅ T.X₃) : HomCokernel R S.f Y ≃ₗ[R] HomCokernel R T.f Y :=
  (homCokernelEquivExt R hS Y).trans <|
    (extLinearEquivOfIso R e (Iso.refl Y) 1).trans (homCokernelEquivExt R hT Y).symm

/-- Comparing presentations preserves their extension classes, after transport along {lean}`e`. -/
@[simp]
theorem homCokernelEquivExt_homCokernelEquiv (hT : T.ShortExact)
    [Projective S.X₂] [Projective T.X₂] (e : S.X₃ ≅ T.X₃) (x : HomCokernel R S.f Y) :
    homCokernelEquivExt R hT Y (homCokernelEquiv R hS Y hT e x) =
      (Ext.mk₀ e.inv).comp (homCokernelEquivExt R hS Y x) (zero_add 1) := by
  simp [homCokernelEquiv]

variable {Y} in
/-- Presentation comparisons are natural in the target object. -/
@[simp]
theorem homCokernelEquiv_naturality (hT : T.ShortExact) [Projective S.X₂] [Projective T.X₂]
    (e : S.X₃ ≅ T.X₃) {Z : C} (g : Y ⟶ Z) (x : HomCokernel R S.f Y) :
    homCokernelEquiv R hS Z hT e (HomCokernel.map R S.f g x) =
      HomCokernel.map R T.f g (homCokernelEquiv R hS Y hT e x) := by
  apply (homCokernelEquivExt R hT Z).injective
  simp

/-- Comparing a presentation with itself induces the identity on its Hom cokernel. -/
@[simp]
theorem homCokernelEquiv_refl [Projective S.X₂] :
    homCokernelEquiv R hS Y hS (Iso.refl S.X₃) = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro x
  apply (homCokernelEquivExt R hS Y).injective
  simp

/-- Reversing the isomorphism of resolved objects reverses the presentation comparison. -/
@[simp]
theorem homCokernelEquiv_symm (hT : T.ShortExact) [Projective S.X₂] [Projective T.X₂]
    (e : S.X₃ ≅ T.X₃) :
    (homCokernelEquiv R hS Y hT e).symm = homCokernelEquiv R hT Y hS e.symm := by
  apply LinearEquiv.ext
  intro x
  apply (homCokernelEquivExt R hS Y).injective
  apply (extLinearEquivOfIso R e (Iso.refl Y) 1).injective
  simp only [extLinearEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id]
  rw [← homCokernelEquivExt_homCokernelEquiv R hS Y hT e]
  simp

/-- Presentation comparisons compose according to the isomorphisms of resolved objects. -/
@[simp]
theorem homCokernelEquiv_trans {U : ShortComplex C} (hT : T.ShortExact) (hU : U.ShortExact)
    [Projective S.X₂] [Projective T.X₂] [Projective U.X₂]
    (e : S.X₃ ≅ T.X₃) (f : T.X₃ ≅ U.X₃) :
    (homCokernelEquiv R hS Y hT e).trans (homCokernelEquiv R hT Y hU f) =
      homCokernelEquiv R hS Y hU (e ≪≫ f) := by
  apply LinearEquiv.ext
  intro x
  apply (homCokernelEquivExt R hU Y).injective
  simp

end Ring

section End

variable (hS : S.ShortExact) (Y : C)

/-- The connecting map $`\operatorname{Hom}(X_1, Y) \to \operatorname{Ext}^1(X_3, Y)` of a short
exact sequence is linear over the endomorphisms of {lean}`Y`. -/
noncomputable def homBoundaryEnd : (S.X₁ ⟶ Y) →ₗ[End Y] Ext.{w} S.X₃ Y 1 where
  toFun f := hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
  map_add' f g := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' r f := by rw [Ext.mk₀_end_smul, Ext.comp_end_smul, RingHom.id_apply]

/-- The connecting map pushes the extension class forward along its argument. -/
@[simp]
theorem homBoundaryEnd_apply (f : S.X₁ ⟶ Y) :
    homBoundaryEnd hS Y f = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) :=
  (rfl)

/-- The kernel of the connecting map consists exactly of the maps extending to {lean}`S.X₂`. -/
theorem exact_comp_homBoundaryEnd :
    Function.Exact (fun g : S.X₂ ⟶ Y ↦ S.f ≫ g) (homBoundaryEnd hS Y) := by
  intro f
  have h : homBoundary ℤ hS Y f = 0 ↔ f ∈ (Linear.leftComp ℤ Y S.f).range :=
    SetLike.ext_iff.mp (ker_homBoundary ℤ hS Y) f
  rw [homBoundary_apply, LinearMap.mem_range] at h
  simpa only [homBoundaryEnd_apply, Set.mem_range, Linear.leftComp_apply] using h

/-- If the middle term is projective, every degree-one class is a boundary. -/
theorem homBoundaryEnd_surjective [Projective S.X₂] :
    Function.Surjective (homBoundaryEnd hS Y) := fun e ↦
  (homBoundary_surjective ℤ hS Y e).imp fun f hf ↦ (homBoundary_apply ℤ hS Y f).symm.trans hf

end End

/-- *Dimension shifting against a projective middle term*: if {lean}`S` is short exact with
{lean}`S.X₂` projective, composition with the extension class is a bijection
{lean}`Ext.{w} S.X₁ Y (n + 1) → Ext.{w} S.X₃ Y (n + 2)`. -/
theorem precomp_extClass_bijective (hS : S.ShortExact) [Projective S.X₂] (Y : C) (n : ℕ) :
    Function.Bijective (Ext.precomp hS.extClass Y (show 1 + (n + 1) = n + 2 by lia)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x (n₁ := n + 2) (by lia) hx
    rw [Ext.eq_zero_of_projective y, Ext.comp_zero]
  · obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y e (Ext.eq_zero_of_projective _)
      (n₀ := n + 1) (by lia)
    exact ⟨x, rfl⟩

end TauCeti

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}

/-- *Dimension shifting to the cokernel*: if {lean}`S` is short exact with projective middle term,
then $`\operatorname{Ext}^{n+2}(X_3, Y) = 0` as soon as $`\operatorname{Ext}^{n+1}(X_1, Y) = 0`. -/
theorem ext_X₃_eq_zero_of_ext_X₁_eq_zero (hS : S.ShortExact) [Projective S.X₂] {Y : C} {n : ℕ}
    (h : ∀ x : Ext.{w} S.X₁ Y (n + 1), x = 0) (e : Ext.{w} S.X₃ Y (n + 2)) : e = 0 := by
  obtain ⟨x, rfl⟩ := (TauCeti.precomp_extClass_bijective hS Y n).2 e
  rw [h x, map_zero]

/-- *Dimension shifting to the kernel*: if {lean}`S` is short exact with projective middle term,
then $`\operatorname{Ext}^{n+1}(X_1, Y) = 0` as soon as $`\operatorname{Ext}^{n+2}(X_3, Y) = 0`. -/
theorem ext_X₁_eq_zero_of_ext_X₃_eq_zero (hS : S.ShortExact) [Projective S.X₂] {Y : C} {n : ℕ}
    (h : ∀ e : Ext.{w} S.X₃ Y (n + 2), e = 0) (x : Ext.{w} S.X₁ Y (n + 1)) : x = 0 :=
  (TauCeti.precomp_extClass_bijective hS Y n).1 (by rw [h (Ext.precomp _ _ _ x), map_zero])

/-- *{name}`Ext` out of an object with a projective resolution of length one.* Let {lean}`S` be
short exact with {lean}`S.X₁` and {lean}`S.X₂` projective. Then every
$`\operatorname{Ext}^n(X_3, Y)` vanishes exactly when restriction along {lean}`S.f` is a bijection
$`\operatorname{Hom}(X_2, Y) \to \operatorname{Hom}(X_1, Y)`: its kernel is
$`\operatorname{Hom}(X_3, Y)`, its cokernel is $`\operatorname{Ext}^1(X_3, Y)`, and
$`\operatorname{Ext}^{n+2}(X_3, Y) = 0`. -/
theorem forall_subsingleton_ext_X₃_iff_bijective (hS : S.ShortExact) [Projective S.X₁]
    [Projective S.X₂] (Y : C) :
    (∀ n, Subsingleton (Ext.{w} S.X₃ Y n)) ↔ Function.Bijective fun φ : S.X₂ ⟶ Y ↦ S.f ≫ φ := by
  have := hS.epi_g
  have h₀ : Subsingleton (Ext.{w} S.X₃ Y 0) ↔ Function.Injective fun φ : S.X₂ ⟶ Y ↦ S.f ≫ φ := by
    rw [Ext.homEquiv₀.subsingleton_congr]
    refine ⟨fun _ φ₁ φ₂ h ↦ ?_, fun h ↦ ⟨fun ψ₁ ψ₂ ↦ ?_⟩⟩
    · obtain ⟨ψ, hψ⟩ := Limits.CokernelCofork.IsColimit.desc' hS.gIsCokernel (φ₁ - φ₂)
        (by simpa [Preadditive.comp_sub, sub_eq_zero] using h)
      rw [← sub_eq_zero, ← hψ, Subsingleton.elim (α := S.X₃ ⟶ Y) ψ 0, Limits.comp_zero]
    · rw [← cancel_epi S.g]
      exact h (by simp only [S.zero_assoc, Limits.zero_comp])
  have h₁ : Subsingleton (Ext.{w} S.X₃ Y 1) ↔ Function.Surjective fun φ : S.X₂ ⟶ Y ↦ S.f ≫ φ := by
    have hcomm : (Ext.mk₀ S.f).precomp Y (add_zero 0) ∘ Ext.mk₀ =
        Ext.mk₀ ∘ fun φ : S.X₂ ⟶ Y ↦ S.f ≫ φ :=
      funext fun φ ↦ Ext.mk₀_comp_mk₀ S.f φ
    rw [Ext.one_subsingleton_iff_of_projective Y S hS ‹_›,
      ← Function.Surjective.of_comp_iff _ (Ext.mk₀_bijective _ _).surjective, hcomm,
      Function.Surjective.of_comp_iff' (Ext.mk₀_bijective _ _)]
  refine ⟨fun h ↦ ⟨h₀.1 (h 0), h₁.1 (h 1)⟩, fun ⟨hi, hs⟩ n ↦ ?_⟩
  match n with
  | 0 => exact h₀.2 hi
  | 1 => exact h₁.2 hs
  | n + 2 =>
    exact ⟨fun x y ↦ by
      rw [hS.ext_X₃_eq_zero_of_ext_X₁_eq_zero Ext.eq_zero_of_projective x,
        hS.ext_X₃_eq_zero_of_ext_X₁_eq_zero Ext.eq_zero_of_projective y]⟩

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- *{name}`Ext` vanishing along a chain of short exact sequences.* Let $`S_m`, for
$`m : \mathbb{Z}`, be short exact sequences with projective middle terms, with
$`X_3(S_m) \cong X_1(S_{m+1})`, such that every morphism $`X_1(S_m) \longrightarrow Y` extends along
the first map $`f` of $`S_m`. Then $`\operatorname{Ext}^{n+1}(X_3(S_m), Y) = 0` for all {lean}`m`
and {lean}`n`: in degree one by
{name}`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`, and in higher
degrees by dimension shifting along $`S_m`. The cycles of a totally acyclic complex are the main
example. -/
theorem ext_X₃_eq_zero_of_forall_exists_f_comp_eq {S : ℤ → ShortComplex C}
    (hS : ∀ m, (S m).ShortExact) [∀ m, Projective (S m).X₂]
    (e : ∀ m, (S m).X₃ ≅ (S (m + 1)).X₁) {Y : C}
    (h : ∀ m (φ : (S m).X₁ ⟶ Y), ∃ ψ : (S m).X₂ ⟶ Y, (S m).f ≫ ψ = φ) (n : ℕ) (m : ℤ)
    (x : Ext.{w} (S m).X₃ Y (n + 1)) : x = 0 := by
  induction n generalizing m with
  | zero => exact (hS m).ext_eq_zero_of_exists_f_comp_eq (h m) x
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    exact (hS (k + 1)).ext_X₃_eq_zero_of_ext_X₁_eq_zero (ext_eq_zero_of_iso (e k).symm (ih k)) x

end TauCeti
