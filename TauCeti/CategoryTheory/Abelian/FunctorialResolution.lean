/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The resolution of a natural monomorphism into an endofunctor

Let $`C` be a category with cokernels, $`G : C \to C` a functor and $`\iota : 𝟭 C \longrightarrow G`
a natural transformation. Iterating $`\iota` on cokernels gives a cochain complex, functorial in
$`X : C`, $`G(X) \longrightarrow G(Z^1(X)) \longrightarrow G(Z^2(X)) \longrightarrow \cdots`,
augmented by $`\iota_X : X \longrightarrow G X`. Here $`Z^0 X = X`,
$`Z^{n+1}(X) = \operatorname{coker}(\iota : Z^n(X) \longrightarrow G(Z^n(X)))`
({forward}`CategoryTheory.NatTrans.cosyzygyFunctor`), and the differential
$`G(Z^n(X)) \longrightarrow G(Z^{n+1}(X))` is the cokernel projection followed by $`\iota`.

When $`C` is abelian and every component of $`\iota` is a monomorphism, this complex is a resolution
of $`X`: the augmentation from $`X` placed in degree $`0` is a quasi-isomorphism
({forward}`CategoryTheory.NatTrans.quasiIso_toResolution_app`). This is the construction of a
canonical resolution from a functorial embedding: for $`\iota` the embedding of a sheaf into its
sheaf of discontinuous sections it is the Godement resolution, whose terms are flasque. Unlike the
injective resolutions of
{name (scope := "Mathlib.CategoryTheory.Abelian.Injective.Resolution")}`CategoryTheory.InjectiveResolution.of`,
which choose an injective object under each cokernel, it is a functor from $`C` to
{name}`CochainComplex` $`C` $`\mathbb{N}` on the nose.

## Main definitions

* {forward}`CategoryTheory.NatTrans.cokernelFunctor` ι: the functor
  $`X \mapsto \operatorname{coker}(\iota_X)`.
* {forward}`CategoryTheory.NatTrans.cosyzygyFunctor` ι $`n`: its $`n`-th iterate $`X \mapsto Z^n X`,
  the cosyzygies.
* {forward}`CategoryTheory.NatTrans.resolution` ι: the complex
  $`G(X) \longrightarrow G(Z^1(X)) \longrightarrow G(Z^2(X)) \longrightarrow \cdots`.
* {forward}`CategoryTheory.NatTrans.toResolution` ι: its augmentation, from $`X` placed in degree
  $`0`.

## Main results

* {forward}`CategoryTheory.NatTrans.resolution_obj_exactAt_succ`: the complex is exact in positive
  degrees.
* {forward}`CategoryTheory.NatTrans.quasiIso_toResolution_app`: the augmentation is a
  quasi-isomorphism.

## References

* R. Godement, _Topologie algébrique et théorie des faisceaux_, Chapitre II, §4.3.
* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C]

section Construction

variable [HasZeroMorphisms C] [HasCokernels C] {G : C ⥤ C} (ι : 𝟭 C ⟶ G)

/-- The functor $`X \mapsto \operatorname{coker}(\iota_X : X \longrightarrow G(X))` for a natural
transformation $`\iota : 𝟭 C \longrightarrow G`. -/
@[expose, simps, implicit_reducible]
noncomputable def cokernelFunctor : C ⥤ C where
  obj X := cokernel (ι.app X)
  map f := cokernel.map (ι.app _) (ι.app _) f (G.map f) (ι.naturality f)

/-- The cokernel projections $`G(X) \longrightarrow \operatorname{coker}(\iota_X)`, as a natural
transformation. -/
noncomputable def toCokernelFunctor : G ⟶ ι.cokernelFunctor where
  app X := cokernel.π (ι.app X)
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

@[simp]
theorem toCokernelFunctor_app (X : C) : ι.toCokernelFunctor.app X = cokernel.π (ι.app X) := by
  simp [toCokernelFunctor]

/-- The $`n`-th iterate $`X \mapsto Z^n X` of {lean}`cokernelFunctor ι`, with $`Z^0 X = X` and
$`Z^{n+1}(X) = \operatorname{coker}(\iota : Z^n(X) \longrightarrow G(Z^n(X)))`: the cosyzygies of
the resolution {lean}`ι.resolution`. -/
@[expose, implicit_reducible]
noncomputable def cosyzygyFunctor : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => cosyzygyFunctor n ⋙ ι.cokernelFunctor

theorem cosyzygyFunctor_zero : ι.cosyzygyFunctor 0 = 𝟭 C :=
  (rfl)

@[simp]
theorem cosyzygyFunctor_zero_obj (X : C) : (ι.cosyzygyFunctor 0).obj X = X :=
  (rfl)

@[simp]
theorem cosyzygyFunctor_zero_map {X Y : C} (f : X ⟶ Y) : (ι.cosyzygyFunctor 0).map f = f :=
  (rfl)

theorem cosyzygyFunctor_succ (n : ℕ) :
    ι.cosyzygyFunctor (n + 1) = ι.cosyzygyFunctor n ⋙ ι.cokernelFunctor :=
  (rfl)

theorem cosyzygyFunctor_succ_obj (n : ℕ) (X : C) :
    (ι.cosyzygyFunctor (n + 1)).obj X = cokernel (ι.app ((ι.cosyzygyFunctor n).obj X)) :=
  (rfl)

theorem cosyzygyFunctor_succ_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (ι.cosyzygyFunctor (n + 1)).map f = ι.cokernelFunctor.map ((ι.cosyzygyFunctor n).map f) :=
  (rfl)

/-- The differential $`G(Z^n(X)) \longrightarrow G(Z^{n+1}(X))` of {lean}`resolution ι`, natural in
$`X`: the cokernel projection $`G(Z^n(X)) \longrightarrow Z^{n+1}(X)` followed by {lean}`ι`. -/
noncomputable def resolutionD (n : ℕ) :
    ι.cosyzygyFunctor n ⋙ G ⟶ ι.cosyzygyFunctor (n + 1) ⋙ G :=
  Functor.whiskerLeft (ι.cosyzygyFunctor n)
    (ι.toCokernelFunctor ≫ Functor.whiskerLeft ι.cokernelFunctor ι)

@[simp]
theorem resolutionD_app (n : ℕ) (X : C) :
    (ι.resolutionD n).app X =
      cokernel.π (ι.app ((ι.cosyzygyFunctor n).obj X)) ≫
        ι.app ((ι.cosyzygyFunctor (n + 1)).obj X) := by
  unfold resolutionD
  rfl

@[reassoc]
theorem resolutionD_app_comp_resolutionD_app (n : ℕ) (X : C) :
    (ι.resolutionD n).app X ≫ (ι.resolutionD (n + 1)).app X = 0 := by
  simp [resolutionD_app]

/-- The complex $`G(X) \longrightarrow G(Z^1(X)) \longrightarrow G(Z^2(X)) \longrightarrow \cdots`
obtained by iterating $`\iota : 𝟭 C \longrightarrow G` on cokernels, as a functor of $`X`. Its
degree $`n` term is $`G(Z^n(X))` ({forward}`resolution_obj_X`) and its differentials are the
cokernel projections followed by {lean}`ι` ({forward}`resolution_obj_d`). -/
@[expose, implicit_reducible]
noncomputable def resolution : C ⥤ CochainComplex C ℕ where
  obj X := CochainComplex.of (fun n ↦ G.obj ((ι.cosyzygyFunctor n).obj X))
    (fun n ↦ (ι.resolutionD n).app X) (fun n ↦ ι.resolutionD_app_comp_resolutionD_app n X)
  map f := CochainComplex.ofHom (fun n ↦ G.map ((ι.cosyzygyFunctor n).map f))
    (fun n ↦ by simpa using ((ι.resolutionD n).naturality f).symm)

@[simp]
theorem resolution_obj_X (X : C) (n : ℕ) :
    (ι.resolution.obj X).X n = G.obj ((ι.cosyzygyFunctor n).obj X) :=
  (rfl)

@[simp]
theorem resolution_obj_d (X : C) (n : ℕ) :
    (ι.resolution.obj X).d n (n + 1) = (ι.resolutionD n).app X :=
  CochainComplex.of_d _ (fun n ↦ (ι.resolutionD n).app X) n

@[simp]
theorem resolution_map_f {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (ι.resolution.map f).f n = G.map ((ι.cosyzygyFunctor n).map f) :=
  (rfl)

/-- The augmentation $`\iota_X : X \longrightarrow G X` composes to zero with the first differential
of {lean}`resolution ι`. -/
@[reassoc]
theorem app_comp_resolution_obj_d_zero_one (X : C) :
    ι.app X ≫ (ι.resolution.obj X).d 0 1 = 0 := by
  rw [resolution_obj_d, resolutionD_app]
  exact (cokernel.condition_assoc (ι.app X) _).trans zero_comp

variable [HasZeroObject C]

/-- The augmentation of {lean}`resolution ι`: the morphism $`\iota_X : X \longrightarrow G X` from
$`X` placed in degree $`0`. -/
noncomputable def toResolution : CochainComplex.single₀ C ⟶ ι.resolution where
  app X := (CochainComplex.fromSingle₀Equiv _ X).symm
    ⟨ι.app X, ι.app_comp_resolution_obj_d_zero_one X⟩
  naturality X Y f := HomologicalComplex.from_single_hom_ext (by simpa using ι.naturality f)

@[simp]
theorem toResolution_app_f_zero (X : C) : (ι.toResolution.app X).f 0 = ι.app X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end Construction

section Preadditive

variable [Preadditive C] [HasCokernels C] {G : C ⥤ C} [G.Additive] (ι : 𝟭 C ⟶ G)

/-- Taking the cokernels of a natural transformation into an additive functor is additive. -/
instance additive_cokernelFunctor : ι.cokernelFunctor.Additive where
  map_add {X Y} f g := by
    rw [← cancel_epi (cokernel.π (ι.app X))]
    simp only [← ι.toCokernelFunctor_app, Preadditive.comp_add,
      ← ι.toCokernelFunctor.naturality, Functor.map_add, Preadditive.add_comp]

/-- Iterating the cokernel construction preserves additivity. -/
instance additive_cosyzygyFunctor (n : ℕ) : (ι.cosyzygyFunctor n).Additive := by
  induction n with
  | zero => rw [cosyzygyFunctor_zero]; infer_instance
  | succ n ih => rw [cosyzygyFunctor_succ]; infer_instance

/-- The functorial resolution of an additive endofunctor is additive. -/
instance additive_resolution : ι.resolution.Additive where
  map_add {X Y} f g := by
    ext1 n
    simp

end Preadditive

section Abelian

variable [Abelian C] {G : C ⥤ C} (ι : 𝟭 C ⟶ G) [∀ X, Mono (ι.app X)]

/-- The complex {lean}`resolution ι` is exact in positive degrees. -/
theorem resolution_obj_exactAt_succ (X : C) (n : ℕ) :
    (ι.resolution.obj X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  -- The complex `G (Zⁿ X) ⟶ G (Zⁿ⁺¹ X) ⟶ G (Zⁿ⁺² X)` has the same kernel at the middle as
  -- `G (Zⁿ X) ⟶ G (Zⁿ⁺¹ X) ⟶ Zⁿ⁺² X`, because `ι` is a monomorphism, and the second map of the
  -- latter is a cokernel of the first, because `G (Zⁿ X) ⟶ Zⁿ⁺¹ X` is an epimorphism.
  let Y := (ι.cosyzygyFunctor (n + 1)).obj X
  let α : ShortComplex.mk ((ι.resolutionD n).app X) (cokernel.π (ι.app Y))
        (by simp [Y, resolutionD_app]) ⟶ (ι.resolution.obj X).sc' n (n + 1) (n + 1 + 1) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := ι.app (cokernel (ι.app Y))
      comm₁₂ := (Category.id_comp _).trans
        ((ι.resolution_obj_d X n).trans (Category.comp_id _).symm)
      comm₂₃ := (Category.id_comp _).trans
        ((ι.resolution_obj_d X (n + 1)).trans (ι.resolutionD_app (n + 1) X)) }
  have : Epi α.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono α.τ₃ := ‹∀ X, Mono (ι.app X)› _
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_g_is_cokernel _
    (isCokernelEpiComp (cokernelIsCokernel (ι.app Y)) _ (resolutionD_app ι n X))

/-- The augmentation $`X \longrightarrow \operatorname{resolution}(\iota, X)` is a
quasi-isomorphism: {lean}`(resolution ι).obj X` is a resolution of {lean}`X`. -/
instance quasiIso_toResolution_app (X : C) : QuasiIso (ι.toResolution.app X) where
  quasiIsoAt n := by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff]
      refine (ShortComplex.quasiIso_iff_of_zeros _
        (((CochainComplex.single₀ C).obj X).shape 0 0 (by simp))
        ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 X 1
          (by simp)).eq_of_tgt _ _)
        ((ι.resolution.obj X).shape 0 0 (by simp))).2 ⟨?_, ?_⟩
      · -- The kernel of `G X ⟶ G (Z¹ X)` is the image of `ι_X`, because `ι` is a monomorphism.
        let α : ShortComplex.mk (ι.app X) (cokernel.π (ι.app X)) (cokernel.condition _) ⟶
            ShortComplex.mk ((ι.toResolution.app X).f 0) ((ι.resolution.obj X).d 0 1)
              (CochainComplex.fromSingle₀Equiv _ _ (ι.toResolution.app X)).property :=
          { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := ι.app (cokernel (ι.app X))
            comm₁₂ := (Category.id_comp _).trans
              ((ι.toResolution_app_f_zero X).trans (Category.comp_id _).symm)
            comm₂₃ := (Category.id_comp _).trans
              ((ι.resolution_obj_d X 0).trans (ι.resolutionD_app 0 X)) }
        have : Epi α.τ₁ := inferInstanceAs (Epi (𝟙 _))
        have : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono α.τ₃ := ‹∀ X, Mono (ι.app X)› _
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).1
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      · exact (ι.toResolution_app_f_zero X ▸ ‹∀ X, Mono (ι.app X)› X :
          Mono ((ι.toResolution.app X).f 0))
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact ι.resolution_obj_exactAt_succ X n
      · exact CochainComplex.exactAt_succ_single_obj _ _

end Abelian

end CategoryTheory.NatTrans
