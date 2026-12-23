/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a global section of a twisting sheaf

Let $`A` be an $`\mathbb{N}`-graded commutative ring. A global section $`s` of the twisting sheaf
$`\mathcal{O}(j)` on $`\operatorname{Proj} A` defines a morphism of sheaves of modules
$`\mathcal{O}(m) \longrightarrow \mathcal{O}(m + j)` for every $`m : \mathbb{Z}`, multiplying a
section over an open $`U` by the restriction of $`s` to $`U`
({forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection`). It is additive in $`s`, and
multiplying $`s` by a global function $`a` composes it with multiplication by $`a`. Taking
$`s = r / 1` for a homogeneous element $`r` of degree $`j` gives multiplication maps on the
cohomology of the twisting sheaves.

## Main definitions

* {forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection`: multiplication by a global section
  $`s` of $`\mathcal{O}(j)`, as a morphism $`\mathcal{O}(m) \longrightarrow \mathcal{O}(m + j)`.

## Main results

* {forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection_one`: multiplication by the unit
  section.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection_comp`: composition multiplies the
  sections.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection_add`:
  {forward (full := AlgebraicGeometry.Proj.twistingSheaf.mulSection)}`mulSection` is additive in the
  section.
* {forward}`AlgebraicGeometry.Proj.twistingSheaf.mulSection_smul`: multiplication by $`a \cdot s` is
  multiplication by $`s` followed by multiplication by the global function $`a`.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Proj.twistingSheaf

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Multiplication by a global section {lean}`s` of $`\mathcal{O}(j)`, as a morphism
$`\mathcal{O}(m) \longrightarrow \mathcal{O}(m + j)` of sheaves of modules on
$`\operatorname{Proj} A`: over every open it multiplies a section by the restriction of {lean}`s`.
-/
def mulSection (m : ℤ) {j : ℤ} (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    twistingSheaf 𝒜 m ⟶ twistingSheaf 𝒜 (m + j) where
  val.app U := ModuleCat.ofHom (X := (twistingSheaf 𝒜 m).val.obj U)
    (Y := (twistingSheaf 𝒜 (m + j)).val.obj U)
    ((mul 𝒜 U.unop m j).flip ((twistingSheaf 𝒜 j).presheaf.map U.unop.leTop.op s))
  val.naturality _ := rfl

/-- Over an open {lean}`U`, {lean}`mulSection m s` multiplies a section by the restriction of
{lean}`s` to {lean}`U`. -/
@[simp]
theorem mulSection_app (m : ℤ) {j : ℤ} (s : Γ(twistingSheaf 𝒜 j, ⊤)) (U : (Proj 𝒜).Opens)
    (t : Γ(twistingSheaf 𝒜 m, U)) :
    (mulSection m s).app U t =
      mul 𝒜 U m j t ((twistingSheaf 𝒜 j).presheaf.map U.leTop.op s) :=
  (rfl)

/-- Multiplication by a sum of global sections is the sum of the multiplications. -/
theorem mulSection_add (m : ℤ) {j : ℤ} (s s' : Γ(twistingSheaf 𝒜 j, ⊤)) :
    mulSection m (s + s') = mulSection m s + mulSection m s' := by
  ext U t x
  -- both sides are evaluated pointwise in the localizations
  change t.val x * (s.val ⟨x.val, trivial⟩ + s'.val ⟨x.val, trivial⟩) =
    t.val x * s.val ⟨x.val, trivial⟩ + t.val x * s'.val ⟨x.val, trivial⟩
  ring

/-- Multiplication by $`a \cdot s`, for a global function {lean}`a`, is multiplication by {lean}`s`
followed by multiplication by {lean}`a`. -/
theorem mulSection_smul (m : ℤ) {j : ℤ} (a : Γ(Proj 𝒜, ⊤)) (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    mulSection m (a • s) = mulSection m s ≫ (twistingSheaf 𝒜 (m + j)).globalSectionsSmul a := by
  ext U t x
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, mulSection_app,
    mulSection_app, twistingSheaf.smul_apply, mul_apply, mul_apply, res_apply, res_apply]
  -- restrictions of global functions and of global sections keep their values
  change t.val x * ((a.val ⟨x.val, trivial⟩).val * s.val ⟨x.val, trivial⟩) =
    (a.val ⟨x.val, trivial⟩).val * (t.val x * s.val ⟨x.val, trivial⟩)
  ring

/-- Transport between equal twists preserves the value of a section in every localization. -/
@[simp]
theorem eqToHom_app_val {m n : ℤ} (h : m = n) (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 m, U)) (x : U) :
    ((eqToHom (congrArg (twistingSheaf 𝒜) h)).app U s).val x = s.val x := by
  subst n
  rfl

/-- Multiplication by the degree-zero unit section is the identity, after identifying twists. -/
@[simp]
theorem mulSection_one (m : ℤ) :
    mulSection m (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤ 1) =
      eqToHom (congrArg (twistingSheaf 𝒜) (add_zero m).symm) := by
  ext U t x
  rw [eqToHom_app_val (𝒜 := 𝒜) (add_zero m).symm]
  simp only [mulSection_app, mul_apply, res_apply,
    Proj.sectionsLinearEquivTwistingSheafZero_apply_apply]
  -- The unit section takes the value one in each homogeneous localization.
  change t.val x * (1 : HomogeneousLocalization 𝒜 _).val = t.val x
  rw [HomogeneousLocalization.val_one, mul_one]

/-- Successive multiplication by two sections equals multiplication by their product, with
transport along associativity of the twist degrees. -/
theorem mulSection_comp (m : ℤ) {j k : ℤ}
    (s : Γ(twistingSheaf 𝒜 j, ⊤)) (t : Γ(twistingSheaf 𝒜 k, ⊤)) :
    mulSection m s ≫ mulSection (m + j) t =
      mulSection m (mul 𝒜 ⊤ j k s t) ≫
        eqToHom (congrArg (twistingSheaf 𝒜) (add_assoc m j k).symm) := by
  ext U v x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [eqToHom_app_val (𝒜 := 𝒜) (add_assoc m j k).symm]
  -- Restrictions retain values, and section multiplication is pointwise.
  change (v.val x * s.val ⟨x.val, trivial⟩) * t.val ⟨x.val, trivial⟩ =
    v.val x * (s.val ⟨x.val, trivial⟩ * t.val ⟨x.val, trivial⟩)
  exact mul_assoc _ _ _

end AlgebraicGeometry.Proj.twistingSheaf
