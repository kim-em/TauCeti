/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections cut out by ideal sheaves

Let $`f : X \longrightarrow S` be a morphism of schemes. A section $`s` of $`f` which is a closed
immersion, for instance any section of a separated morphism, is determined by its ideal sheaf
{name}`AlgebraicGeometry.Scheme.Hom.ker` of $`s`: a second section $`t` of $`f` with
$`\ker(s) \le \ker(t)` is equal to $`s`. Conversely, an ideal sheaf $`I` on $`X` is the ideal sheaf
of a section of a separated morphism $`f` exactly when its closed subscheme $`V(I)` maps
isomorphically to $`S`, and the section is then the inverse of $`V(I) \longrightarrow S` followed by
the inclusion $`V(I) \longrightarrow X`.

On a relative curve, this is how a relative effective Cartier divisor of degree one is the divisor
of a unique section.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.ker_le_ker_iff_of_comp_eq_id`: a section of $`f` which is a
  closed immersion is determined by its ideal sheaf;
* {forward}`AlgebraicGeometry.Scheme.Hom.ker_eq_ker_iff_of_comp_eq_id`: two sections of a separated
  morphism are equal exactly when their ideal sheaves are;
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.sectionOfIsIso`: the section cut out by an ideal
  sheaf whose closed subscheme maps isomorphically to $`S`, characterised by
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.eq_sectionOfIsIso_iff`;
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isIso_subschemeι_comp_iff`: an ideal sheaf is
  the ideal sheaf of a section of a separated morphism $`f` exactly when its closed subscheme maps
  isomorphically to the base;
* {forward}`TauCeti.prodKerSection`: the canonical lift of each $`x i : S \longrightarrow X` in a
  finite family to the closed subscheme cut out by $`\prod_k \ker(x(k))`;
* {forward}`TauCeti.isFinite_prod_ker_finset` and {forward}`TauCeti.isFinite_prod_ker`: for a
  separated morphism locally of finite type, the closed subscheme cut out by a finite product of
  section kernels is finite over the base.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

namespace Scheme.Hom

/-- *A closed-immersion section is determined by its ideal sheaf.* If {lean}`s` and {lean}`t` are
sections of $`f : X \longrightarrow S` and {lean}`s` is a closed immersion, then the ideal sheaf of
{lean}`s` is contained in that of {lean}`t` exactly when $`s = t`. -/
theorem ker_le_ker_iff_of_comp_eq_id (s t : S ⟶ X) {f : X ⟶ S} [IsClosedImmersion s]
    (hs : s ≫ f = 𝟙 S) (ht : t ≫ f = 𝟙 S) : s.ker ≤ t.ker ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  -- `t` factors through the closed immersion `s`, by an endomorphism of `S` that is then `𝟙 S`.
  have hl : IsClosedImmersion.lift s t h = 𝟙 S := by
    simpa [ht] using congr(IsClosedImmersion.lift s t h ≫ $hs).symm
  rw [← IsClosedImmersion.lift_fac s t h, hl, Category.id_comp]

/-- *Two sections of a separated morphism are equal exactly when their ideal sheaves are.* -/
theorem ker_eq_ker_iff_of_comp_eq_id (s t : S ⟶ X) {f : X ⟶ S} [IsSeparated f] (hs : s ≫ f = 𝟙 S)
    (ht : t ≫ f = 𝟙 S) : s.ker = t.ker ↔ s = t := by
  have := s.isClosedImmersion_of_comp_eq_id hs
  exact ⟨fun h ↦ (s.ker_le_ker_iff_of_comp_eq_id t hs ht).mp h.le, congrArg _⟩

/-- The closed subscheme cut out by a closed-immersion section {lean}`s` of
$`f : X \longrightarrow S` maps isomorphically to {lean}`S`. -/
theorem isIso_ker_subschemeι_comp (s : S ⟶ X) {f : X ⟶ S} [IsClosedImmersion s] (hs : s ≫ f = 𝟙 S) :
    IsIso (s.ker.subschemeι ≫ f) := by
  rw [IsIso.eq_inv_of_hom_inv_id (f := s.toImage) (g := s.ker.subschemeι ≫ f)
    (by rw [← Category.assoc, Scheme.Hom.toImage_imageι, hs])]
  infer_instance

end Scheme.Hom

namespace Scheme.IdealSheafData

variable {f : X ⟶ S}

section sectionOfIsIso

variable (I : X.IdealSheafData) (f) [IsIso (I.subschemeι ≫ f)]

/-- The *section cut out by an ideal sheaf* {lean}`I` on {lean}`X` whose closed subscheme $`V(I)`
maps isomorphically to {lean}`S` under $`f : X \longrightarrow S`: the inverse of
$`V(I) \longrightarrow S` followed by the inclusion $`V(I) \longrightarrow X`. It is the unique
section of {lean}`f` with ideal sheaf {lean}`I` ({forward}`eq_sectionOfIsIso_iff`). -/
noncomputable def sectionOfIsIso : S ⟶ X :=
  inv (I.subschemeι ≫ f) ≫ I.subschemeι

/-- The section cut out by {lean}`I` is a section of {lean}`f`. -/
@[reassoc (attr := simp)]
theorem sectionOfIsIso_comp : I.sectionOfIsIso f ≫ f = 𝟙 S := by
  simp [sectionOfIsIso]

/-- The section cut out by {lean}`I` factors through the inclusion $`V(I) \longrightarrow X`:
precomposing it with $`V(I) \longrightarrow S` gives back that inclusion. -/
@[reassoc (attr := simp)]
theorem subschemeι_comp_comp_sectionOfIsIso :
    I.subschemeι ≫ f ≫ I.sectionOfIsIso f = I.subschemeι := by
  rw [sectionOfIsIso, ← Category.assoc, IsIso.hom_inv_id_assoc]

instance : IsClosedImmersion (I.sectionOfIsIso f) := by
  rw [sectionOfIsIso]
  infer_instance

/-- The ideal sheaf of the section cut out by {lean}`I` is {lean}`I`. -/
@[simp]
theorem ker_sectionOfIsIso : (I.sectionOfIsIso f).ker = I := by
  rw [sectionOfIsIso, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

/-- *The section cut out by {lean}`I` is the unique section with ideal sheaf {lean}`I`.* A section
{lean}`s` of {lean}`f` is the section cut out by {lean}`I` exactly when its ideal sheaf is
{lean}`I`. -/
theorem eq_sectionOfIsIso_iff {s : S ⟶ X} (hs : s ≫ f = 𝟙 S) :
    s = I.sectionOfIsIso f ↔ s.ker = I := by
  refine ⟨fun h ↦ h ▸ I.ker_sectionOfIsIso f, fun h ↦ Eq.symm ?_⟩
  exact (Scheme.Hom.ker_le_ker_iff_of_comp_eq_id _ s (I.sectionOfIsIso_comp f) hs).mp (by simp [h])

end sectionOfIsIso

/-- *Ideal sheaves of sections.* An ideal sheaf {lean}`I` on {lean}`X` is the ideal sheaf of a
section of a separated morphism $`f : X \longrightarrow S` exactly when its closed subscheme maps
isomorphically to {lean}`S`. -/
theorem isIso_subschemeι_comp_iff [IsSeparated f] (I : X.IdealSheafData) :
    IsIso (I.subschemeι ≫ f) ↔ ∃ s : S ⟶ X, s ≫ f = 𝟙 S ∧ s.ker = I := by
  refine ⟨fun _ ↦ ⟨I.sectionOfIsIso f, I.sectionOfIsIso_comp f, I.ker_sectionOfIsIso f⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  have := s.isClosedImmersion_of_comp_eq_id hs
  exact s.isIso_ker_subschemeι_comp hs

end Scheme.IdealSheafData

end AlgebraicGeometry

namespace TauCeti

open AlgebraicGeometry Scheme.IdealSheafData

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Each morphism in a finite family factors through $`V(\prod_k \ker(x(k)))`. -/
theorem prod_ker_le_ker {ι : Type*} [Fintype ι] (x : ι → (S ⟶ X)) (i : ι) :
    ∏ k, (x k).ker ≤ (x i).ker := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right bot_le le_top

/-- The canonical lift of {lean}`x i : S ⟶ X` in a finite family to $`V(\prod_k \ker(x(k)))`. -/
noncomputable def prodKerSection {ι : Type*} [Fintype ι] (x : ι → (S ⟶ X)) (i : ι) :
    S ⟶ (∏ k, (x k).ker).subscheme :=
  IsClosedImmersion.lift (∏ k, (x k).ker).subschemeι (x i)
    ((ker_subschemeι _).trans_le (prod_ker_le_ker x i))

/-- Composing {lean}`prodKerSection x i` with the closed immersion into {lean}`X` recovers
{lean}`x i`. -/
@[reassoc (attr := simp)]
theorem prodKerSection_subschemeι {ι : Type*} [Fintype ι] (x : ι → (S ⟶ X)) (i : ι) :
    prodKerSection x i ≫ (∏ k, (x k).ker).subschemeι = x i := IsClosedImmersion.lift_fac _ _ _

/-- When each {lean}`x i` is a section of {lean}`f`, {lean}`prodKerSection x i` is a section of
$`V(\prod_k \ker(x(k))) \longrightarrow S`. -/
@[reassoc] theorem prodKerSection_comp {ι : Type*} [Fintype ι] {x : ι → (S ⟶ X)}
    (hx : ∀ i, x i ≫ f = 𝟙 S) (i : ι) :
    prodKerSection x i ≫ ((∏ k, (x k).ker).subschemeι ≫ f) = 𝟙 S := by
  rw [← Category.assoc, prodKerSection_subschemeι, hx]

/-- The closed subscheme cut out by a finite product of section kernels of a separated morphism
locally of finite type is finite over the base. -/
theorem isFinite_prod_ker_finset [IsSeparated f] [LocallyOfFiniteType f] {ι : Type*}
    {x : ι → (S ⟶ X)} {t : Finset ι} (hx : ∀ i ∈ t, x i ≫ f = 𝟙 S) :
    IsFinite ((∏ i ∈ t, (x i).ker).subschemeι ≫ f) := by
  refine isFinite_prod_subschemeι_comp t fun i hi ↦ ?_
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id (x i) (hx i hi)
  have := Scheme.Hom.isIso_ker_subschemeι_comp (x i) (hx i hi); infer_instance

/-- The closed subscheme of a finite product of section kernels of a separated morphism locally of
finite type is finite over the base. -/
theorem isFinite_prod_ker [IsSeparated f] [LocallyOfFiniteType f] {ι : Type*} [Fintype ι]
    {x : ι → (S ⟶ X)} (hx : ∀ i, x i ≫ f = 𝟙 S) : IsFinite ((∏ i, (x i).ker).subschemeι ≫ f) :=
  isFinite_prod_ker_finset fun i _ ↦ hx i

end TauCeti
