/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts of a morphism of schemes to global sections

Let $`f : X' \longrightarrow X` be a morphism of schemes, $`M` a sheaf of modules on $`X` and $`M'`
one on $`X'`. A map $`\Phi : \Gamma(X, M) \to \Gamma(X', M')` is a _lift of $`f`_ if it is pull-back
of sections along $`f` followed by an isomorphism $`f^* M \cong M'`. For line bundles $`L` and $`L'`
this is how a morphism acts on sections when $`L'` is only known to be isomorphic to $`f^* L`: lifts
of a translation of a group scheme to the sections of a line bundle are the action of its theta
group.

A lift is additive and semilinear over pull-back of global functions, so it is linear over a
common base ring. Lifts compose, and a lift of a composite $`g \gg f` factors through any lift of
$`f`. Two lifts to a line bundle differ by a unit global function of the
source, since an automorphism of a line bundle is multiplication by such a unit; so they are
proportional by an element of the base ring $`R` when every global function of the source comes
from $`R`. For line bundles, a lift from $`L` to $`L'` exists exactly when the
class of $`L'` is the pull-back of the class of $`L`, and a lift along a quasi-compact
scheme-theoretically dominant morphism is injective, because pull-back of sections of a line
bundle along such a morphism is
({name}`AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_isSchemeTheoreticallyDominant`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift`:
  $`\operatorname{IsSectionLift}(f, M, M', \Phi)` says that $`\Phi` is pull-back of global sections
  along $`f` followed by an isomorphism $`f^* M \cong M'`.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.linearMap`: a lift of a morphism over
  $`\operatorname{Spec} R` as an $`R`-linear map.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isSectionLift_id`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.comp`: the identity map is a lift of the
  identity morphism, and lifts compose.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_comp_eq`: a lift of a
  composite $`g \gg f` is a lift of $`f` followed by a lift of $`g`, for any given lift of $`f`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isSectionLift_appTop`: pull-back of global functions is a
  lift between the structure sheaves.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorObj`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorObj_unit`: two
  lifts of $`f`, from $`M` to $`M'` and from $`N` to $`N'`, give a lift from $`M \otimes N` to
  $`M' \otimes N'` which is their product on products of global sections; for lifts to the structure
  sheaf, a lift from $`M \otimes N` to the structure sheaf which is the product of functions.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_smul`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_base_smul`: a lift of $`f` is semilinear
  over {name}`AlgebraicGeometry.Scheme.Hom.appTop` of $`f`, and linear over $`R` when $`f` is a
  morphism over $`\operatorname{Spec} R`.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.injective`: a lift along a quasi-compact
  scheme-theoretically dominant morphism, from an invertible sheaf, is injective.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.apply_eq_appLE_smul`: if $`f` maps into an
  open $`U` on which $`t = r \cdot s` for a function $`r` on $`U`, then $`\Phi t` is $`\Phi s` times
  the pull-back of $`r`.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_smul`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.isSectionLift_iff_exists_units_eq_smul`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_eq_base_smul`: two lifts to an
  invertible sheaf differ by a unit global function of the source, and by an element of $`R` when
  the source is a scheme over $`\operatorname{Spec} R` all of whose global functions come from $`R`.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_smul_eq_mul`,
  {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_mul`: for lifts to the
  structure sheaf of the source, the action of a function is multiplication by its pull-back, and
  two such lifts differ by multiplication with a unit global function of the source.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsSectionLift.nonvanishingLocus_apply`: for a lift $`\Phi`
  of $`f` between invertible sheaves, the nonvanishing locus of $`\Phi s` is the preimage under $`f`
  of that of $`s`.
* {forward}`TauCeti.AlgebraicGeometry.exists_isSectionLift_iff`: a lift of $`f` from a line bundle
  $`L` to a line bundle $`L'` exists exactly when $`[L'] = f^* [L]`.
* {forward}`TauCeti.AlgebraicGeometry.exists_linearMap_isSectionLift_iff`: for $`f` over
  $`\operatorname{Spec} R`, an $`R`-linear lift exists under the same condition.

## References

* D. Mumford, _On the equations defining abelian varieties I_, Invent. Math. 1 (1966), §1, for
  lifts of translations to the sections of a line bundle.
* Compare the source's definition of a section lift, its existence lemma for lifts,
  its lemma that a lift determines the Picard class, its injectivity lemma for lifts,
  its lemma that two lifts differ by a scalar and its lemma that lifts compose
  (the file Lib/Shimura/ThetaGroup, in the folder grh of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for lifts of a morphism to sections of line bundles.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Lifts of a morphism to global sections -/

variable {X X' X'' : Scheme.{u}}

/-- *A lift of a morphism to global sections.* For a morphism $`f : X' \longrightarrow X` of schemes
and sheaves of modules {lean}`M` on {lean}`X` and {lean}`M'` on {lean}`X'`, a map
$`\Phi : \Gamma(X, M) \to \Gamma(X', M')` is a lift of {lean}`f` if it is pull-back of sections
along {lean}`f` followed by an isomorphism $`f^* M \cong M'`. -/
def IsSectionLift (f : X' ⟶ X) (M : X.Modules) (M' : X'.Modules) (Φ : Γ(M, ⊤) → Γ(M', ⊤)) :
    Prop :=
  ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
    ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s)

/-- A map is a lift of {lean}`f` exactly when it is pull-back of sections along {lean}`f` followed
by an isomorphism $`f^* M \cong M'`. -/
theorem isSectionLift_iff {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
    {Φ : Γ(M, ⊤) → Γ(M', ⊤)} :
    f.IsSectionLift M M' Φ ↔ ∃ e : (Scheme.Modules.pullback f).obj M ≅ M',
      ∀ s, Φ s = e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  Iff.rfl

/-- Pull-back of sections along {lean}`f` followed by an isomorphism $`f^* M \cong M'` is a lift of
{lean}`f`. -/
theorem isSectionLift_of_iso (f : X' ⟶ X) {M : X.Modules} {M' : X'.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ M') :
    f.IsSectionLift M M'
      fun s ↦ e.hom.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) :=
  ⟨e, fun _ ↦ rfl⟩

/-- The identity map of the global sections of {lean}`M` is a lift of the identity morphism. -/
theorem isSectionLift_id (M : X.Modules) : IsSectionLift (𝟙 X) M M id :=
  ⟨(Scheme.Modules.pullbackId X).app M, fun s ↦ by
    rw [pullbackSectionsLE_top]
    exact (pullbackSections_id M ⊤ s).symm⟩

open MonoidalCategory in
/-- Pull-back of global functions along a morphism {lean}`f` is a lift of {lean}`f` from the
structure sheaf to the structure sheaf. -/
theorem isSectionLift_appTop (f : X' ⟶ X) :
    f.IsSectionLift (𝟙_ X.Modules) (𝟙_ X'.Modules) f.appTop := by
  refine isSectionLift_iff.2 ⟨Scheme.Modules.pullbackObjUnitIso f, fun r ↦ ?_⟩
  have h := pullbackObjUnitIso_hom_app_pullbackSections_ε f ⊤ r
  simp only [Scheme.Modules.sectionsFunctor_ε] at h
  rw [pullbackSectionsLE_top]
  exact h.symm

namespace IsSectionLift

variable {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

/-- *Lifts compose.* A lift of {lean}`f` followed by a lift of {lean}`g` is a lift of $`g \gg f`. -/
theorem comp {g : X'' ⟶ X'} {M'' : X''.Modules} {Ψ : Γ(M', ⊤) → Γ(M'', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) (hΨ : g.IsSectionLift M' M'' Ψ) :
    (g ≫ f).IsSectionLift M M'' (Ψ ∘ Φ) := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΨ
  obtain ⟨d, hd⟩ := exists_pullbackIso_comp_of_pullback f M ⊤ g ⊤ f.preimage_top.ge e id Φ
    (fun s ↦ (he s).symm) g.preimage_top.ge
  refine ⟨d ≪≫ e', fun s ↦ ?_⟩
  rw [Function.comp_apply, he', ← hd, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, id_eq]

/-- *A lift of a composite factors through a lift of its second morphism.* If {lean}`Φ` is a lift of
{lean}`f` from {lean}`M` to {lean}`M'` and {lean}`Θ` is a lift of $`g \gg f` from {lean}`M` to
{lean}`M''`, then {lean}`Θ` is {lean}`Φ` followed by a lift of {lean}`g` from {lean}`M'` to
{lean}`M''`. -/
theorem exists_isSectionLift_comp_eq {g : X'' ⟶ X'} {M'' : X''.Modules}
    {Θ : Γ(M, ⊤) → Γ(M'', ⊤)} (hΦ : f.IsSectionLift M M' Φ)
    (hΘ : (g ≫ f).IsSectionLift M M'' Θ) :
    ∃ Ψ : Γ(M', ⊤) → Γ(M'', ⊤), g.IsSectionLift M' M'' Ψ ∧ ∀ s, Ψ (Φ s) = Θ s := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΘ
  obtain ⟨d, hd⟩ := exists_pullbackIso_comp_of_pullback f M ⊤ g ⊤ f.preimage_top.ge e id Φ
    (fun s ↦ (he s).symm) g.preimage_top.ge
  refine ⟨_, isSectionLift_of_iso g (d.symm ≪≫ e'), fun s ↦ ?_⟩
  -- `d⁻¹` carries the pull-back of `Φ s` along `g` back to the pull-back of `s` along `g ≫ f`
  rw [he', ← hd]
  simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]

open MonoidalCategory in
/-- *Lifts to a tensor product.* For lifts {lean}`Φ` and {lean}`Ψ` of {lean}`f`, from {lean}`M` to
{lean}`M'` and from {lean}`N` to {lean}`N'`, there is a lift of {lean}`f` from $`M \otimes N` to
$`M' \otimes N'` which sends every product $`s \otimes t` of global sections to
$`\Phi s \otimes \Psi t`. -/
theorem exists_isSectionLift_tensorObj {N : X.Modules} {N' : X'.Modules}
    {Ψ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift N N' Ψ) :
    ∃ Θ : Γ(M ⊗ N, ⊤) → Γ(M' ⊗ N', ⊤), f.IsSectionLift (M ⊗ N) (M' ⊗ N') Θ ∧
      ∀ s t, Θ (Scheme.Modules.tmulRight M t s) = Scheme.Modules.tmulRight M' (Ψ t) (Φ s) := by
  obtain ⟨a, ha⟩ := hΦ
  obtain ⟨b, hb⟩ := hΨ
  -- The isomorphism `f^* (M ⊗ N) ≅ f^* M ⊗ f^* N ≅ M' ⊗ N'`.
  refine ⟨_, isSectionLift_of_iso f
    ((Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).symm ≪≫ (a ⊗ᵢ b)), fun s t ↦ ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  -- Pull-back of sections is multiplicative, and `a ⊗ b` acts factorwise on products.
  rw [δ_app_pullbackSectionsLE_tmulRight, tensorHom_def]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  rw [Scheme.Modules.whiskerRight_app_tmulRight, Scheme.Modules.whiskerLeft_app_tmulRight, ha, hb]

/-- A lift of {lean}`f` followed by the map on global sections of an isomorphism of the target sheaf
is a lift of {lean}`f`. -/
theorem comp_iso {M'' : X'.Modules} (hΦ : f.IsSectionLift M M' Φ) (e : M' ≅ M'') :
    f.IsSectionLift M M'' fun s ↦ e.hom.app ⊤ (Φ s) := by
  obtain ⟨a, ha⟩ := hΦ
  exact ⟨a ≪≫ e, fun s ↦ by
    rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ← ha]⟩

open MonoidalCategory in
/-- *Lifts of a tensor product to the structure sheaf.* For lifts {lean}`Φ` and {lean}`Ψ` of
{lean}`f` from {lean}`M` and from {lean}`N` to the structure sheaf of the source, there is a lift of
{lean}`f` from $`M \otimes N` to the structure sheaf which sends every product $`s \otimes t` of
global sections to the product $`\Phi(s) \cdot \Psi(t)` of functions. -/
theorem exists_isSectionLift_tensorObj_unit {N : X.Modules} {Φ : Γ(M, ⊤) → Γ(X', ⊤)}
    {Ψ : Γ(N, ⊤) → Γ(X', ⊤)} (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ)
    (hΨ : f.IsSectionLift N (𝟙_ X'.Modules) Ψ) :
    ∃ Θ : Γ(M ⊗ N, ⊤) → Γ(X', ⊤), f.IsSectionLift (M ⊗ N) (𝟙_ X'.Modules) Θ ∧
      ∀ s t, Θ (Scheme.Modules.tmulRight M t s) = Φ s * Ψ t := by
  obtain ⟨Θ, hΘ, h⟩ := hΦ.exists_isSectionLift_tensorObj hΨ
  refine ⟨_, hΘ.comp_iso (λ_ (𝟙_ X'.Modules)), fun s t ↦ ?_⟩
  -- The left unitor `𝒪 ⊗ 𝒪 ≅ 𝒪` sends a product of two functions to their product. The steps
  -- are composed as terms: `Γ(X', ⊤)` and `Γ(𝟙_ X'.Modules, ⊤)` agree only up to unfolding, so
  -- rewriting does not find them.
  exact (congrArg ((λ_ (𝟙_ X'.Modules)).hom.app ⊤)
    ((h s t).trans (Scheme.Modules.tmulRight_apply _ _ _))).trans
      (Scheme.leftUnitor_hom_app_μ_tmul ⊤ (Φ s) (Ψ t))

/-- A lift of a morphism is additive. -/
theorem map_add (hΦ : f.IsSectionLift M M' Φ) (s t : Γ(M, ⊤)) : Φ (s + t) = Φ s + Φ t := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, he, _root_.map_add, _root_.map_add]

/-- A lift of a morphism maps the zero section to the zero section. -/
theorem map_zero (hΦ : f.IsSectionLift M M' Φ) : Φ 0 = 0 := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, _root_.map_zero, _root_.map_zero]

/-- A lift of {lean}`f` is semilinear over pull-back of global functions along {lean}`f`. -/
theorem map_smul (hΦ : f.IsSectionLift M M' Φ) (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) :
    Φ (r • s) = f.appTop r • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  rw [he, he, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun ψ : Γ(X, ⊤) ⟶ Γ(X', ⊤) ↦ ψ r • _) f.appLE_eq_app

open MonoidalCategory in
/-- A lift {lean}`Φ` of {lean}`f` to the structure sheaf of the source maps the product $`r \cdot s`
of a section with a global function {lean}`r` to the product of functions {lean}`f.appTop r * Φ s`.
-/
theorem map_smul_eq_mul {Φ : Γ(M, ⊤) → Γ(X', ⊤)} (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ)
    (r : Γ(X, ⊤)) (s : Γ(M, ⊤)) : Φ (r • s) = f.appTop r * Φ s :=
  -- the action of functions on the structure sheaf is multiplication
  (hΦ.map_smul r s).trans (Scheme.Modules.unit_smul_eq_mul _ _ _ _)

/-- *A lift along a quasi-compact scheme-theoretically dominant morphism is injective.* A lift
of a quasi-compact scheme-theoretically dominant morphism {lean}`f`, from an invertible sheaf, is
injective. -/
theorem injective [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (hΦ : f.IsSectionLift M M' Φ) : Function.Injective Φ := by
  obtain ⟨e, he⟩ := hΦ
  intro s t hst
  rw [he, he] at hst
  have h := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 hst
  rw [pullbackSectionsLE_top, pullbackSectionsLE_top] at h
  exact f.pullbackSections_injective_of_isSchemeTheoreticallyDominant M ⊤ h

/-- *A lift is semilinear over the functions on an open through which the morphism factors.* Let
{lean}`Φ` be a lift of {lean}`f`, and let {lean}`U` be an open of {lean}`X` whose preimage under
{lean}`f` is all of {lean}`X'`. If two global sections {lean}`s` and {lean}`t` of {lean}`M` satisfy
$`t = r \cdot s` on {lean}`U` for a function {lean}`r` on {lean}`U`, then {lean}`Φ t` is {lean}`Φ s`
multiplied by the pull-back of {lean}`r` along {lean}`f`. -/
theorem apply_eq_appLE_smul (hΦ : f.IsSectionLift M M' Φ) {U : X.Opens} (hU : ⊤ ≤ f ⁻¹ᵁ U)
    {r : Γ(X, U)} {s t : Γ(M, ⊤)}
    (h : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t =
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) :
    Φ t = f.appLE U ⊤ hU r • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  have hres := f.pullbackSectionsLE_map M ⊤ ⊤ f.preimage_top.ge (homOfLE le_top : U ⟶ ⊤) hU
  rw [he, he, ← hres t, ← hres s, h, map_smulₛₗ, Scheme.Modules.Hom.app_smul]

/-- A lift of a morphism multiplied by a unit global function of the source is a lift. -/
theorem units_smul (hΦ : f.IsSectionLift M M' Φ) (u : Γ(X', ⊤)ˣ) :
    f.IsSectionLift M M' fun s ↦ (u : Γ(X', ⊤)) • Φ s := by
  simpa only [asIso_hom, Scheme.Modules.globalSectionsSmul_app_top_apply] using
    hΦ.comp_iso (asIso (M'.globalSectionsSmul u))

/-- *Two lifts are proportional.* Two lifts of a morphism to an invertible sheaf differ by a unit
global function of the source: the two isomorphisms $`f^* M \cong M'` differ by an automorphism of
{lean}`M'`, which is multiplication by a unit. -/
theorem exists_units_eq_smul [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    {Ψ : Γ(M, ⊤) → Γ(M', ⊤)} (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift M M' Ψ) :
    ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = (u : Γ(X', ⊤)) • Φ s := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨e', he'⟩ := hΨ
  -- `e'` is `e` followed by the automorphism `e.symm ≪≫ e'` of `M'`, which is multiplication by
  -- the unit `u` attached to it
  set u := (Scheme.Modules.unitsGlobalSectionsMulEquivAut M').symm (.of (e.symm ≪≫ e'))
  have h : e'.hom = e.hom ≫ M'.globalSectionsSmul u := by simp [u]
  refine ⟨u, fun s ↦ ?_⟩
  simp only [he, he', h, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app_top_apply]

/-- Given a lift {lean}`Φ` of a morphism to an invertible sheaf, the lifts of the morphism are the
multiples of {lean}`Φ` by the unit global functions of the source. -/
theorem isSectionLift_iff_exists_units_eq_smul
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M'] {Ψ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) :
    f.IsSectionLift M M' Ψ ↔ ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = (u : Γ(X', ⊤)) • Φ s := by
  refine ⟨hΦ.exists_units_eq_smul, ?_⟩
  rintro ⟨u, hu⟩
  obtain rfl : Ψ = _ := funext hu
  exact hΦ.units_smul u

open MonoidalCategory in
/-- *Two lifts to the structure sheaf are proportional.* Two lifts of a morphism to the
structure sheaf of the source differ by multiplication with a unit global function of the
source. -/
theorem exists_units_eq_mul {Φ Ψ : Γ(M, ⊤) → Γ(X', ⊤)}
    (hΦ : f.IsSectionLift M (𝟙_ X'.Modules) Φ) (hΨ : f.IsSectionLift M (𝟙_ X'.Modules) Ψ) :
    ∃ u : Γ(X', ⊤)ˣ, ∀ s, Ψ s = u * Φ s := by
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_smul hΨ
  -- the action of functions on the structure sheaf is multiplication
  exact ⟨u, fun s ↦ (hu s).trans (Scheme.Modules.unit_smul_eq_mul _ _ _ _)⟩

/-- A lift {lean}`Φ` of a morphism {lean}`f` between invertible sheaves pulls nonvanishing loci
back: the locus where {lean}`Φ s` does not vanish is the preimage under {lean}`f` of the locus where
{lean}`s` does not vanish. -/
theorem nonvanishingLocus_apply [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    (hΦ : f.IsSectionLift M M' Φ) (s : Γ(M, ⊤)) :
    M'.nonvanishingLocus (Φ s) = f ⁻¹ᵁ M.nonvanishingLocus s := by
  obtain ⟨e, he⟩ := isSectionLift_iff.1 hΦ
  rw [he, Scheme.Modules.nonvanishingLocus_hom_app,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

section Proportional

open Scheme.Modules

variable {R : Type u} [CommRing R] [X'.Over (Spec (.of R))]

/-- Two lifts of a morphism to an invertible sheaf on a scheme {lean}`X'` over
$`\operatorname{Spec} R` are proportional by an element of {lean}`R`, when every global function on
{lean}`X'` comes from {lean}`R`. -/
theorem exists_eq_base_smul [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X' M']
    {Ψ : Γ(M, ⊤) → Γ(M', ⊤)} (hR : Function.Surjective (baseRingToGlobalSections R X'))
    (hΦ : f.IsSectionLift M M' Φ) (hΨ : f.IsSectionLift M M' Ψ) :
    ∃ c : R, ∀ s, Ψ s = c • Φ s := by
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_smul hΨ
  obtain ⟨c, hc⟩ := hR u
  exact ⟨c, fun s ↦ by rw [hu, base_smul_globalSections, hc]⟩

end Proportional

section Base

open Scheme.Modules

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- A lift of a morphism over $`\operatorname{Spec} R` is linear over {lean}`R`. -/
theorem map_base_smul (hΦ : f.IsSectionLift M M' Φ) (r : R) (s : Γ(M, ⊤)) :
    Φ (r • s) = r • Φ s := by
  have hr : f.appTop (baseRingToGlobalSections R X r) = baseRingToGlobalSections R X' r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← comp_appTop, HomIsOver.comp_over]
  rw [base_smul_globalSections, hΦ.map_smul, hr, base_smul_globalSections]

variable (R) in
/-- A lift of a morphism over $`\operatorname{Spec} R`, as an {lean}`R`-linear map of global
sections. -/
def linearMap (hΦ : f.IsSectionLift M M' Φ) : Γ(M, ⊤) →ₗ[R] Γ(M', ⊤) where
  toFun := Φ
  map_add' := hΦ.map_add
  map_smul' := hΦ.map_base_smul

/-- The linear map of a lift is the lift. -/
@[simp]
theorem coe_linearMap (hΦ : f.IsSectionLift M M' Φ) : ⇑(hΦ.linearMap R) = Φ :=
  (rfl)

end Base

end IsSectionLift

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {L : InvertibleSheaf X} {L' : InvertibleSheaf X'}

/-- If a lift of {lean}`f` from a line bundle {lean}`L` to a line bundle {lean}`L'` exists, the
class of {lean}`L'` is the pull-back along {lean}`f` of the class of {lean}`L`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.mk_eq_pullback_mk
    {Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)} (hΦ : f.IsSectionLift L.obj L'.obj Φ) :
    LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  obtain ⟨e, -⟩ := hΦ
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨e.symm⟩

/-- *Existence of lifts.* A lift of {lean}`f` from a line bundle {lean}`L` to a line bundle
{lean}`L'` exists exactly when the class of {lean}`L'` is the pull-back along {lean}`f` of the class
of {lean}`L`. -/
theorem exists_isSectionLift_iff :
    (∃ Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) := by
  refine ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk, fun h ↦ ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact ⟨_, f.isSectionLift_of_iso e.symm⟩

/-- *Existence of linear lifts.* For a morphism {lean}`f` over $`\operatorname{Spec} R`, an
{lean}`R`-linear lift of {lean}`f` from a line bundle {lean}`L` to a line bundle {lean}`L'` exists
exactly when the class of {lean}`L'` is the pull-back along {lean}`f` of the class of {lean}`L`. -/
theorem exists_linearMap_isSectionLift_iff {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    [X'.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] :
    (∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L'.obj, ⊤), f.IsSectionLift L.obj L'.obj Φ) ↔
      LineBundleClass.mk L' = LineBundleClass.pullback f (LineBundleClass.mk L) :=
  ⟨fun ⟨_, hΦ⟩ ↦ hΦ.mk_eq_pullback_mk,
    fun h ↦ (exists_isSectionLift_iff.mpr h).elim fun _ hΦ ↦ ⟨hΦ.linearMap R, hΦ⟩⟩

end TauCeti.AlgebraicGeometry
