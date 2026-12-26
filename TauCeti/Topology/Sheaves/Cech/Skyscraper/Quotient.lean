/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.Cech.Skyscraper.Basic
import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of a short exact sequence ending in a skyscraper

Let $`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow M_p \longrightarrow 0` be a short
exact sequence of sheaves of modules on a compact normal space $`X` whose third term is the
skyscraper sheaf with value $`M` at a point $`p`. The global sections of $`M_p` are $`M`, and $`M_p`
has no positive Čech cohomology ({name}`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`),
so the long exact sequence of cover-colimit Čech cohomology becomes the six-term exact sequence

$`0 \to F_1(X) \to F_2(X) \to M \to H^1(X, F_1) \to H^1(X, F_2) \to 0`.

Over a division ring, when $`M` is finite-dimensional, $`H^1(X, F_1)` and $`H^1(X, F_2)` are
therefore finite-dimensional together, and $`h^0 - h^1` rises by $`\dim M` from $`F_1` to $`F_2`. On
a Riemann surface the point-twist sequences of divisor sheaves and of holomorphic vector bundles
have this shape, and these are the point-twist steps of the Riemann–Roch theorem.

## Main definitions

* {forward}`CategoryTheory.ShortComplex.ShortExact.skyscraperConnecting`: the connecting map
  $`M \to H^1(X, F_1)`.

## Main results

* {forward}`CategoryTheory.ShortComplex.ShortExact.exact_app_top_skyscraper`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.exact_skyscraperConnecting`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.exact_skyscraperConnecting_cechCohomology_map`
  and {forward}`CategoryTheory.ShortComplex.ShortExact.cechCohomology_map_one_surjective`: exactness
  of the six-term sequence.
* {forward}`CategoryTheory.ShortComplex.ShortExact.finiteDimensional_cechCohomology_one_iff`:
  $`H^1(X, F_2)` is finite-dimensional exactly when $`H^1(X, F_1)` is.
* {forward}`CategoryTheory.ShortComplex.ShortExact.finrank_euler_characteristic`:
  $`h^0(F_2) - h^1(F_2) = h^0(F_1) - h^1(F_1) + \dim M`.

## References

* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, §16.
-/

public section

noncomputable section

open CategoryTheory Limits Module Opposite TopologicalSpace TauCeti.Topology

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : TopCat.{u}} {p : X} [∀ U : Opens X, Decidable (p ∈ U)]

section Ring

variable {R : Type u} [Ring R] {M : ModuleCat.{u} R} {F₁ F₂ : TopCat.Sheaf (ModuleCat.{u} R) X}
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ skyscraperSheaf p M} {w : f ≫ g = 0}

/-- A global section of {lean}`F₂` comes from {lean}`F₁` exactly when its image in {lean}`M`
vanishes. -/
theorem exact_app_top_skyscraper (hS : (ShortComplex.mk f g w).ShortExact) :
    Function.Exact (f.hom.app (Opposite.op ⊤)).hom
      (g.hom.app (Opposite.op ⊤) ≫ (skyscraperSheafGlobalSectionsIso p M).hom).hom := by
  have := hS.mono_f
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf _ _ ⋙ (evaluation _ (ModuleCat.{u} R)).obj (Opposite.op ⊤))
      inferInstance inferInstance)
  exact (Function.Injective.comp_exact_iff_exact
    ((ModuleCat.mono_iff_injective (skyscraperSheafGlobalSectionsIso p M).hom).mp
      inferInstance)).mpr he

variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)]
  [CompactSpace X] [NormalSpace X]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- The connecting map $`M \to H^1(X, F_1)` of a short exact sequence
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow M_p \longrightarrow 0`. It sends an
element of {lean}`M` to its obstruction to being the image of a global section of {lean}`F₂`. -/
def skyscraperConnecting (hS : (ShortComplex.mk f g w).ShortExact) :
    M →ₗ[R] (cechCohomology X (ModuleCat.{u} R) 1).obj F₁.obj :=
  ((skyscraperSheafGlobalSectionsIso p M).inv ≫
    (cechCohomologyZeroIso (skyscraperSheaf p M)).hom ≫ hS.cechCohomologyδ 0).hom

/-- The skyscraper connecting map is the Čech connecting map in degree zero, after identifying
{lean}`M` with the degree-zero Čech cohomology of $`M_p`. -/
theorem skyscraperConnecting_def (hS : (ShortComplex.mk f g w).ShortExact) :
    hS.skyscraperConnecting = ((skyscraperSheafGlobalSectionsIso p M).inv ≫
      (cechCohomologyZeroIso (skyscraperSheaf p M)).hom ≫ hS.cechCohomologyδ 0).hom :=
  (rfl)

omit [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)] [CompactSpace X]
  [NormalSpace X] [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)] in
/-- The degree-zero identification $`H^0(X, F) \cong F(X)` is natural along {name}`g`, once the
global sections of $`M_p` are read as {lean}`M`. -/
private theorem cechCohomologyZeroIso_hom_comp_map_skyscraper :
    (cechCohomologyZeroIso F₂).hom ≫ (cechCohomology X (ModuleCat.{u} R) 0).map g.hom =
      (g.hom.app (Opposite.op ⊤) ≫ (skyscraperSheafGlobalSectionsIso p M).hom) ≫
        ((skyscraperSheafGlobalSectionsIso p M).symm ≪≫
          cechCohomologyZeroIso (skyscraperSheaf p M)).hom := by
  rw [← cechCohomologyZeroIso_hom_naturality]
  simp [-skyscraperSheafGlobalSectionsIso_hom]

/-- An element of {lean}`M` is the image of a global section of {lean}`F₂` exactly when its
obstruction in $`H^1(X, F_1)` vanishes. -/
theorem exact_skyscraperConnecting (hS : (ShortComplex.mk f g w).ShortExact) :
    Function.Exact (g.hom.app (Opposite.op ⊤) ≫ (skyscraperSheafGlobalSectionsIso p M).hom).hom
      hS.skyscraperConnecting := by
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.cechCohomology_exact₃ 0)
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := (cechCohomologyZeroIso F₂).toLinearEquiv)
    (e₂ := ((skyscraperSheafGlobalSectionsIso p M).symm ≪≫
      cechCohomologyZeroIso (skyscraperSheaf p M)).toLinearEquiv)
    (e₃ := LinearEquiv.refl R _) ?_ (by rfl)).mp he
  rw [Iso.toLinearMap_toLinearEquiv, Iso.toLinearMap_toLinearEquiv, ← ModuleCat.hom_comp,
    ← ModuleCat.hom_comp, cechCohomologyZeroIso_hom_comp_map_skyscraper]

/-- The kernel of $`H^1(X, F_1) \to H^1(X, F_2)` consists exactly of the obstructions of elements of
{lean}`M`. -/
theorem exact_skyscraperConnecting_cechCohomology_map (hS : (ShortComplex.mk f g w).ShortExact) :
    Function.Exact hS.skyscraperConnecting
      ((cechCohomology X (ModuleCat.{u} R) 1).map f.hom).hom := by
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.cechCohomology_exact₁ 0)
  exact (LinearEquiv.precomp_exact_iff_exact (e := ((skyscraperSheafGlobalSectionsIso p M).symm ≪≫
    cechCohomologyZeroIso (skyscraperSheaf p M)).toLinearEquiv)).mpr he

/-- The six-term sequence ends at $`H^1(X, F_2)`: the skyscraper has no positive Čech cohomology. -/
theorem cechCohomology_map_one_surjective (hS : (ShortComplex.mk f g w).ShortExact) :
    Function.Surjective ((cechCohomology X (ModuleCat.{u} R) 1).map f.hom).hom := by
  have hz := isZero_cechCohomology_skyscraperPresheaf p M 0
  have hep := (ShortComplex.exact_iff_epi _ (hz.eq_zero_of_tgt _)).mp (hS.cechCohomology_exact₂ 1)
  exact (ModuleCat.epi_iff_surjective _).mp hep

end Ring

section DivisionRing

variable {K : Type u} [DivisionRing K] {M : ModuleCat.{u} K}
  {F₁ F₂ : TopCat.Sheaf (ModuleCat.{u} K) X} {f : F₁ ⟶ F₂} {g : F₂ ⟶ skyscraperSheaf p M}
  {w : f ≫ g = 0} [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} K)]
  [CompactSpace X] [NormalSpace X]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} K)]
  [FiniteDimensional K M]

/-- When {lean}`M` is finite-dimensional, $`H^1(X, F_2)` is finite-dimensional exactly when
$`H^1(X, F_1)` is. -/
theorem finiteDimensional_cechCohomology_one_iff (hS : (ShortComplex.mk f g w).ShortExact) :
    FiniteDimensional K ((cechCohomology X (ModuleCat.{u} K) 1).obj F₂.obj) ↔
      FiniteDimensional K ((cechCohomology X (ModuleCat.{u} K) 1).obj F₁.obj) :=
  ⟨fun _ ↦ (hS.exact_skyscraperConnecting_cechCohomology_map).moduleFinite,
    fun _ ↦ .of_surjective _ hS.cechCohomology_map_one_surjective⟩

/-- *The Euler characteristic step.* If {lean}`M`, the global sections of {lean}`F₂` and
$`H^1(X, F_1)` are finite-dimensional, then $`h^0(F_2) - h^1(F_2) = h^0(F_1) - h^1(F_1) + \dim M`.
-/
theorem finrank_euler_characteristic (hS : (ShortComplex.mk f g w).ShortExact)
    [FiniteDimensional K (F₂.obj.obj (Opposite.op ⊤))]
    [FiniteDimensional K ((cechCohomology X (ModuleCat.{u} K) 1).obj F₁.obj)] :
    (finrank K (F₂.obj.obj (Opposite.op ⊤)) : ℤ) -
        finrank K ((cechCohomology X (ModuleCat.{u} K) 1).obj F₂.obj) =
      (finrank K (F₁.obj.obj (Opposite.op ⊤)) : ℤ) -
        finrank K ((cechCohomology X (ModuleCat.{u} K) 1).obj F₁.obj) + finrank K M := by
  have := hS.mono_f
  have hf : Function.Injective (f.hom.app (Opposite.op ⊤)).hom :=
    (ModuleCat.mono_iff_injective _).mp ((sheafToPresheaf _ _ ⋙
      (evaluation _ (ModuleCat.{u} K)).obj (Opposite.op ⊤)).map_mono f)
  have h₀ := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
    hS.exact_app_top_skyscraper
  rw [LinearMap.finrank_range_of_inj hf] at h₀
  have h₁ := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
    hS.exact_skyscraperConnecting
  have h₂ := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
    hS.exact_skyscraperConnecting_cechCohomology_map
  rw [LinearMap.range_eq_top.mpr hS.cechCohomology_map_one_surjective, finrank_top] at h₂
  omega

end DivisionRing

end CategoryTheory.ShortComplex.ShortExact
