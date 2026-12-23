/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Sheaves.MayerVietoris
import scripts.DocRoles

set_option doc.verso true

/-!
# Mayer-Vietoris for the cohomology of a sheaf of modules on a scheme

{module}`TauCeti.AlgebraicGeometry.Cohomology.Basic` defines the cohomology $`H^n(X, M)` of a sheaf
of modules on a scheme, and the cohomology $`H^n(U, M)` of an open subset. This file adds the long
exact Mayer-Vietoris sequence of two open subsets $`U` and $`V`:

$`\cdots \longrightarrow H^n(U \sqcup V, M) \longrightarrow H^n(U, M) \boxplus H^n(V, M) \longrightarrow H^n(U \sqcap V, M) \longrightarrow H^{n+1}(U \sqcup V, M) \longrightarrow \cdots`

together with the vanishing it gives when $`U` and $`V` cover $`X`.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.mayerVietorisSequence)}`Scheme.Modules.mayerVietorisSequence`
  is the six-term piece of the long exact sequence,
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.mayerVietorisSequence_def)}`Scheme.Modules.mayerVietorisSequence_def`
  identifies each of its objects and arrows with restriction maps and the connecting map
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.mayerVietorisδ)}`Scheme.Modules.mayerVietorisδ`,
  and
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.mayerVietorisSequence_exact)}`Scheme.Modules.mayerVietorisSequence_exact`
  is its exactness;
* {forward (full := AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_mayerVietorisδ)}`Scheme.Modules.cohomologyOnMap_mayerVietorisδ`:
  the connecting map is natural in the coefficient sheaf;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.epi_mayerVietorisδ)}`Scheme.Modules.epi_mayerVietorisδ`:
  if $`H^{n+1}(U, M)` and $`H^{n+1}(V, M)` vanish, then the connecting map
  $`H^n(U \sqcap V, M) \longrightarrow H^{n+1}(U \sqcup V, M)` is an epimorphism;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_sup_succ)}`Scheme.Modules.subsingleton_cohomologyOn_sup_succ`:
  if moreover $`H^n(U \sqcap V, M)` vanishes, then $`H^{n+1}(U \sqcup V, M)` vanishes;
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ)}`Scheme.Modules.subsingleton_cohomology_succ`
  specializes this to $`H^{n+1}(X, M)` when $`U \sqcup V = \top`, and
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le)}`Scheme.Modules.subsingleton_cohomology_of_two_le`
  applies this at degree $`n - 1` under uniform positive-degree acyclicity hypotheses;
* {forward (full := AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen)}`Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen`
  applies affine-open acyclicity when $`U`, $`V`, and $`U \sqcap V` are affine, while the variant
  {forward (full := AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen_of_isAffineHom)}`Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen_of_isAffineHom`
  obtains the intersection hypothesis from an affine diagonal, and the variant
  {forward (full := AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isSeparated)}`Scheme.Modules.subsingleton_cohomology_of_two_le_of_isSeparated`
  supplies it for a separated (for instance proper) scheme over an affine base.

These statements are the shape in which Mayer-Vietoris is used on a curve. The general theorem
accepts arbitrary coefficients and explicit acyclicity hypotheses. For quasi-coherent
coefficients, the affine-open variants use the acyclicity of quasi-coherent sheaves on affine
opens; users may either supply an affine intersection directly
or obtain it from an affine diagonal.

No formalization is vendored: the long exact sequence is Mathlib's
{name}`CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact`, the square attached
to two open subsets is Mathlib's
{name (scope := "Mathlib.Topology.Sheaves.MayerVietoris")}`TopologicalSpace.Opens.mayerVietorisSquare`,
and the comparison between the cohomology of the terminal open subset and the cohomology of the site
comes from {module}`TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal` through
{name (full := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso)}`Scheme.Modules.cohomologyOnTopIso`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

section MayerVietoris

variable (U V : Opens X)

/-- The connecting map $`H^{n0}(U \sqcap V, M) \longrightarrow H^{n1}(U \sqcup V, M)` of the
Mayer-Vietoris sequence of two open subsets. -/
noncomputable abbrev mayerVietorisδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    cohomologyOn M n₀ (U ⊓ V) ⟶ cohomologyOn M n₁ (U ⊔ V) :=
  (Opens.mayerVietorisSquare U V).δ
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n₀ n₁ h

variable {M} in
/-- The maps on cohomology induced by a morphism of sheaves commute with the Mayer-Vietoris
connecting maps. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_mayerVietorisδ {N : X.Modules}
    (f : M ⟶ N) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : cohomologyOn M n₀ (U ⊓ V)) :
    Scheme.Modules.cohomologyOnMap f n₁ (U ⊔ V) (mayerVietorisδ M U V n₀ n₁ h x) =
      mayerVietorisδ N U V n₀ n₁ h (Scheme.Modules.cohomologyOnMap f n₀ (U ⊓ V) x) :=
  ConcreteCategory.congr_hom ((Opens.mayerVietorisSquare U V).δ_naturality_right _
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f) n₀ n₁ h) x

/-- Six consecutive terms of the Mayer-Vietoris long exact sequence of two open subsets, running
from $`H^{n0}(U \sqcup V, M)` to $`H^{n1}(U \sqcap V, M)`. -/
noncomputable abbrev mayerVietorisSequence (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    ComposableArrows AddCommGrpCat.{u} 5 :=
  (Opens.mayerVietorisSquare U V).sequence
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n₀ n₁ h

/-- Every object and every arrow of the Mayer-Vietoris sequence: the two maps to a biproduct are the
pairs of restriction maps from $`U \sqcup V`, the two maps out of a biproduct are the differences of
the restriction maps to $`U \sqcap V`, and the middle map is the connecting map. -/
@[simp]
lemma mayerVietorisSequence_def (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    mayerVietorisSequence M U V n₀ n₁ h =
      ComposableArrows.mk₅
        (biprod.lift (cohomologyOnRes M n₀ (le_sup_left : U ≤ U ⊔ V))
          (cohomologyOnRes M n₀ (le_sup_right : V ≤ U ⊔ V)))
        (biprod.desc (cohomologyOnRes M n₀ (inf_le_left : U ⊓ V ≤ U))
          (-cohomologyOnRes M n₀ (inf_le_right : U ⊓ V ≤ V)))
        (mayerVietorisδ M U V n₀ n₁ h)
        (biprod.lift (cohomologyOnRes M n₁ (le_sup_left : U ≤ U ⊔ V))
          (cohomologyOnRes M n₁ (le_sup_right : V ≤ U ⊔ V)))
        (biprod.desc (cohomologyOnRes M n₁ (inf_le_left : U ⊓ V ≤ U))
          (-cohomologyOnRes M n₁ (inf_le_right : U ⊓ V ≤ V))) :=
  -- This is definitional after unfolding Mathlib's `toBiprod` and `fromBiprod` together with
  -- the four structure maps of `Opens.mayerVietorisSquare`.
  rfl

/-- The Mayer-Vietoris sequence of two open subsets is exact. -/
theorem mayerVietorisSequence_exact (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (mayerVietorisSequence M U V n₀ n₁ h).Exact :=
  (Opens.mayerVietorisSquare U V).sequence_exact _ _ _ _

/-- If the degree $`n + 1` cohomology of both of two open subsets vanishes, then the Mayer-Vietoris
connecting map onto $`H^{n+1}(U \sqcup V, M)` is an epimorphism. -/
theorem epi_mayerVietorisδ (n : ℕ)
    (hU : Subsingleton (cohomologyOn M (n + 1) U))
    (hV : Subsingleton (cohomologyOn M (n + 1) V)) :
    Epi (mayerVietorisδ M U V n (n + 1) rfl) :=
  (Opens.mayerVietorisSquare U V).epi_δ
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n (n + 1) rfl hU hV

variable {U V}

/-- If the degree $`n + 1` cohomology of both of two open subsets vanishes, and their intersection
has vanishing degree {lean}`n` cohomology, then their union has vanishing degree $`n + 1`
cohomology. -/
theorem subsingleton_cohomologyOn_sup_succ (n : ℕ)
    (hInter : Subsingleton (cohomologyOn M n (U ⊓ V)))
    (hU : Subsingleton (cohomologyOn M (n + 1) U))
    (hV : Subsingleton (cohomologyOn M (n + 1) V)) :
    Subsingleton (cohomologyOn M (n + 1) (U ⊔ V)) :=
  (Opens.mayerVietorisSquare U V).subsingleton_H'_X₄
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n (n + 1) rfl hInter hU hV

/-- A scheme covered by two open subsets whose degree $`n + 1` cohomology vanishes, and whose
intersection has vanishing degree {lean}`n` cohomology, has vanishing degree $`n + 1` cohomology. -/
theorem subsingleton_cohomology_succ (hUV : U ⊔ V = ⊤) (n : ℕ)
    (hInter : Subsingleton (cohomologyOn M n (U ⊓ V)))
    (hU : Subsingleton (cohomologyOn M (n + 1) U))
    (hV : Subsingleton (cohomologyOn M (n + 1) V)) :
    Subsingleton (Cohomology M (n + 1)) := by
  have hTop := subsingleton_cohomologyOn_sup_succ M n hInter hU hV
  rw [hUV] at hTop
  exact (cohomologyOnTopIso M (n + 1)).symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- A scheme covered by two open subsets which, together with their intersection, are acyclic in
positive degrees has no cohomology in degrees at least two.

This is the form Mayer-Vietoris takes on a separated scheme covered by two affine opens: the
intersection is then affine as well. For quasi-coherent {lean}`M` the hypotheses are the acyclicity
of quasi-coherent sheaves on affine opens, which gives
{forward}`Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen`; for a general
{lean}`M : X.Modules` they have to come from elsewhere. -/
theorem subsingleton_cohomology_of_two_le (hUV : U ⊔ V = ⊤) (n : ℕ) (hn : 2 ≤ n)
    (hU : ∀ i, 0 < i → Subsingleton (cohomologyOn M i U))
    (hV : ∀ i, 0 < i → Subsingleton (cohomologyOn M i V))
    (hInter : ∀ i, 0 < i → Subsingleton (cohomologyOn M i (U ⊓ V))) :
    Subsingleton (Cohomology M n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact subsingleton_cohomology_succ M hUV m (hInter m (by omega)) (hU _ (by omega))
    (hV _ (by omega))

end MayerVietoris

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} (M : X.Modules)

/-- A quasi-coherent sheaf of modules on a scheme covered by two affine opens with affine
intersection has no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_isAffineOpen [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology M n) := by
  have hacyclic {W : X.Opens} (hW : IsAffineOpen W) (i : ℕ) (hi : 0 < i) :
      Subsingleton (cohomologyOn M i W) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_cohomologyOn_succ_of_isAffineOpen M hW j
  exact subsingleton_cohomology_of_two_le M hUV n hn (hacyclic hU) (hacyclic hV)
    (hacyclic hInter)

/-- A quasi-coherent sheaf of modules on a scheme with affine diagonal (for instance a separated
one) that is covered by two affine opens has no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_isAffineOpen_of_isAffineHom
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [M.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ⊔ V = ⊤) (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_two_le_of_isAffineOpen M hU hV (hU.inf hV) hUV n hn

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]

/-- A separated (for instance proper) scheme over an affine base $`\operatorname{Spec} R` which is
covered by two affine opens has no quasi-coherent cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_isSeparated [IsSeparated (X ↘ Spec (.of R))]
    (hcover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤) (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) := by
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  obtain ⟨U, V, hU, hV, hUV⟩ := hcover
  exact subsingleton_cohomology_of_two_le_of_isAffineOpen_of_isAffineHom M hU hV hUV n hn

end

end AlgebraicGeometry.Scheme.Modules
