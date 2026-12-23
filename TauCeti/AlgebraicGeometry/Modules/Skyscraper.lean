/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# The skyscraper sheaf of a residue field

For a point $`x` of a scheme $`X`, the skyscraper sheaf $`\kappa(x)_x` has sections $`\kappa(x)`
over the open subsets containing $`x` and $`0` over the others, a regular function $`r` acting
through its value $`r(x) \in \kappa(x)`. This file realizes it as the pushforward of the structure
sheaf along the canonical morphism $`\operatorname{Spec} \kappa(x) \longrightarrow X`, which makes
the sheaf condition and the $`\mathcal{O}_X`-module structure automatic. Its restriction maps are
surjective, so the sheaf is flasque. This is the residue-field analogue of
{name (full := TauCeti.AlgebraicGeometry.Scheme.rationalFunctions)}`Scheme.rationalFunctions`, with
$`x` and $`\kappa(x)` in place of the generic point and the function field.

On a Noetherian integral scheme whose codimension-one local rings are discrete valuation rings, the
skyscraper sheaf at a closed codimension-one point $`x` is the cokernel of the inclusion
$`\mathcal{O}_X(D) \longrightarrow \mathcal{O}_X(D + x)`. This describes how adding a point to a
divisor changes its divisor sheaf.

## Main declarations

* {forward_lean (ns := AlgebraicGeometry.Scheme)}`Scheme.skyscraperResidueField x`, the skyscraper
  sheaf $`\kappa(x)_x` as an $`\mathcal{O}_X`-module;
* {forward (full := AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv)}`Scheme.skyscraperResidueFieldEquiv`,
  the identification of its sections over an open subset containing $`x` with $`\kappa(x)`, under
  which a regular function acts by multiplication with its value at $`x`
  ({forward (full := AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv_smul)}`Scheme.skyscraperResidueFieldEquiv_smul`),
  and which commutes with restriction
  ({forward (full := AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv_map)}`Scheme.skyscraperResidueFieldEquiv_map`);
* {forward (full := AlgebraicGeometry.Scheme.subsingleton_skyscraperResidueField)}`Scheme.subsingleton_skyscraperResidueField`:
  the sections over an open subset not containing $`x` vanish;
* {forward (full := AlgebraicGeometry.Scheme.isFlasque_skyscraperResidueField)}`Scheme.isFlasque_skyscraperResidueField`:
  the skyscraper sheaf is flasque.

## References

* R. Hartshorne, _Algebraic Geometry_, II, Exercise 1.17 (skyscraper sheaves) and IV,
  Theorem 1.3 (their role in the proof of Riemann–Roch).
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

open Scheme

variable {X : Scheme.{u}}

/-- The skyscraper sheaf $`\kappa(x)_x` of the residue field at a point {lean}`x`, as an
$`\mathcal{O}_X`-module: the pushforward of the structure sheaf of $`\operatorname{Spec} \kappa(x)`
along {name}`Scheme.fromSpecResidueField`. Its sections are $`\kappa(x)` over the open subsets
containing {lean}`x` ({forward}`skyscraperResidueFieldEquiv`) and $`0` over the others
({forward}`subsingleton_skyscraperResidueField`). -/
def _root_.AlgebraicGeometry.Scheme.skyscraperResidueField (x : X) : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj (SheafOfModules.unit _)

/-- The sections of the skyscraper sheaf $`\kappa(x)_x` over an open subset containing {lean}`x` are
the residue field $`\kappa(x)`. -/
def _root_.AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv (x : X) {U : X.Opens} (hx : x ∈ U) :
    Γ(skyscraperResidueField x, U) ≃+ X.residueField x :=
  (Scheme.residueFieldSectionsIso x hx).commRingCatIsoToRingEquiv.toAddEquiv

/-- A regular function acts on the sections of $`\kappa(x)_x` by multiplication with its value at
{lean}`x`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv_smul
    (x : X) {U : X.Opens} (hx : x ∈ U) (r : Γ(X, U))
    (s : Γ(skyscraperResidueField x, U)) :
    skyscraperResidueFieldEquiv x hx (r • s) =
      X.evaluation U x hx r * skyscraperResidueFieldEquiv x hx s := by
  -- The action of `Γ(X, U)` on the pushforward is multiplication after applying the map on
  -- sections; the module-sheaf section type is definitionally the corresponding ring of sections
  -- of `Spec κ(x)`, the form used by
  -- `Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom`.
  have h : skyscraperResidueFieldEquiv x hx (r • s) =
      (Scheme.residueFieldSectionsIso x hx).hom ((X.fromSpecResidueField x).app U r *
        (id s : Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ U))) := rfl
  rw [h, map_mul, ← CategoryTheory.ConcreteCategory.comp_apply,
    Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom]
  rfl

/-- The identifications of the sections of $`\kappa(x)_x` with $`\kappa(x)` commute with
restriction. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.skyscraperResidueFieldEquiv_map
    (x : X) {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U)
    (s : Γ(skyscraperResidueField x, V)) :
    skyscraperResidueFieldEquiv x hx ((skyscraperResidueField x).presheaf.map i.op s) =
      skyscraperResidueFieldEquiv x (i.le hx) s := by
  dsimp only [skyscraperResidueField, Scheme.Modules.pushforward_obj_presheaf_map]
  -- `pushforward_obj_presheaf_map` identifies the restriction map, but its source remains the
  -- module-sheaf section carrier, while `Scheme.residueFieldSectionsIso` uses the definitionally
  -- equal ring-sheaf section carrier. There is no bundled equivalence between those carriers, so
  -- this conversion is needed before composing the named restriction map with the section
  -- isomorphism.
  change (Scheme.residueFieldSectionsIso x hx).hom
    ((Spec (X.residueField x)).presheaf.map
      ((Opens.map (X.fromSpecResidueField x).base).map i).op
        (id s : Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ V))) =
          (Scheme.residueFieldSectionsIso x (i.le hx)).hom s
  rw [← CategoryTheory.ConcreteCategory.comp_apply,
    Scheme.residueFieldSectionsIso_map x hx (i.le hx)]
  rfl

/-- The skyscraper sheaf $`\kappa(x)_x` has no nonzero sections over an open subset not containing
{lean}`x`. -/
lemma _root_.AlgebraicGeometry.Scheme.subsingleton_skyscraperResidueField
    (x : X) {U : X.Opens} (hx : x ∉ U) :
    Subsingleton Γ(skyscraperResidueField x, U) := by
  have hpreimage : X.fromSpecResidueField x ⁻¹ᵁ U = ⊥ := by
    rw [← Opens.coe_eq_empty, Scheme.Hom.coe_preimage, Set.preimage_eq_empty_iff,
      Scheme.range_fromSpecResidueField,
      Set.disjoint_singleton_right]
    exact hx
  have : Subsingleton Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ U) := by
    rw [hpreimage]
    infer_instance
  exact this

/-- The restriction maps of $`\kappa(x)_x` between open subsets containing {lean}`x` are bijective.
-/
lemma _root_.AlgebraicGeometry.Scheme.skyscraperResidueField_map_bijective
    (x : X) {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) :
    Function.Bijective ((skyscraperResidueField x).presheaf.map i.op) := by
  have h : ⇑((skyscraperResidueField x).presheaf.map i.op) =
      (skyscraperResidueFieldEquiv x hx).symm ∘ skyscraperResidueFieldEquiv x (i.le hx) := by
    funext s
    rw [Function.comp_apply, ← skyscraperResidueFieldEquiv_map x i hx,
      AddEquiv.symm_apply_apply]
  rw [h]
  exact (skyscraperResidueFieldEquiv x hx).symm.bijective.comp
    (skyscraperResidueFieldEquiv x (i.le hx)).bijective

/-- The skyscraper sheaf $`\kappa(x)_x` is flasque: its restriction maps are bijective between open
subsets containing {lean}`x`, and land in the zero group otherwise. -/
instance _root_.AlgebraicGeometry.Scheme.isFlasque_skyscraperResidueField (x : X) :
    (skyscraperResidueField x).presheaf.IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    by_cases hx : x ∈ V.unop
    · exact (skyscraperResidueField_map_bijective x i.unop hx).surjective
    · have := subsingleton_skyscraperResidueField x hx
      exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

end

end AlgebraicGeometry

end TauCeti
