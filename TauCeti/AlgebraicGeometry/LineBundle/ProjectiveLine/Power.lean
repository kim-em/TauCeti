/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of line bundles along powers of the projective line

The coordinate power of exponent $`n` pulls $`\mathcal{O}(m)` back to $`\mathcal{O}(n \cdot m)` over
any commutative ring. For positive exponents the degree-one comparison identifies the chart
generators. The zero power factors through the section $`[1 : 1]` in the chart overlap. Over a
nontrivial ring the twist index $`n \cdot m` is unique.

Over a field, the coordinate power multiplies the degree of every line bundle by $`n`, using
{name (full := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq)}`LineBundleClass.eulerDegree_pullback_of_finrank_eq`
for positive exponents.

The chartwise comparison is
{forward_lean (ns := TauCeti.AlgebraicGeometry.projectiveLine)}`pullbackCoordinatePowerTwistingSheafOneIso`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HomogeneousLocalization AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

noncomputable section

universe u
variable (R : Type u) [CommRing R]
local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "D" i => Proj.basicOpen 𝒜 (coord R i)
local notation "F" n => coordinatePower R n

open Scheme.Modules

local notation "O" d => Proj.twistingSheaf 𝒜 d

local notation "L" m => (ObjectProperty.FullSubcategory.mk (O m) inferInstance :
  InvertibleSheaf P)

private lemma powerTwistClass_one {n : ℕ} (hn : 0 < n) :
    LineBundleClass.pullback (F n) (LineBundleClass.mk (L 1)) =
      LineBundleClass.mk (L (n : ℤ)) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj]
  exact ⟨pullbackCoordinatePowerTwistingSheafOneIso R hn⟩

private lemma powerTwistClass_zero :
    LineBundleClass.pullback (F 0) (LineBundleClass.mk (L 1)) =
      LineBundleClass.mk (L 0) := by
  rw [lineBundleClass_twistingSheaf_eq_zpow R 0, zpow_zero, LineBundleClass.pullback_mk]
  let g := Proj.twistingSheaf.chartGenerator 1 (coord R 0) (coord_mem R 0) (D 0) le_rfl
  let M := (pullback (F 0)).obj (O 1)
  let s := (F 0).pullbackSectionsLE (O 1) (D 0) ⊤
    (coordinatePower_zero_preimage_basicOpen_coord R 0).ge g
  have hs : ⊤ ≤ M.nonvanishingLocus s := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq,
      Proj.twistingSheaf.nonvanishingLocus_chartGenerator,
      coordinatePower_zero_preimage_basicOpen_coord R]
  exact LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s hs

/-- Pullback by the coordinate power of exponent {lean}`n` sends the class of $`\mathcal{O}(m)` to
the class of $`\mathcal{O}(n \cdot m)`. -/
theorem lineBundleClass_pullback_coordinatePower_twistingSheaf (n : ℕ) (m : ℤ) :
    LineBundleClass.pullback (F n) (LineBundleClass.mk (L m)) =
      LineBundleClass.mk (L ((n : ℤ) * m)) := by
  have hOne : LineBundleClass.pullback (F n) (LineBundleClass.mk (L 1)) =
      LineBundleClass.mk (L (n : ℤ)) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact powerTwistClass_zero R
    · exact powerTwistClass_one R hn
  calc
    _ = LineBundleClass.pullback (F n) (LineBundleClass.mk (L 1) ^ m) := by
      rw [← lineBundleClass_twistingSheaf_eq_zpow R m]
    _ = LineBundleClass.mk (L (n : ℤ)) ^ m := by
      rw [LineBundleClass.pullback_zpow, hOne]
    _ = _ := by
      rw [lineBundleClass_twistingSheaf_eq_zpow R (n : ℤ), ← zpow_mul,
        ← lineBundleClass_twistingSheaf_eq_zpow R]

/-- Pullback of $`\mathcal{O}(m)` along the coordinate power of exponent {lean}`n` is isomorphic to
$`\mathcal{O}(n \cdot m)`. -/
theorem nonempty_iso_pullback_coordinatePower_twistingSheaf (n : ℕ) (m : ℤ) :
    Nonempty ((pullback (F n)).obj (O m) ≅ O ((n : ℤ) * m)) := by
  have h := lineBundleClass_pullback_coordinatePower_twistingSheaf R n m
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj] at h
  exact h

/-- Over a nontrivial coefficient ring, the exponent-{lean}`n` pullback of $`\mathcal{O}(m)` is
isomorphic to $`\mathcal{O}(d)` exactly when $`n \cdot m = d`. -/
@[simp]
theorem nonempty_iso_pullback_coordinatePower_twistingSheaf_iff [Nontrivial R] (n : ℕ) (m d : ℤ) :
    Nonempty ((pullback (F n)).obj (O m) ≅ O d) ↔ (n : ℤ) * m = d := by
  obtain ⟨e⟩ := nonempty_iso_pullback_coordinatePower_twistingSheaf R n m
  constructor
  · rintro ⟨e'⟩
    exact (nonempty_iso_twistingSheaf_iff_eq R _ _).mp ⟨e.symm ≪≫ e'⟩
  · rintro rfl
    exact ⟨e⟩

variable (k : Type u) [Field k]

/-- Pullback along the coordinate power of exponent {lean}`n` multiplies degree by {lean}`n`. -/
@[simp]
theorem eulerDegree_pullback_coordinatePower (n : ℕ) (a : LineBundleClass (projectiveLine k)) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback (coordinatePower k n) a) =
      n * LineBundleClass.eulerDegree k a := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [coordinatePower_zero, ← LineBundleClass.pullback_comp]
    have h : LineBundleClass.pullback (polynomialPoint k (RingHom.id k) 0 1) a = 1 :=
      Subsingleton.elim _ _
    simp only [h, LineBundleClass.pullback_one, LineBundleClass.eulerDegree_one,
      Nat.cast_zero, zero_mul]
  · have : NeZero n := ⟨hn.ne'⟩
    exact LineBundleClass.eulerDegree_pullback_of_finrank_eq k (coordinatePower k n)
      (finrank_coordinatePower k) a

end

end TauCeti.AlgebraicGeometry.projectiveLine
