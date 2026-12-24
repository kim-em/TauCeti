/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Filtration
import scripts.DocRoles

set_option doc.verso true

/-!
# A real Dolbeault complex as the complexification of its real twists

For a real Dolbeault complex $`A` and an integer $`p`, the complex vector space $`A` is the
complexification of the real twist $`A_{\mathbb{R}}(p) = (2\pi i)^p A_{\mathbb{R}}`: every vector is
uniquely $`a + i b` with $`a` and $`b` in $`A_{\mathbb{R}}(p)`, namely $`a = \pi_p x` and
$`b = \pi_p(-i x)`, where $`\pi_p` is the projection {name}`TauCeti.Hodge.Conjugation.twistProj`
onto $`A_{\mathbb{R}}(p)`. Both maps commute with the total differential, so as real cochain
complexes $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)`, naturally in morphisms of real
Dolbeault complexes. Consequently a morphism of real Dolbeault complexes is a quasi-isomorphism on
$`A` exactly when it is one on $`A_{\mathbb{R}}(p)`, and this does not depend on the twist $`p`.

## Main definitions

* {forward}`TauCeti.Hodge.DolbeaultComplex.totalToTwist`: the projection
  $`\pi_p : A \longrightarrow A_{\mathbb{R}}(p)`.
* {forward}`TauCeti.Hodge.DolbeaultComplex.totalSMul`: multiplication by a complex number, as an
  endomorphism of the real cochain complex $`A`.
* {forward}`TauCeti.Hodge.DolbeaultComplex.totalIsoBiprodTwist`: the isomorphism
  $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)`, $`x \mapsto (\pi_p(x), \pi_p(-i x))`,
  with inverse $`(a, b) \mapsto a + i b`.

## Main results

* {forward}`TauCeti.Hodge.DolbeaultComplex.twistToTotal_comp_totalToTwist`: the projection restricts
  to the identity of $`A_{\mathbb{R}}(p)`.
* {forward}`TauCeti.Hodge.DolbeaultComplex.Hom.totalMap_comp_totalIsoBiprodTwist_hom`: the
  isomorphism is natural.
* {forward}`TauCeti.Hodge.DolbeaultComplex.Hom.quasiIso_totalMap_iff`: a morphism of real Dolbeault
  complexes is a quasi-isomorphism on $`A` if and only if it is one on $`A_{\mathbb{R}}(p)`.
* {forward}`TauCeti.Hodge.DolbeaultComplex.Hom.quasiIso_twistMap_iff`: whether a morphism is a
  quasi-isomorphism on $`A_{\mathbb{R}}(p)` does not depend on $`p`.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, _Cohomological arithmetic Chow rings_, J. Inst. Math.
  Jussieu 6 (2007), §5.1, Notation 5.8.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  (X : DolbeaultComplex 𝒜)

/-- The projection $`\pi_p : A \longrightarrow A_{\mathbb{R}}(p)`,
$`x \mapsto (x + (-1)^p \omega x) / 2` for the conjugation $`\omega`, onto the twisted real part, as
a map of real cochain complexes. -/
noncomputable def totalToTwist (p : ℤ) : X.totalComplex ⟶ X.twistComplex p :=
  realSubcomplexMap (X.conj.twistProj p) (fun x ↦ (X.d_twistProj p x).symm) fun _ _ hx ↦
    mem_twistPiece.2 ⟨X.twistProj_mem_totalPiece p hx, X.conj.twistProj_mem p _⟩

/-- In each degree, the projection $`A \longrightarrow A_{\mathbb{R}}(p)` is
{name}`TauCeti.Hodge.Conjugation.twistProj`. -/
@[simp]
theorem totalToTwist_f_apply (p n : ℤ) (x : X.totalComplex.X n) :
    Subtype.val (p := (· ∈ X.twistPiece p n)) ((X.totalToTwist p).f n x) =
      X.conj.twistProj p (Subtype.val (p := (· ∈ totalPiece 𝒜 n)) x) :=
  realSubcomplexMap_f_apply _ _ _ n x

/-- The projection $`A \longrightarrow A_{\mathbb{R}}(p)` restricts to the identity of
$`A_{\mathbb{R}}(p)`. -/
@[reassoc (attr := simp)]
theorem twistToTotal_comp_totalToTwist (p : ℤ) :
    X.twistToTotal p ≫ X.totalToTwist p = 𝟙 (X.twistComplex p) := by
  ext n x
  exact Subtype.ext (by simp [X.conj.twistProj_of_mem (mem_twistPiece.1 x.property).2])

/-- Multiplication by a complex number {lean}`c`, as an endomorphism of the real cochain complex
{lean}`A`. -/
noncomputable def totalSMul (c : ℂ) : X.totalComplex ⟶ X.totalComplex :=
  realSubcomplexMap ((c • LinearMap.id : A →ₗ[ℂ] A).restrictScalars ℝ) (fun x ↦ by simp)
    fun _ _ hx ↦ by simpa using mem_totalPiece.2 (Submodule.smul_mem _ c (mem_totalPiece.1 hx))

/-- In each degree, the endomorphism {lean}`X.totalSMul c` of {lean}`A` is multiplication by
{lean}`c`. -/
@[simp]
theorem totalSMul_f_apply (c : ℂ) (n : ℤ) (x : X.totalComplex.X n) :
    Subtype.val (p := (· ∈ totalPiece 𝒜 n)) ((X.totalSMul c).f n x) =
      c • Subtype.val (p := (· ∈ totalPiece 𝒜 n)) x :=
  realSubcomplexMap_f_apply _ _ _ n x

/-- Multiplying by {lean}`c` and then by {lean}`c'` is multiplying by $`c \cdot c'`. -/
@[reassoc (attr := simp)]
theorem totalSMul_comp_totalSMul (c c' : ℂ) :
    X.totalSMul c ≫ X.totalSMul c' = X.totalSMul (c * c') := by
  ext n x
  exact Subtype.ext (by simp [smul_smul, mul_comm c'])

/-- Multiplication by $`1` is the identity. -/
@[simp]
theorem totalSMul_one : X.totalSMul 1 = 𝟙 X.totalComplex := by
  ext n x
  exact Subtype.ext (by simp)

/-- The projection $`A \longrightarrow A_{\mathbb{R}}(p)` kills the image of $`A_{\mathbb{R}}(p)`
under multiplication by a purely imaginary scalar, which lies in $`A_{\mathbb{R}}(p + 1)`. -/
theorem twistToTotal_comp_totalSMul_comp_totalToTwist {c : ℂ} (hc : starRingEnd ℂ c = -c)
    (p : ℤ) : X.twistToTotal p ≫ X.totalSMul c ≫ X.totalToTwist p = 0 := by
  ext n x
  have hx := X.conj.smul_mem_twist_add_one hc (mem_twistPiece.1 x.property).2
  exact Subtype.ext (by simpa using X.conj.twistProj_eq_zero_of_mem hx)

/-- The isomorphism $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)` of real cochain
complexes, $`x \mapsto (\pi_p(x), \pi_p(-i x))`, with inverse $`(a, b) \mapsto a + i b`: the complex
{lean}`A` is the complexification of its twisted real part $`A_{\mathbb{R}}(p)`. -/
noncomputable def totalIsoBiprodTwist (p : ℤ) :
    X.totalComplex ≅ X.twistComplex p ⊞ X.twistComplex p where
  hom := biprod.lift (X.totalToTwist p) (X.totalSMul (-Complex.I) ≫ X.totalToTwist p)
  inv := biprod.desc (X.twistToTotal p) (X.twistToTotal p ≫ X.totalSMul Complex.I)
  hom_inv_id := by
    rw [biprod.lift_desc]
    ext n x
    exact Subtype.ext (by simpa using X.conj.twistProj_add_I_smul_twistProj_neg_I_smul p x.val)
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [twistToTotal_comp_totalSMul_comp_totalToTwist]

/-- The isomorphism $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)` sends $`x` to
$`(\pi_p(x), \pi_p(-i x))`. -/
@[simp]
theorem totalIsoBiprodTwist_hom (p : ℤ) :
    (X.totalIsoBiprodTwist p).hom =
      biprod.lift (X.totalToTwist p) (X.totalSMul (-Complex.I) ≫ X.totalToTwist p) :=
  (rfl)

/-- The inverse of the isomorphism $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)` sends
$`(a, b)` to $`a + i b`. -/
@[simp]
theorem totalIsoBiprodTwist_inv (p : ℤ) :
    (X.totalIsoBiprodTwist p).inv =
      biprod.desc (X.twistToTotal p) (X.twistToTotal p ≫ X.totalSMul Complex.I) :=
  (rfl)

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ}

variable {X}

/-- The projections onto the twisted real parts commute with the maps induced by a morphism. -/
@[reassoc (attr := simp)]
theorem Hom.totalMap_comp_totalToTwist (f : Hom X Y) (p : ℤ) :
    f.totalMap ≫ Y.totalToTwist p = X.totalToTwist p ≫ f.twistMap p := by
  ext n x
  exact Subtype.ext (by
    simp [X.conj.map_twistProj Y.conj (fun y ↦ (f.map_conj y).symm)])

/-- Multiplication by a complex number commutes with the maps induced by a morphism. -/
@[reassoc (attr := simp)]
theorem Hom.totalMap_comp_totalSMul (f : Hom X Y) (c : ℂ) :
    f.totalMap ≫ Y.totalSMul c = X.totalSMul c ≫ f.totalMap := by
  ext n x
  exact Subtype.ext (by simp)

/-- The isomorphism $`A \cong A_{\mathbb{R}}(p) \boxplus A_{\mathbb{R}}(p)` is natural: it carries
the map $`A \longrightarrow B` induced by a morphism to the sum of two copies of the induced map
$`A_{\mathbb{R}}(p) \longrightarrow B_{\mathbb{R}}(p)`. -/
@[reassoc]
theorem Hom.totalMap_comp_totalIsoBiprodTwist_hom (f : Hom X Y) (p : ℤ) :
    f.totalMap ≫ (Y.totalIsoBiprodTwist p).hom =
      (X.totalIsoBiprodTwist p).hom ≫ biprod.map (f.twistMap p) (f.twistMap p) := by
  apply biprod.hom_ext <;> simp

/-- A morphism of real Dolbeault complexes is a quasi-isomorphism on {lean}`A` if and only if it is
a quasi-isomorphism on the twisted real part $`A_{\mathbb{R}}(p)`. -/
theorem Hom.quasiIso_totalMap_iff (f : Hom X Y) (p : ℤ) :
    QuasiIso f.totalMap ↔ QuasiIso (f.twistMap p) :=
  (quasiIso_iff_of_arrow_mk_iso f.totalMap (biprod.map (f.twistMap p) (f.twistMap p))
    (Arrow.isoMk (X.totalIsoBiprodTwist p) (Y.totalIsoBiprodTwist p)
      (f.totalMap_comp_totalIsoBiprodTwist_hom p).symm)).trans
    ((HomologicalComplex.quasiIso_biprod_map_iff _ _).trans and_self_iff)

/-- Whether a morphism of real Dolbeault complexes is a quasi-isomorphism on the twisted real part
$`A_{\mathbb{R}}(p)` does not depend on the twist {lean}`p`. -/
theorem Hom.quasiIso_twistMap_iff (f : Hom X Y) (p q : ℤ) :
    QuasiIso (f.twistMap p) ↔ QuasiIso (f.twistMap q) := by
  rw [← f.quasiIso_totalMap_iff p, f.quasiIso_totalMap_iff q]

end Hom

end DolbeaultComplex

end TauCeti.Hodge
