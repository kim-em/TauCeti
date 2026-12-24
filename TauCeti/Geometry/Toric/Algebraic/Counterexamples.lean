/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.NumberTheory.Real.Irrational
import scripts.DocRoles

set_option doc.verso true

/-!
# Counterexamples for toric cones

This file collects the negative examples that fix the content of {name}`TauCeti.Toric.IsToricCone`.

Toricity need not be preserved by arbitrary intersections when the additive map into the ambient
real vector space is not discrete. The example uses an injective map from $`\mathbb{Z}^4` to
$`\mathbb{R}^3` (an additive homomorphism) whose intersection with the $`z`-axis is dense. Two
lattice-rational salient cones meet in an irrational ray containing no nonzero image of a lattice
vector. For an integral lattice, intersections of toric cones are toric, by
{name (scope := "TauCeti.Geometry.Toric.Algebraic.Cone.Inf")}`TauCeti.Toric.IsToricCone.inf`.

Salience is a genuinely independent condition: the full line of the rank-one lattice
$`\mathbb{Z} \subseteq \mathbb{R}` is a finitely generated, lattice-rational pointed cone that is
not toric. For any integral lattice the dual semigroup of the whole space is trivial
({name (scope := "TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic")}`TauCeti.Toric.dualSemigroup_top`),
so the monoid algebra of the full line is $`\mathbb{C}` and its affine chart is a point, not a curve
containing a one-dimensional torus.

The same map from $`\mathbb{Z}^4` to $`\mathbb{R}^3` (an additive homomorphism) also shows that
{name}`TauCeti.Toric.IsIntegralLattice` is strictly stronger than injectivity together with a full
real span. The smallest instance of this is the map from $`\mathbb{Z}^2` to $`\mathbb{R}` (an
additive homomorphism), $`(a, b) \mapsto a + \sqrt{2} \cdot b`: it is injective with full real span
but is not an integral lattice. It also shows what the integral-lattice hypothesis of
{name}`TauCeti.Toric.IsToricCone.existsUnique_primitiveGenerator` prevents. The half-line
$`[0, \infty)` is a toric cone for this map, and it is its own only ray, yet both $`(1, 0)` and
$`(0, 1)` are primitive lattice vectors mapping into it, so the ray has two competing primitive
generators.

## Main declarations

* {forward}`TauCeti.Toric.not_isLatticeRational_sqrtTwoCone_inf`: two toric cones whose intersection
  is not lattice rational, and {forward}`TauCeti.Toric.not_isToricCone_sqrtTwoCone_inf`, the
  resulting failure of toricity.
* {forward}`TauCeti.Toric.not_isToricCone_top_intCast`: a finitely generated, lattice-rational
  pointed cone that is not toric, because it is a line.
* {forward}`TauCeti.Toric.not_isIntegralLattice_sqrtTwoMap`: the same map from $`\mathbb{Z}^4` to
  $`\mathbb{R}^3` (an additive homomorphism) is injective with full real span, by
  {forward}`TauCeti.Toric.span_range_sqrtTwoMap`, but is not an integral lattice.
* {forward}`TauCeti.Toric.not_isIntegralLattice_sqrtTwoLineMap`: the map from $`\mathbb{Z}^2` to
  $`\mathbb{R}` (an additive homomorphism), $`(a, b) \mapsto a + \sqrt{2} \cdot b`, is injective
  with full real span but is not an integral lattice.
* {forward}`TauCeti.Toric.not_existsUnique_isPrimitiveGenerator_sqrtTwoLineMap`: for that map, the
  ray $`[0, \infty)` of a toric cone has two distinct primitive generators.

## References

The rationality condition is discussed in Chapter 1 of D. Cox, J. Little and H. Schenck,
_Toric Varieties_, and §1.2 of W. Fulton, _Introduction to Toric Varieties_.
-/

public section

namespace TauCeti.Toric

/-- The real-linear functional {lean}`fun x : ℝ × ℝ × ℝ => a * x.1 + b * x.2.1 + c * x.2.2` on
$`\mathbb{R} \times \mathbb{R} \times \mathbb{R}`. -/
private def coords (a b c : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x := a * x.1 + b * x.2.1 + c * x.2.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
private lemma coords_apply (a b c : ℝ) (x : ℝ × ℝ × ℝ) :
    coords a b c x = a * x.1 + b * x.2.1 + c * x.2.2 := (rfl)

/-- {name}`PointedCone.dual_hull` for the functionals {lean}`coords a b c`: nonnegativity on a
generating set spreads to the whole cone hull, because it says exactly that {lean}`coords a b c`
lies in the dual cone of the generating set for the evaluation pairing. -/
private lemma coords_nonneg_of_mem_hull (a b c : ℝ) {t : Set (ℝ × ℝ × ℝ)} {x : ℝ × ℝ × ℝ}
    (ht : ∀ y ∈ t, 0 ≤ coords a b c y) (hx : x ∈ PointedCone.hull ℝ t) :
    0 ≤ coords a b c x := by
  have h : coords a b c ∈ PointedCone.dual (Module.Dual.eval ℝ (ℝ × ℝ × ℝ)) t := ht
  rw [← PointedCone.dual_hull] at h
  exact h hx

/-- A functional {lean}`coords a b c` vanishing on a generating set vanishes on the whole cone hull,
by {name}`coords_nonneg_of_mem_hull` applied to both signs. -/
private lemma coords_eq_zero_of_mem_hull (a b c : ℝ) {t : Set (ℝ × ℝ × ℝ)} {x : ℝ × ℝ × ℝ}
    (ht : ∀ y ∈ t, coords a b c y = 0) (hx : x ∈ PointedCone.hull ℝ t) :
    coords a b c x = 0 := by
  have h₁ := coords_nonneg_of_mem_hull a b c (fun y hy ↦ (ht y hy).ge) hx
  have h₂ := coords_nonneg_of_mem_hull (-a) (-b) (-c)
    (fun y hy ↦ by have := ht y hy; simp only [coords_apply] at this ⊢; linarith) hx
  simp only [coords_apply] at h₁ h₂ ⊢
  linarith

/-- The additive map from $`\mathbb{Z}^4` to $`\mathbb{R}^3` (an additive homomorphism),
$`(a, b, c, k) \mapsto (a, b, c + \sqrt{2} \cdot k)`. It is injective and has nondiscrete image: its
intersection with the $`z`-axis is dense in that axis. -/
noncomputable def sqrtTwoMap : (ℤ × ℤ × ℤ × ℤ) →+ (ℝ × ℝ × ℝ) where
  toFun v := ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2.1 : ℝ) + Real.sqrt 2 * (v.2.2.2 : ℝ))
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Int.cast_add]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    push_cast
    ring

@[simp]
theorem sqrtTwoMap_apply (v : ℤ × ℤ × ℤ × ℤ) :
    sqrtTwoMap v = ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2.1 : ℝ) + Real.sqrt 2 * (v.2.2.2 : ℝ)) := (rfl)

/-- Two integers with $`a + \sqrt{2} \cdot b = 0` both vanish. -/
private lemma eq_zero_of_add_sqrtTwo_mul (a b : ℤ) (h : (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine irrational_sqrt_two.ne_rational (-a) b ?_
    have hbne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
    field_simp
    push_cast
    linarith
  subst hb
  simpa using h

/-- {name}`sqrtTwoMap` is injective: the first two coordinates are read off directly, and
$`c + \sqrt{2} \cdot k = 0` forces $`c = k = 0` because $`\sqrt{2}` is irrational. -/
theorem sqrtTwoMap_injective : Function.Injective sqrtTwoMap := by
  refine (injective_iff_map_eq_zero sqrtTwoMap).2 fun v hv ↦ ?_
  simp only [sqrtTwoMap_apply, Prod.mk_eq_zero] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  obtain ⟨hc, hk⟩ := eq_zero_of_add_sqrtTwo_mul _ _ h₃
  have h₁' : v.1 = 0 := by exact_mod_cast h₁
  have h₂' : v.2.1 = 0 := by exact_mod_cast h₂
  simp [Prod.ext_iff, h₁', h₂', hc, hk]

/-- The quadrant of the plane $`z = 0` spanned by $`(1, 0, 0)` and $`(0, -1, 0)`. -/
def sqrtTwoCone₁ : PointedCone ℝ (ℝ × ℝ × ℝ) := PointedCone.hull ℝ {(1, 0, 0), (0, -1, 0)}

/-- The defining equation of {name}`sqrtTwoCone₁`, which the definition itself does not expose. -/
@[simp]
theorem sqrtTwoCone₁_def :
    sqrtTwoCone₁ = PointedCone.hull ℝ {(1, 0, 0), (0, -1, 0)} := (rfl)

/-- The quadrant of the plane $`z = x + \sqrt{2} \cdot y` spanned by $`(1, 0, 1)` and
$`(0, -1, -\sqrt{2})`. -/
noncomputable def sqrtTwoCone₂ : PointedCone ℝ (ℝ × ℝ × ℝ) :=
  PointedCone.hull ℝ {(1, 0, 1), (0, -1, -Real.sqrt 2)}

/-- The defining equation of {name}`sqrtTwoCone₂`, which the definition itself does not expose. -/
@[simp]
theorem sqrtTwoCone₂_def :
    sqrtTwoCone₂ = PointedCone.hull ℝ {(1, 0, 1), (0, -1, -Real.sqrt 2)} := (rfl)

/-- {name}`sqrtTwoCone₁` is generated by the lattice vectors $`(1, 0, 0, 0)` and $`(0, -1, 0, 0)`.
-/
private lemma isLatticeRational_sqrtTwoCone₁ : IsLatticeRational sqrtTwoMap sqrtTwoCone₁ := by
  refine isLatticeRational_iff.mpr ⟨{(1, 0, 0, 0), (0, -1, 0, 0)}, ?_⟩
  rw [sqrtTwoCone₁]
  congr 1
  simp [Set.image_insert_eq]

/-- {name}`sqrtTwoCone₂` is generated by the lattice vectors $`(1, 0, 1, 0)` and $`(0, -1, 0, -1)`.
-/
private lemma isLatticeRational_sqrtTwoCone₂ : IsLatticeRational sqrtTwoMap sqrtTwoCone₂ := by
  refine isLatticeRational_iff.mpr ⟨{(1, 0, 1, 0), (0, -1, 0, -1)}, ?_⟩
  rw [sqrtTwoCone₂]
  congr 1
  simp [Set.image_insert_eq]

/-- The first coordinate is nonnegative on {name}`sqrtTwoCone₁`. -/
private lemma fst_nonneg_of_mem_sqrtTwoCone₁ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₁) :
    0 ≤ x.1 := by
  simpa using coords_nonneg_of_mem_hull 1 0 0 (by rintro y (rfl | rfl) <;> norm_num) hx

/-- The second coordinate is nonpositive on {name}`sqrtTwoCone₁`. -/
private lemma snd_nonpos_of_mem_sqrtTwoCone₁ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₁) :
    x.2.1 ≤ 0 := by
  have := coords_nonneg_of_mem_hull 0 (-1) 0 (by rintro y (rfl | rfl) <;> norm_num) hx
  simp only [coords_apply] at this
  linarith

/-- {name}`sqrtTwoCone₁` lies in the plane $`z = 0`. -/
private lemma thd_eq_zero_of_mem_sqrtTwoCone₁ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₁) :
    x.2.2 = 0 := by
  have := coords_eq_zero_of_mem_hull 0 0 1 (by rintro y (rfl | rfl) <;> norm_num) hx
  simp only [coords_apply] at this
  linarith

/-- The first coordinate is nonnegative on {name}`sqrtTwoCone₂`. -/
private lemma fst_nonneg_of_mem_sqrtTwoCone₂ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₂) :
    0 ≤ x.1 := by
  simpa using coords_nonneg_of_mem_hull 1 0 0 (by rintro y (rfl | rfl) <;> norm_num) hx

/-- The second coordinate is nonpositive on {name}`sqrtTwoCone₂`. -/
private lemma snd_nonpos_of_mem_sqrtTwoCone₂ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₂) :
    x.2.1 ≤ 0 := by
  have := coords_nonneg_of_mem_hull 0 (-1) 0 (by rintro y (rfl | rfl) <;> norm_num) hx
  simp only [coords_apply] at this
  linarith

/-- {name}`sqrtTwoCone₂` lies in the plane $`z = x + \sqrt{2} \cdot y`. -/
private lemma thd_of_mem_sqrtTwoCone₂ {x : ℝ × ℝ × ℝ} (hx : x ∈ sqrtTwoCone₂) :
    x.2.2 = x.1 + Real.sqrt 2 * x.2.1 := by
  have := coords_eq_zero_of_mem_hull (-1) (-Real.sqrt 2) 1
    (by rintro y (rfl | rfl) <;> simp) hx
  simp only [coords_apply] at this
  linarith

/-- The first cone of the counterexample is a toric cone. -/
theorem isToricCone_sqrtTwoCone₁ : IsToricCone sqrtTwoMap sqrtTwoCone₁ := by
  refine ⟨isLatticeRational_sqrtTwoCone₁, fun x hx hne hnx ↦ hne ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ (thd_eq_zero_of_mem_sqrtTwoCone₁ hx))
  · exact le_antisymm
      (by simpa using neg_nonneg.1 (by simpa using fst_nonneg_of_mem_sqrtTwoCone₁ hnx))
      (fst_nonneg_of_mem_sqrtTwoCone₁ hx)
  · exact le_antisymm (snd_nonpos_of_mem_sqrtTwoCone₁ hx)
      (by simpa using neg_nonpos.1 (by simpa using snd_nonpos_of_mem_sqrtTwoCone₁ hnx))

/-- The second cone of the counterexample is a toric cone. -/
theorem isToricCone_sqrtTwoCone₂ : IsToricCone sqrtTwoMap sqrtTwoCone₂ := by
  refine ⟨isLatticeRational_sqrtTwoCone₂, fun x hx hne hnx ↦ hne ?_⟩
  have h1 : x.1 = 0 :=
    le_antisymm (by simpa using neg_nonneg.1 (by simpa using fst_nonneg_of_mem_sqrtTwoCone₂ hnx))
      (fst_nonneg_of_mem_sqrtTwoCone₂ hx)
  have h2 : x.2.1 = 0 :=
    le_antisymm (snd_nonpos_of_mem_sqrtTwoCone₂ hx)
      (by simpa using neg_nonpos.1 (by simpa using snd_nonpos_of_mem_sqrtTwoCone₂ hnx))
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rw [thd_of_mem_sqrtTwoCone₂ hx, h1, h2]
  simp

/-- The vector $`(\sqrt{2}, -1, 0)` lies in both cones of the counterexample. -/
private lemma mem_inf_sqrtTwoCone : ((Real.sqrt 2, -1, 0) : ℝ × ℝ × ℝ) ∈
    sqrtTwoCone₁ ⊓ sqrtTwoCone₂ := by
  constructor
  · have h1 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ sqrtTwoCone₁ := PointedCone.subset_hull (by simp)
    have h2 : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ∈ sqrtTwoCone₁ := PointedCone.subset_hull (by simp)
    simpa using add_mem (PointedCone.smul_mem _ (Real.sqrt_nonneg 2) h1) h2
  · have h1 : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ sqrtTwoCone₂ := PointedCone.subset_hull (by simp)
    have h2 : ((0 : ℝ), (-1 : ℝ), -Real.sqrt 2) ∈ sqrtTwoCone₂ := PointedCone.subset_hull (by simp)
    simpa using add_mem (PointedCone.smul_mem _ (Real.sqrt_nonneg 2) h1) h2

/-- The only lattice vector landing in the intersection of the two cones is $`0`: on the
intersection the third coordinate vanishes and $`x + \sqrt{2} \cdot y = 0`, which for integers
forces $`x = y = 0`. -/
private lemma sqrtTwoMap_eq_zero_of_mem_inf {v : ℤ × ℤ × ℤ × ℤ}
    (hv : sqrtTwoMap v ∈ sqrtTwoCone₁ ⊓ sqrtTwoCone₂) : sqrtTwoMap v = 0 := by
  obtain ⟨hv₁, hv₂⟩ := hv
  have h₃ : (v.2.2.1 : ℝ) + Real.sqrt 2 * (v.2.2.2 : ℝ) = 0 :=
    thd_eq_zero_of_mem_sqrtTwoCone₁ hv₁
  obtain ⟨hc, hk⟩ := eq_zero_of_add_sqrtTwo_mul _ _ h₃
  have hplane : (0 : ℝ) = (v.1 : ℝ) + Real.sqrt 2 * (v.2.1 : ℝ) := by
    simpa [h₃] using thd_of_mem_sqrtTwoCone₂ hv₂
  obtain ⟨ha, hb⟩ := eq_zero_of_add_sqrtTwo_mul _ _ hplane.symm
  simp [ha, hb, hc, hk]

/-- The intersection of the two cones is not lattice rational. It is the ray spanned by
$`(\sqrt{2}, -1, 0)`, which contains no nonzero image of a lattice vector, whereas a
lattice-rational cone other than {lean}`(⊥ : PointedCone ℝ (ℝ × ℝ × ℝ))` always contains one. -/
theorem not_isLatticeRational_sqrtTwoCone_inf :
    ¬ IsLatticeRational sqrtTwoMap (sqrtTwoCone₁ ⊓ sqrtTwoCone₂) := by
  intro h
  have hne : sqrtTwoCone₁ ⊓ sqrtTwoCone₂ ≠ ⊥ := by
    intro hbot
    have hmem := mem_inf_sqrtTwoCone
    rw [hbot] at hmem
    have hzero : ((Real.sqrt 2, -1, 0) : ℝ × ℝ × ℝ) = 0 := hmem
    exact Real.sqrt_ne_zero'.2 (by norm_num) (congrArg Prod.fst hzero)
  obtain ⟨v, hv, hv0⟩ := h.exists_mem_ne_zero hne
  exact hv0 (sqrtTwoMap_eq_zero_of_mem_inf hv)

/-- *Toricity is not preserved by arbitrary intersections.* For the injective map
{name}`sqrtTwoMap`, whose image is nondiscrete because its intersection with the $`z`-axis is dense,
the two toric cones {name}`sqrtTwoCone₁` and {name}`sqrtTwoCone₂` meet in a cone that is not even
lattice rational, let alone toric. -/
theorem not_isToricCone_sqrtTwoCone_inf :
    ¬ IsToricCone sqrtTwoMap (sqrtTwoCone₁ ⊓ sqrtTwoCone₂) := fun h ↦
  not_isLatticeRational_sqrtTwoCone_inf h.rational

/-! ### Salience is an independent condition -/

/-- The full line of the rank-one lattice $`\mathbb{Z} \subseteq \mathbb{R}` is a lattice-rational
pointed cone. Together with {forward}`not_isToricCone_top_intCast` this shows that salience is a
genuinely independent condition in {name}`IsToricCone`. -/
theorem isLatticeRational_top_intCast :
    IsLatticeRational (Int.castAddHom ℝ) (⊤ : PointedCone ℝ ℝ) := by
  refine isLatticeRational_iff.mpr ⟨{1, -1}, le_antisymm (fun x _ ↦ ?_) le_top⟩
  rcases le_total (0 : ℝ) x with hx | hx
  · have hmem : (1 : ℝ) ∈ PointedCone.hull ℝ ((Int.castAddHom ℝ) '' (({1, -1} : Finset ℤ) : Set ℤ))
      := PointedCone.subset_hull ⟨1, by simp, by simp⟩
    simpa using PointedCone.smul_mem _ hx hmem
  · have hmem : (-1 : ℝ) ∈
        PointedCone.hull ℝ ((Int.castAddHom ℝ) '' (({1, -1} : Finset ℤ) : Set ℤ)) :=
      PointedCone.subset_hull ⟨-1, by simp, by simp⟩
    simpa using PointedCone.smul_mem _ (neg_nonneg.2 hx) hmem

/-- *Salience is not implied by {name}`PointedCone`.* The full line of the rank-one lattice
$`\mathbb{Z} \subseteq \mathbb{R}` is a finitely generated, lattice-rational pointed cone, but it is
not a toric cone: it fails salience. A cone of an affine toric variety is never a line. -/
theorem not_isToricCone_top_intCast :
    ¬ IsToricCone (Int.castAddHom ℝ) (⊤ : PointedCone ℝ ℝ) := fun h ↦
  h.salient 1 trivial one_ne_zero trivial

/-! ### Injectivity and a full real span do not make an integral lattice -/

/-- The image of {name}`sqrtTwoMap` spans $`\mathbb{R}^3` over $`\mathbb{R}`: the three standard
basis vectors are already images of lattice vectors. -/
theorem span_range_sqrtTwoMap : Submodule.span ℝ (Set.range sqrtTwoMap) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have h₁ : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ Submodule.span ℝ (Set.range sqrtTwoMap) :=
    Submodule.subset_span ⟨(1, 0, 0, 0), by simp⟩
  have h₂ : ((0, 1, 0) : ℝ × ℝ × ℝ) ∈ Submodule.span ℝ (Set.range sqrtTwoMap) :=
    Submodule.subset_span ⟨(0, 1, 0, 0), by simp⟩
  have h₃ : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ Submodule.span ℝ (Set.range sqrtTwoMap) :=
    Submodule.subset_span ⟨(0, 0, 1, 0), by simp⟩
  have hx : x = x.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + x.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      x.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h₁)
    (Submodule.smul_mem _ _ h₂)) (Submodule.smul_mem _ _ h₃)

/-- Although {name}`sqrtTwoMap` is injective and its image spans $`\mathbb{R}^3`, it is not an
integral lattice: its source has integral rank $`4` while its target has real dimension $`3`. This
is why the failure of {name}`TauCeti.Toric.IsToricCone` under intersections above is not in conflict
with the {name}`IsIntegralLattice` hypothesis that the fan-level results carry. -/
theorem not_isIntegralLattice_sqrtTwoMap : ¬ IsIntegralLattice sqrtTwoMap := by
  intro h
  have hrank := h.finrank_eq
  simp [Module.finrank_prod] at hrank

/-! ### Competing primitive generators without an integral lattice -/

/-- The additive map from $`\mathbb{Z}^2` to $`\mathbb{R}` (an additive homomorphism),
$`(a, b) \mapsto a + \sqrt{2} \cdot b`. It is injective and its image spans $`\mathbb{R}`, but its
image is dense. -/
noncomputable def sqrtTwoLineMap : (ℤ × ℤ) →+ ℝ where
  toFun v := (v.1 : ℝ) + Real.sqrt 2 * (v.2 : ℝ)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

@[simp]
theorem sqrtTwoLineMap_apply (v : ℤ × ℤ) :
    sqrtTwoLineMap v = (v.1 : ℝ) + Real.sqrt 2 * (v.2 : ℝ) := (rfl)

/-- {name}`sqrtTwoLineMap` is injective, because $`\sqrt{2}` is irrational. -/
theorem sqrtTwoLineMap_injective : Function.Injective sqrtTwoLineMap := by
  refine (injective_iff_map_eq_zero sqrtTwoLineMap).2 fun v hv ↦ ?_
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_sqrtTwo_mul _ _ hv
  exact Prod.ext h₁ h₂

/-- The image of {name}`sqrtTwoLineMap` spans $`\mathbb{R}` over $`\mathbb{R}`: it contains $`1`. -/
theorem span_range_sqrtTwoLineMap : Submodule.span ℝ (Set.range sqrtTwoLineMap) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have h : (1 : ℝ) ∈ Submodule.span ℝ (Set.range sqrtTwoLineMap) :=
    Submodule.subset_span ⟨(1, 0), by simp⟩
  simpa using Submodule.smul_mem _ x h

/-- Although {name}`sqrtTwoLineMap` is injective and its image spans $`\mathbb{R}`, it is not an
integral lattice: its source has integral rank $`2` while its target has real dimension $`1`. -/
theorem not_isIntegralLattice_sqrtTwoLineMap : ¬ IsIntegralLattice sqrtTwoLineMap := by
  intro h
  have hrank := h.finrank_eq
  simp [Module.finrank_prod] at hrank

/-- The half-line $`[0, \infty)` is a toric cone for {name}`sqrtTwoLineMap`: it is spanned by the
image of the lattice vector $`(1, 0)`. -/
theorem isToricCone_sqrtTwoLineMap_hull_one :
    IsToricCone sqrtTwoLineMap (PointedCone.hull ℝ {(1 : ℝ)}) := by
  simpa using isToricCone_hull_singleton sqrtTwoLineMap (1, 0)

/-- The lattice vector $`(1, 0)` is a primitive generator of the ray $`[0, \infty)` for
{name}`sqrtTwoLineMap`. -/
theorem isPrimitiveGenerator_sqrtTwoLineMap_one_zero :
    IsPrimitiveGenerator sqrtTwoLineMap (ToricRay.hullSingleton one_ne_zero) ((1, 0) : ℤ × ℤ) :=
  isPrimitiveGenerator_iff.2 ⟨by simp, isPrimitive_def.2 ⟨LinearMap.fst ℤ ℤ ℤ, rfl⟩⟩

/-- The lattice vector $`(0, 1)`, whose image is $`\sqrt{2}`, is also a primitive generator of the
ray $`[0, \infty)` for {name}`sqrtTwoLineMap`. -/
theorem isPrimitiveGenerator_sqrtTwoLineMap_zero_one :
    IsPrimitiveGenerator sqrtTwoLineMap (ToricRay.hullSingleton one_ne_zero) ((0, 1) : ℤ × ℤ) :=
  isPrimitiveGenerator_iff.2
    ⟨by simp [PointedCone.mem_hull_singleton],
      isPrimitive_def.2 ⟨LinearMap.snd ℤ ℤ ℤ, rfl⟩⟩

/-- *The integral-lattice hypothesis of {name}`IsToricCone.existsUnique_primitiveGenerator` is
necessary.* For the injective map {name}`sqrtTwoLineMap`, whose image spans $`\mathbb{R}`, the ray
$`[0, \infty)` of the toric cone $`[0, \infty)` has no unique primitive generator: $`(1, 0)` and
$`(0, 1)` both are. -/
theorem not_existsUnique_isPrimitiveGenerator_sqrtTwoLineMap :
    ¬ ∃! v : ℤ × ℤ,
      IsPrimitiveGenerator sqrtTwoLineMap (ToricRay.hullSingleton (one_ne_zero (α := ℝ))) v := by
  rintro ⟨v, -, hv⟩
  have h := (hv _ isPrimitiveGenerator_sqrtTwoLineMap_one_zero).trans
    (hv _ isPrimitiveGenerator_sqrtTwoLineMap_zero_one).symm
  simp at h

end TauCeti.Toric
