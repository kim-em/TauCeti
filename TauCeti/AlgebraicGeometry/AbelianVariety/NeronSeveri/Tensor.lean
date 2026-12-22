/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational and real Néron–Severi spaces, the ample cone and the Picard number

For an abelian variety $`A` over a field $`K`, the Néron–Severi group
$`\operatorname{NS}(A) = \operatorname{Pic}(A) / \operatorname{Pic}^0(A)`
({name}`TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri`) is written multiplicatively. This
file extends its scalars:

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.RationalNeronSeveri)}`AbelianVariety.RationalNeronSeveri`
  $`A` is the $`\mathbb{Q}`-vector space $`\mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{NS}(A)`,
  and
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.RealNeronSeveri)}`AbelianVariety.RealNeronSeveri`
  $`A` is the real vector space $`\mathbb{R} \otimes_{\mathbb{Z}} \operatorname{NS}(A)`. The class
  maps
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.toRational)}`NeronSeveri.toRational`
  and
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.toReal)}`NeronSeveri.toReal`
  send $`x` to $`1 \otimes x`. The kernel of
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.toRational)}`NeronSeveri.toRational`
  is the torsion subgroup
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.toRational_eq_zero_iff)}`NeronSeveri.toRational_eq_zero_iff`),
  so two line-bundle classes have the same rational class exactly when some positive power of their
  quotient lies in $`\operatorname{Pic}^0(A)`
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.toRational_mk_eq_toRational_mk_iff)}`NeronSeveri.toRational_mk_eq_toRational_mk_iff`).
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.ampleCone)}`NeronSeveri.ampleCone`
  $`A` is the *ample cone*: the convex cone in $`\operatorname{NS}(A)_{\mathbb{R}}` spanned by the
  classes of ample line bundles, that is, the set of their positive real linear combinations
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.mem_ampleCone_iff)}`NeronSeveri.mem_ampleCone_iff`).
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.realPullback)}`NeronSeveri.realPullback`
  $`f` is pullback $`\operatorname{NS}(B)_{\mathbb{R}} \to \operatorname{NS}(A)_{\mathbb{R}}` along
  a homomorphism $`f : A \longrightarrow B`, contravariantly functorial. Since ampleness pulls back
  along affine morphisms, it maps the ample cone of $`B` into that of $`A` when $`f` is affine, in
  particular when $`f` is an isogeny
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.realPullback_mem_ampleCone)}`AbelianVariety.IsIsogeny.realPullback_mem_ampleCone`).
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.picardNumber)}`AbelianVariety.picardNumber`
  $`A` is the *geometric Picard number*
  $`\rho(A) = \dim_{\mathbb{Q}} \operatorname{NS}(A_{K^{\mathrm{alg}}})_{\mathbb{Q}}`, computed over
  the algebraic closure {name}`AlgebraicClosure` $`K`. It is a {name}`Module.finrank`, so it is $`0`
  when the space is infinite-dimensional; finite generation of the Néron–Severi group is a separate
  theorem, not part of the definition. An abelian variety of dimension zero has
  $`\operatorname{NS}(A) = 0` and $`\rho(A) = 0`
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri.subsingleton_of_dim_eq_zero)}`NeronSeveri.subsingleton_of_dim_eq_zero`,
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.picardNumber_eq_zero_of_dim_eq_zero)}`AbelianVariety.picardNumber_eq_zero_of_dim_eq_zero`).

The geometric group $`\operatorname{NS}(A_{K^{\mathrm{alg}}})` used by $`\rho(A)` is different from
$`\operatorname{NS}(A)` and from the Galois invariants of
$`\operatorname{NS}(A_{K^{\mathrm{alg}}})`, so the rank of $`\operatorname{NS}(A)` is a different
invariant from $`\rho(A)`.

## References

* R. Lazarsfeld, _Positivity in Algebraic Geometry I_, §1.4, for the ample cone in the real
  Néron–Severi space.
* M. Lipnowski and J. Tsimerman, _How large is A_g(F_q)?_, §4.2, for the rational Néron–Severi
  space and the ample cone of an abelian variety.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The *rational Néron–Severi space*
$`\operatorname{NS}(A)_{\mathbb{Q}} = \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{NS}(A)` of an
abelian variety {lean}`A`, a $`\mathbb{Q}`-vector space. The multiplicative group
$`\operatorname{NS}(A)` enters through {name}`Additive`. -/
abbrev RationalNeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  ℚ ⊗[ℤ] Additive (NeronSeveri A)

/-- The *real Néron–Severi space*
$`\operatorname{NS}(A)_{\mathbb{R}} = \mathbb{R} \otimes_{\mathbb{Z}} \operatorname{NS}(A)` of an
abelian variety {lean}`A`, the real vector space containing the ample cone. -/
abbrev RealNeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  ℝ ⊗[ℤ] Additive (NeronSeveri A)

namespace NeronSeveri

open GroupScheme

/-- For a division ring {lean}`R` of characteristic zero, two line-bundle classes have the same
image in $`R \otimes_{\mathbb{Z}} \operatorname{NS}(A)` exactly when some positive power of their
quotient lies in $`\operatorname{Pic}^0(A)`. -/
private theorem one_tmul_mk_eq_one_tmul_mk_iff {A : AbelianVariety K} {R : Type*} [DivisionRing R]
    [CharZero R] {c d : LineBundleClass A.toScheme} :
    (1 : R) ⊗ₜ[ℤ] (Additive.ofMul (MumfordQuotient.mk c) : Additive (NeronSeveri A)) =
        (1 : R) ⊗ₜ[ℤ] Additive.ofMul (MumfordQuotient.mk d) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub, one_tmul_eq_zero_iff_isOfFinAddOrder]
  simp only [← ofMul_div, ← map_div, isOfFinAddOrder_ofMul_iff, isOfFinOrder_iff_pow_eq_one,
    ← map_pow, MumfordQuotient.mk_eq_one_iff]

section Rational

variable (A : AbelianVariety K)

/-- The class map $`\operatorname{NS}(A) \to \operatorname{NS}(A)_{\mathbb{Q}}`,
$`x \mapsto 1 \otimes x`. -/
noncomputable def toRational : Additive (NeronSeveri A) →+ RationalNeronSeveri A :=
  (TensorProduct.mk ℤ ℚ (Additive (NeronSeveri A)) 1).toAddMonoidHom

/-- The rational class of {lean}`x` is $`1 \otimes x`. -/
theorem toRational_apply (x : Additive (NeronSeveri A)) : toRational A x = (1 : ℚ) ⊗ₜ x :=
  (rfl)

variable {A}

/-- *The kernel of $`\operatorname{NS}(A) \to \operatorname{NS}(A)_{\mathbb{Q}}` is the torsion
subgroup.* -/
theorem toRational_eq_zero_iff {x : Additive (NeronSeveri A)} :
    toRational A x = 0 ↔ IsOfFinAddOrder x := by
  rw [toRational_apply]
  exact one_tmul_eq_zero_iff_isOfFinAddOrder

/-- Two line-bundle classes on {lean}`A` have the same image in $`\operatorname{NS}(A)_{\mathbb{Q}}`
exactly when some positive power of their quotient lies in $`\operatorname{Pic}^0(A)`. -/
theorem toRational_mk_eq_toRational_mk_iff {c d : LineBundleClass A.toScheme} :
    toRational A (.ofMul (MumfordQuotient.mk c)) = toRational A (.ofMul (MumfordQuotient.mk d)) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [toRational_apply, toRational_apply]
  exact one_tmul_mk_eq_one_tmul_mk_iff

end Rational

section Real

variable (A : AbelianVariety K)

/-- The class map $`\operatorname{NS}(A) \to \operatorname{NS}(A)_{\mathbb{R}}`,
$`x \mapsto 1 \otimes x`. -/
noncomputable def toReal : Additive (NeronSeveri A) →+ RealNeronSeveri A :=
  (TensorProduct.mk ℤ ℝ (Additive (NeronSeveri A)) 1).toAddMonoidHom

/-- The real class of {lean}`x` is $`1 \otimes x`. -/
theorem toReal_apply (x : Additive (NeronSeveri A)) : toReal A x = (1 : ℝ) ⊗ₜ x :=
  (rfl)

variable {A} in
/-- *The kernel of $`\operatorname{NS}(A) \to \operatorname{NS}(A)_{\mathbb{R}}` is the torsion
subgroup.* -/
theorem toReal_eq_zero_iff {x : Additive (NeronSeveri A)} :
    toReal A x = 0 ↔ IsOfFinAddOrder x := by
  rw [toReal_apply]
  exact one_tmul_eq_zero_iff_isOfFinAddOrder

variable {A} in
/-- Two line-bundle classes on {lean}`A` have the same image in $`\operatorname{NS}(A)_{\mathbb{R}}`
exactly when some positive power of their quotient lies in $`\operatorname{Pic}^0(A)`. -/
theorem toReal_mk_eq_toReal_mk_iff {c d : LineBundleClass A.toScheme} :
    toReal A (.ofMul (MumfordQuotient.mk c)) = toReal A (.ofMul (MumfordQuotient.mk d)) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [toReal_apply, toReal_apply]
  exact one_tmul_mk_eq_one_tmul_mk_iff

/-- The *ample cone* of {lean}`A`: the convex cone in $`\operatorname{NS}(A)_{\mathbb{R}}` spanned
by the classes of ample line bundles on {lean}`A`. Its elements are the positive real linear
combinations of ample classes ({forward}`NeronSeveri.mem_ampleCone_iff`). -/
noncomputable def ampleCone : ConvexCone ℝ (RealNeronSeveri A) :=
  ConvexCone.hull ℝ
    {v | ∃ c : LineBundleClass A.toScheme, c.IsAmple ∧ toReal A (.ofMul (MumfordQuotient.mk c)) = v}

variable {A}

/-- The class of an ample line bundle lies in the ample cone. -/
theorem toReal_mem_ampleCone {c : LineBundleClass A.toScheme} (hc : c.IsAmple) :
    toReal A (.ofMul (MumfordQuotient.mk c)) ∈ ampleCone A :=
  ConvexCone.subset_hull ⟨c, hc, rfl⟩

/-- *Universal property of the ample cone.* The ample cone is contained in a convex cone {lean}`C`
of $`\operatorname{NS}(A)_{\mathbb{R}}` exactly when {lean}`C` contains the class of every ample
line bundle. -/
theorem ampleCone_le_iff {C : ConvexCone ℝ (RealNeronSeveri A)} :
    ampleCone A ≤ C ↔ ∀ c : LineBundleClass A.toScheme, c.IsAmple →
      toReal A (.ofMul (MumfordQuotient.mk c)) ∈ C := by
  rw [ampleCone, ConvexCone.hull_le_iff]
  constructor
  · exact fun h c hc ↦ h ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    exact h c hc

/-- *The ample cone consists of the positive real combinations of ample classes.* An element of
$`\operatorname{NS}(A)_{\mathbb{R}}` lies in the ample cone exactly when it is $`\sum w(c)\,[c]` for
a nonzero finitely supported weight $`w \ge 0` on line-bundle classes, supported on ample classes.
-/
theorem mem_ampleCone_iff {v : RealNeronSeveri A} :
    v ∈ ampleCone A ↔ ∃ w : LineBundleClass A.toScheme →₀ ℝ, w ≠ 0 ∧ 0 ≤ w ∧
      (∀ c ∈ w.support, c.IsAmple) ∧
      v = w.sum fun c r ↦ r • toReal A (.ofMul (MumfordQuotient.mk c)) :=
  ConvexCone.mem_hull_image_iff (s := {c : LineBundleClass A.toScheme | c.IsAmple})

/-- Pullback $`\operatorname{NS}(B)_{\mathbb{R}} \to \operatorname{NS}(A)_{\mathbb{R}}` along a
homomorphism $`f : A \longrightarrow B` of abelian varieties: the real extension of pullback of
line-bundle classes. -/
noncomputable def realPullback {A B : AbelianVariety K} (f : A ⟶ B) :
    RealNeronSeveri B →ₗ[ℝ] RealNeronSeveri A :=
  LinearMap.baseChange ℝ (MumfordQuotient.pullback (Hom.toOverHom f)).toAdditive.toIntLinearMap

/-- Pullback on $`\operatorname{NS}(A)_{\mathbb{R}}` is induced by pullback of line-bundle classes.
-/
@[simp]
theorem realPullback_toReal {A B : AbelianVariety K} (f : A ⟶ B) (x : NeronSeveri B) :
    realPullback f (toReal B (.ofMul x)) =
      toReal A (.ofMul (MumfordQuotient.pullback (Hom.toOverHom f) x)) := by
  simp [realPullback, toReal_apply]

/-- Pullback along the identity is the identity of $`\operatorname{NS}(A)_{\mathbb{R}}`. -/
@[simp]
theorem realPullback_id : realPullback (𝟙 A) = LinearMap.id := by
  rw [realPullback, MumfordQuotient.pullback_congr (Hom.toOverHom_id A),
    MumfordQuotient.pullback_id, MonoidHom.toAdditive_id, AddMonoidHom.toIntLinearMap_id,
    LinearMap.baseChange_id]

/-- Pullback on $`\operatorname{NS}(-)_{\mathbb{R}}` is contravariantly functorial. -/
theorem realPullback_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    realPullback (f ≫ g) = realPullback f ∘ₗ realPullback g := by
  rw [realPullback, realPullback, realPullback,
    MumfordQuotient.pullback_congr (Hom.toOverHom_comp f g), MumfordQuotient.pullback_comp,
    MonoidHom.toAdditive_comp, AddMonoidHom.toIntLinearMap_comp, LinearMap.baseChange_comp]

/-- *Pullback along an affine homomorphism preserves the ample cone.* If the underlying morphism of
$`f : A \longrightarrow B` is affine, then pullback maps the ample cone of {lean}`B` into the ample
cone of {lean}`A`. -/
theorem realPullback_mem_ampleCone {A B : AbelianVariety K} (f : A ⟶ B)
    [IsAffineHom (Hom.toSchemeHom f)] {v : RealNeronSeveri B} (hv : v ∈ ampleCone B) :
    realPullback f v ∈ ampleCone A := by
  suffices ampleCone B ≤ (ampleCone A).comap (realPullback f) from this hv
  refine ampleCone_le_iff.mpr fun c hc ↦ ?_
  rw [ConvexCone.mem_comap, realPullback_toReal, MumfordQuotient.pullback_mk]
  exact toReal_mem_ampleCone (hc.pullback (Hom.toSchemeHom f))

end Real

section DimensionZero

variable {A : AbelianVariety K}

/-- If the underlying space of {lean}`A` has at most one point, every line bundle on {lean}`A` is
trivial, so $`\operatorname{NS}(A) = 0`. -/
instance subsingleton_of_subsingleton [Subsingleton A.toScheme] : Subsingleton (NeronSeveri A) :=
  MumfordQuotient.mk_surjective.subsingleton

/-- *An abelian variety of dimension zero has $`\operatorname{NS}(A) = 0`.* -/
theorem subsingleton_of_dim_eq_zero (h : A.dim = 0) : Subsingleton (NeronSeveri A) :=
  have := (topologicalKrullDim_eq_zero_iff_subsingleton (X := A.toScheme)).mp h
  subsingleton_of_subsingleton

end DimensionZero

end NeronSeveri

open NeronSeveri in
/-- *Pullback along an isogeny preserves the ample cone*, since an isogeny is finite. -/
theorem IsIsogeny.realPullback_mem_ampleCone {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) {v : RealNeronSeveri B} (hv : v ∈ ampleCone B) :
    realPullback f v ∈ ampleCone A :=
  have := hf.isFinite
  NeronSeveri.realPullback_mem_ampleCone f hv

/-- The *geometric Picard number*
$`\rho(A) = \dim_{\mathbb{Q}} \operatorname{NS}(A_{K^{\mathrm{alg}}})_{\mathbb{Q}}` of an abelian
variety {lean}`A` over {lean}`K`, computed over the algebraic closure $`K^{\mathrm{alg}}` =
{lean}`AlgebraicClosure K`. It is a {name}`Module.finrank`, hence $`0` if the space is
infinite-dimensional; that $`\operatorname{NS}(A_{K^{\mathrm{alg}}})` is finitely generated is a
theorem, not part of this definition. -/
noncomputable def picardNumber (A : AbelianVariety K) : ℕ :=
  Module.finrank ℚ (RationalNeronSeveri (A.baseChange (AlgebraicClosure K)))

/-- The Picard number is the $`\mathbb{Q}`-dimension of
$`\operatorname{NS}(A_{K^{\mathrm{alg}}})_{\mathbb{Q}}` for $`K^{\mathrm{alg}}` =
{lean}`AlgebraicClosure K`. -/
theorem picardNumber_def (A : AbelianVariety K) :
    picardNumber A = Module.finrank ℚ (RationalNeronSeveri (A.baseChange (AlgebraicClosure K))) :=
  (rfl)

/-- *An abelian variety of dimension zero has Picard number zero.* -/
theorem picardNumber_eq_zero_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) :
    picardNumber A = 0 := by
  -- The structure morphism `A ⟶ Spec K` is an isomorphism, hence so is its base change
  -- `A_{K^alg} ⟶ Spec K^alg`; so `A_{K^alg}` has a single point and `NS(A_{K^alg}) = 0`.
  have := (isIso_toOver_hom_iff A).mpr h
  have : IsIso (A.baseChange (AlgebraicClosure K)).toOver.hom := by
    rw [baseChange_toOver]
    simp only [Over.pullback_obj_left, Over.pullback_obj_hom]
    infer_instance
  have : Subsingleton (A.baseChange (AlgebraicClosure K)).toScheme :=
    (A.baseChange (AlgebraicClosure K)).toOver.hom.isOpenEmbedding.injective.subsingleton
  rw [picardNumber_def, Module.finrank_zero_of_subsingleton]

end TauCeti.AlgebraicGeometry.AbelianVariety
