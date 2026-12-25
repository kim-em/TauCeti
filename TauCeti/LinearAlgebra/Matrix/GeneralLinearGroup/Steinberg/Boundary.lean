/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.K2
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary map $`K_2(R / I) \to K_1(R, I)`

Let $`f \colon R \to S` be a surjective homomorphism of associative unital rings, with kernel the
two-sided ideal $`I`; the main case is the quotient map $`R \to R / I`. The homomorphism of
Steinberg groups $`\operatorname{St}(f) \colon \operatorname{St}(R) \to \operatorname{St}(S)` is
surjective, so every element $`x` of $`K_2(S) \subseteq \operatorname{St}(S)` lifts to some
$`y \in \operatorname{St}(R)`. The image of $`y` in $`\operatorname{GL}_{\infty}(R)` reduces to the
image of $`x` in $`\operatorname{GL}_{\infty}(S)`, which is the identity, so it lies in the
congruence subgroup $`\operatorname{GL}_{\infty}(R, I)`. Its class in the relative group
$`K_1(R, I) = \operatorname{GL}_{\infty}(R, I) / E_{\infty}(R, I)` is the *boundary* $`\partial x`.

The class does not depend on the lift. Two lifts differ by an element of the kernel of
$`\operatorname{St}(f)`, which is the normal closure of the roots $`x_{ij}(a)` with $`a \in I`
({name}`TauCeti.IndexedSteinbergGroup.ker_map_of_surjective`), and
$`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` carries this normal closure onto the
relative elementary subgroup $`E_{\infty}(R, I)`
({forward}`TauCeti.SteinbergGroup.map_toStableGL_rootNormalClosure`,
{forward}`TauCeti.SteinbergGroup.map_toStableGL_ker_map`). Since $`\operatorname{St}(R)` maps onto
$`E_{\infty}(R)` rather than onto $`\operatorname{GL}_{\infty}(R)`, this uses that
$`E_{\infty}(R, I)` is also the normal closure of the elementary matrices with parameter in $`I`
inside $`E_{\infty}(R)`.

The boundary continues the exact sequence $`K_1(R, I) \to K_1(R) \to K_1(R / I)` of
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal` to the left:

```
K₂(R) ──K₂(f)──▶ K₂(R ⧸ I) ──∂──▶ K₁(R, I) ──▶ K₁(R) ──K₁(f)──▶ K₁(R ⧸ I)
```

is exact at $`K_2(R / I)`, at $`K_1(R, I)` and at $`K_1(R)`. At $`K_2(R / I)`: if $`\partial x`
vanishes, the image of a lift $`y` is the image of some $`k` in the kernel of
$`\operatorname{St}(f)`, and $`y k^{-1}` is a lift of $`x` lying in $`K_2(R)`. At $`K_1(R, I)`: a
class of $`K_1(R, I)` vanishing in $`K_1(R)` is represented by an elementary matrix congruent to
$`1`, which is the image of some $`y \in \operatorname{St}(R)`, and then $`\operatorname{St}(f)(y)`
lies in $`K_2(R / I)` with boundary the given class.

## Main definitions

* {forward}`TauCeti.AlgebraicK2.boundary`: the boundary homomorphism $`K_2(S) \to K_1(R, \ker f)` of
  a surjective ring homomorphism $`f \colon R \to S`.
* {forward}`TauCeti.AlgebraicK2.quotientBoundary`: the boundary homomorphism
  $`K_2(R / I) \to K_1(R, I)` of a two-sided ideal $`I`, the boundary of the quotient map
  transported along $`\ker (R \to R / I) = I`.

## Main results

* {forward}`TauCeti.SteinbergGroup.map_toStableGL_rootNormalClosure`:
  $`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` maps the normal closure of the roots
  with coefficient in $`I` onto $`E_{\infty}(R, I)`.
* {forward}`TauCeti.SteinbergGroup.map_toStableGL_ker_map`: for surjective $`f`,
  $`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` maps the kernel of
  $`\operatorname{St}(f)` onto $`E_{\infty}(R, \ker f)`.
* {forward}`TauCeti.AlgebraicK2.boundary_mk`: the boundary of $`\operatorname{St}(f)(y) \in K_2(S)`
  is the class of the image of $`y` in $`\operatorname{GL}_{\infty}(R)`, whatever the lift $`y`.
* {forward}`TauCeti.AlgebraicK2.exists_eq_mk_of_surjective`: for surjective $`f`, every element of
  $`K_2(S)` has the form $`\operatorname{St}(f)(y)`, so
  {forward (full := TauCeti.AlgebraicK2.boundary_mk)}`boundary_mk` applies to it.
* {forward}`TauCeti.AlgebraicK2.mulExact_map_boundary`: exactness of
  $`K_2(R) \to K_2(S) \to K_1(R, \ker f)` at $`K_2(S)`.
* {forward}`TauCeti.AlgebraicK2.mulExact_boundary_toAlgebraicK1`: exactness of
  $`K_2(S) \to K_1(R, \ker f) \to K_1(R)` at $`K_1(R, \ker f)`.
* {forward}`TauCeti.AlgebraicK2.quotientBoundary_mk`,
  {forward}`TauCeti.AlgebraicK2.mulExact_map_quotientBoundary`,
  {forward}`TauCeti.AlgebraicK2.mulExact_quotientBoundary_toAlgebraicK1`: the same statements for
  the quotient form $`K_2(R / I) \to K_1(R, I)`, which continue
  {name}`TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` to the left.

## References

* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §6.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Theorem 5.7.1.
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [Ring R] [Ring S]

namespace SteinbergGroup

/-- The canonical homomorphism $`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` carries the
normal closure of the roots $`x_{ij}(a)` with $`a \in I` onto the relative elementary subgroup
$`E_{\infty}(R, I)`. -/
theorem map_toStableGL_rootNormalClosure (I : TwoSidedIdeal R) :
    (IndexedSteinbergGroup.rootNormalClosure ℕ (I : Set R)).map (toStableGL R) =
      relativeElementarySubgroup I := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 <|
    IndexedSteinbergGroup.rootNormalClosure_le_iff.2 fun i j hij a ha ↦ ?_) ?_
  · rw [Subgroup.mem_comap, toStableGL_x]
    exact stableTransvection_mem_relativeElementarySubgroup _ ha
  · -- Both sides are images of normal closures under `St(R) → E_∞(R) → GL_∞(R)`.
    rw [relativeElementarySubgroup_eq_map_normalClosure, ← subtype_comp_toElementarySubgroup,
      ← Subgroup.map_map]
    refine Subgroup.map_mono ?_
    have : ((IndexedSteinbergGroup.rootNormalClosure ℕ (I : Set R)).map
        (toElementarySubgroup R)).Normal :=
      Subgroup.Normal.map inferInstance _ toElementarySubgroup_surjective
    refine Subgroup.normalClosure_le_normal ?_
    rintro ⟨g, hg⟩ ⟨⟨⟨i, j⟩, hij⟩, a, ha, rfl⟩
    exact ⟨_, IndexedSteinbergGroup.x_mem_rootNormalClosure hij ha,
      Subtype.ext ((coe_toElementarySubgroup _).trans (toStableGL_x hij a))⟩

/-- For a surjective ring homomorphism {lean}`f : R →+* S`, the canonical homomorphism
$`\operatorname{St}(R) \to \operatorname{GL}_{\infty}(R)` carries the kernel of
$`\operatorname{St}(f) \colon \operatorname{St}(R) \to \operatorname{St}(S)` onto
$`E_{\infty}(R, \ker f)`. -/
theorem map_toStableGL_ker_map {f : R →+* S} (hf : Function.Surjective f) :
    (IndexedSteinbergGroup.map (ι := ℕ) f).ker.map (toStableGL R) =
      relativeElementarySubgroup (ker f) := by
  rw [IndexedSteinbergGroup.ker_map_of_surjective hf, ← map_toStableGL_rootNormalClosure]
  congr 2
  ext
  simp [mem_ker]

/-- An element of $`\operatorname{St}(R)` whose image in $`\operatorname{St}(S)` lies in $`K_2(S)`
maps into the congruence subgroup $`\operatorname{GL}_{\infty}(R, \ker f)`. -/
theorem toStableGL_mem_congruenceSubgroup_ker (f : R →+* S) {y : SteinbergGroup R}
    (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker) :
    toStableGL R y ∈ congruenceSubgroup (ker f) := by
  rwa [← ker_map, MonoidHom.mem_ker, ← toStableGL_map]

end SteinbergGroup

namespace AlgebraicK2

open SteinbergGroup

variable {f : R →+* S} (hf : Function.Surjective f)

/-- The class in $`K_1(R, \ker f)` of the image in $`\operatorname{GL}_{\infty}(R)` of an element of
$`\operatorname{St}(R)` lifting $`K_2(S)`. -/
private def liftClass (f : R →+* S) :
    (toStableGL S).ker.comap (IndexedSteinbergGroup.map f) →* idealAlgebraicK1 (ker f) :=
  (idealAlgebraicK1.mk (ker f)).comp
    (((toStableGL R).comp (Subgroup.subtype _)).codRestrict _ fun y ↦
      toStableGL_mem_congruenceSubgroup_ker f y.property)

/-- {lean}`liftClass f y` is the class in $`K_1(R, \ker f)` of the image of {lean}`y` in
$`\operatorname{GL}_{\infty}(R)`. -/
private theorem liftClass_apply (y : (toStableGL S).ker.comap (IndexedSteinbergGroup.map f)) :
    liftClass f y = idealAlgebraicK1.mk (ker f)
      ⟨toStableGL R y, toStableGL_mem_congruenceSubgroup_ker f y.property⟩ := by
  simp [liftClass, MonoidHom.codRestrict_apply]

include hf in
/-- Lifts of the identity of $`K_2(S)` have trivial class: they lie in the kernel of
$`\operatorname{St}(f)`, whose image in $`\operatorname{GL}_{\infty}(R)` is
$`E_{\infty}(R, \ker f)`. -/
private theorem ker_subgroupComap_le_ker_liftClass :
    ((IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker).ker ≤ (liftClass f).ker := by
  intro y hy
  have hk : IndexedSteinbergGroup.map f (y : SteinbergGroup R) = 1 :=
    (MonoidHom.subgroupComap_apply_coe _ _ y).symm.trans
      (congrArg Subtype.val (MonoidHom.mem_ker.1 hy))
  rw [MonoidHom.mem_ker, liftClass_apply, idealAlgebraicK1.mk_eq_one_iff,
    ← map_toStableGL_ker_map hf]
  exact Subgroup.mem_map_of_mem _ (MonoidHom.mem_ker.2 hk)

/-- The *boundary homomorphism* $`K_2(S) \to K_1(R, \ker f)` of a surjective ring homomorphism
{lean}`f : R →+* S`: an element of $`K_2(S) \subseteq \operatorname{St}(S)` is lifted to
$`\operatorname{St}(R)`, and the image of the lift in $`\operatorname{GL}_{\infty}(R)` is congruent
to $`1` modulo {lean}`ker f`; its class in $`K_1(R, \ker f)` does not depend on the lift
({forward}`TauCeti.AlgebraicK2.boundary_mk`). For the quotient map $`R \to R / I`, whose kernel is
$`I` ({name}`TwoSidedIdeal.ker_ringCon_mk'`), this gives the boundary $`K_2(R / I) \to K_1(R, I)`
({forward}`TauCeti.AlgebraicK2.quotientBoundary`). -/
def boundary : AlgebraicK2 S →* idealAlgebraicK1 (ker f) :=
  ((IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker).liftOfSurjective
    ((IndexedSteinbergGroup.map f).subgroupComap_surjective _
      (IndexedSteinbergGroup.map_surjective hf))
    ⟨liftClass f, ker_subgroupComap_le_ker_liftClass hf⟩

/-- *The boundary does not depend on the lift.* For every $`y \in \operatorname{St}(R)` whose image
$`\operatorname{St}(f)(y)` lies in $`K_2(S)`, the boundary of $`\operatorname{St}(f)(y)` is the
class in $`K_1(R, \ker f)` of the image of {lean}`y` in $`\operatorname{GL}_{\infty}(R)`. -/
@[simp]
theorem boundary_mk (y : SteinbergGroup R)
    (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker) :
    boundary hf (⟨IndexedSteinbergGroup.map f y, hy⟩ : AlgebraicK2 S) =
      idealAlgebraicK1.mk (ker f) ⟨toStableGL R y, toStableGL_mem_congruenceSubgroup_ker f hy⟩ := by
  have hx : (⟨IndexedSteinbergGroup.map f y, hy⟩ : AlgebraicK2 S) =
      (IndexedSteinbergGroup.map f).subgroupComap (toStableGL S).ker ⟨y, hy⟩ :=
    Subtype.ext (MonoidHom.subgroupComap_apply_coe _ (toStableGL S).ker ⟨y, hy⟩).symm
  rw [hx, boundary, MonoidHom.liftOfRightInverse_comp_apply, liftClass_apply]

include hf in
/-- For surjective {lean}`f`, every element of $`K_2(S)` is $`\operatorname{St}(f)(y)` for some
$`y \in \operatorname{St}(R)`. Together with {name}`TauCeti.AlgebraicK2.boundary_mk` this computes
the boundary of an arbitrary element. -/
theorem exists_eq_mk_of_surjective (x : AlgebraicK2 S) :
    ∃ (y : SteinbergGroup R) (hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker),
      x = ⟨IndexedSteinbergGroup.map f y, hy⟩ := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := (IndexedSteinbergGroup.map f).subgroupComap_surjective _
    (IndexedSteinbergGroup.map_surjective hf) x
  exact ⟨y, hy, Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)⟩

/-- *Exactness of $`K_2(R) \to K_2(S) \to K_1(R, \ker f)` at $`K_2(S)`* for a surjective ring
homomorphism {lean}`f`: an element of $`K_2(S)` has trivial boundary exactly when it comes from
$`K_2(R)`. -/
theorem mulExact_map_boundary : Function.MulExact (map f) (boundary hf) := by
  intro x
  obtain ⟨y, hy, rfl⟩ := exists_eq_mk_of_surjective hf x
  rw [boundary_mk, idealAlgebraicK1.mk_eq_one_iff, ← map_toStableGL_ker_map hf]
  constructor
  · -- Correct the lift `y` by an element `k` of the kernel of `St(f)` with the same image.
    rintro ⟨k, hk, hyk⟩
    refine ⟨⟨y * k⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hyk, mul_inv_cancel]
    · rw [coe_map_apply, map_mul, map_inv, MonoidHom.mem_ker.1 hk, inv_one, mul_one]
  · rintro ⟨z, hz⟩
    rw [Subtype.ext_iff, coe_map_apply] at hz
    refine ⟨y * (z : SteinbergGroup R)⁻¹, MonoidHom.mem_ker.2 ?_, ?_⟩
    · rw [map_mul, map_inv, hz, mul_inv_cancel]
    · rw [map_mul, map_inv, toStableGL_coe, inv_one, mul_one]

/-- *Exactness of $`K_2(S) \to K_1(R, \ker f) \to K_1(R)` at $`K_1(R, \ker f)`* for a surjective
ring homomorphism {lean}`f`: a class of $`K_1(R, \ker f)` dies in $`K_1(R)` exactly when it is a
boundary. -/
theorem mulExact_boundary_toAlgebraicK1 :
    Function.MulExact (boundary hf) (idealAlgebraicK1.toAlgebraicK1 (ker f)) := by
  intro z
  obtain ⟨⟨g, hg⟩, rfl⟩ := idealAlgebraicK1.mk_surjective z
  rw [idealAlgebraicK1.toAlgebraicK1_mk_eq_one_iff, ← range_toStableGL]
  constructor
  · -- An elementary representative lifts to `St(R)`, and the lift reduces into `K₂(S)`.
    rintro ⟨y, rfl⟩
    have hy : IndexedSteinbergGroup.map f y ∈ (toStableGL S).ker := by
      rwa [MonoidHom.mem_ker, toStableGL_map, ← MonoidHom.mem_ker, ker_map]
    exact ⟨⟨_, hy⟩, boundary_mk hf y hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := exists_eq_mk_of_surjective hf x
    rw [boundary_mk, idealAlgebraicK1.mk_eq_mk_iff] at hx
    have he := relativeElementarySubgroup_le_elementarySubgroup hx
    rw [← range_toStableGL] at he
    simpa using mul_mem (MonoidHom.mem_range.2 ⟨y, rfl⟩) he

/-- The boundary vanishes on the image of $`K_2(R)`. -/
@[simp]
theorem boundary_map (x : AlgebraicK2 R) : boundary hf (map f x) = 1 :=
  ((mulExact_map_boundary hf) (map f x)).2 ⟨x, rfl⟩

/-- Boundaries vanish in $`K_1(R)`. -/
@[simp]
theorem toAlgebraicK1_boundary (x : AlgebraicK2 S) :
    idealAlgebraicK1.toAlgebraicK1 (ker f) (boundary hf x) = 1 :=
  ((mulExact_boundary_toAlgebraicK1 hf) (boundary hf x)).2 ⟨x, rfl⟩

/-! ### The quotient form $`K_2(R / I) \to K_1(R, I)` -/

section Quotient

variable (I : TwoSidedIdeal R)

/-- The *boundary homomorphism* $`K_2(R / I) \to K_1(R, I)` of a two-sided ideal {lean}`I`: the
boundary {name}`TauCeti.AlgebraicK2.boundary` of the quotient map $`R \to R / I`, transported along
the equality $`\ker (R \to R / I) = I` ({name}`TwoSidedIdeal.ker_ringCon_mk'`). -/
def quotientBoundary : AlgebraicK2 I.ringCon.Quotient →* idealAlgebraicK1 I :=
  (idealAlgebraicK1.map (RingHom.id R) fun _ hx ↦ (mem_comap _).2 ((ker_ringCon_mk' I).le hx)).comp
    (boundary I.ringCon.mk'_surjective)

/-- The boundary of $`\operatorname{St}(R \to R / I)(y) \in K_2(R / I)` is the class in $`K_1(R, I)`
of the image of {lean}`y` in $`\operatorname{GL}_{\infty}(R)`, whatever the lift {lean}`y`. -/
@[simp]
theorem quotientBoundary_mk (y : SteinbergGroup R)
    (hy : IndexedSteinbergGroup.map I.ringCon.mk' y ∈ (toStableGL I.ringCon.Quotient).ker) :
    quotientBoundary I (⟨IndexedSteinbergGroup.map I.ringCon.mk' y, hy⟩ : AlgebraicK2 _) =
      idealAlgebraicK1.mk I
        ⟨toStableGL R y, ker_ringCon_mk' I ▸ toStableGL_mem_congruenceSubgroup_ker _ hy⟩ := by
  rw [quotientBoundary, MonoidHom.comp_apply, boundary_mk, idealAlgebraicK1.map_mk]
  simp

/-- A property of the boundary of $`R \to R / I`, stated for an arbitrary target ideal, transfers to
{lean}`quotientBoundary I`: generalising the ideal $`\ker (R \to R / I) = I` turns the transport
into the identity. -/
private theorem quotientBoundary_of_boundary
    {P : ∀ J : TwoSidedIdeal R, (AlgebraicK2 I.ringCon.Quotient →* idealAlgebraicK1 J) → Prop}
    (h : P _ (boundary I.ringCon.mk'_surjective)) : P I (quotientBoundary I) := by
  suffices key : ∀ (J : TwoSidedIdeal R) (hJ : ker I.ringCon.mk' = J),
      P J ((idealAlgebraicK1.map (RingHom.id R) fun _ hx ↦ (mem_comap _).2 (hJ.le hx)).comp
        (boundary I.ringCon.mk'_surjective)) from
    key I (ker_ringCon_mk' I)
  rintro _ rfl
  rwa [idealAlgebraicK1.map_id, MonoidHom.id_comp]

/-- *Exactness of $`K_2(R) \to K_2(R / I) \to K_1(R, I)` at $`K_2(R / I)`*: an element of
$`K_2(R / I)` has trivial boundary exactly when it comes from $`K_2(R)`. -/
theorem mulExact_map_quotientBoundary :
    Function.MulExact (map I.ringCon.mk') (quotientBoundary I) :=
  quotientBoundary_of_boundary I (P := fun _ g ↦ Function.MulExact (map I.ringCon.mk') g)
    (mulExact_map_boundary _)

/-- *Exactness of $`K_2(R / I) \to K_1(R, I) \to K_1(R)` at $`K_1(R, I)`*: a class of $`K_1(R, I)`
dies in $`K_1(R)` exactly when it is a boundary. This continues
{name}`TauCeti.idealAlgebraicK1.mulExact_toAlgebraicK1_map_mk'` to the left. -/
theorem mulExact_quotientBoundary_toAlgebraicK1 :
    Function.MulExact (quotientBoundary I) (idealAlgebraicK1.toAlgebraicK1 I) :=
  quotientBoundary_of_boundary I
    (P := fun J g ↦ Function.MulExact g (idealAlgebraicK1.toAlgebraicK1 J))
    (mulExact_boundary_toAlgebraicK1 _)

/-- The boundary $`K_2(R / I) \to K_1(R, I)` vanishes on the image of $`K_2(R)`. -/
@[simp]
theorem quotientBoundary_map (x : AlgebraicK2 R) : quotientBoundary I (map I.ringCon.mk' x) = 1 :=
  ((mulExact_map_quotientBoundary I) (map I.ringCon.mk' x)).2 ⟨x, rfl⟩

/-- Boundaries of $`K_2(R / I)` vanish in $`K_1(R)`. -/
@[simp]
theorem toAlgebraicK1_quotientBoundary (x : AlgebraicK2 I.ringCon.Quotient) :
    idealAlgebraicK1.toAlgebraicK1 I (quotientBoundary I x) = 1 :=
  ((mulExact_quotientBoundary_toAlgebraicK1 I) (quotientBoundary I x)).2 ⟨x, rfl⟩

end Quotient

end AlgebraicK2

end TauCeti
