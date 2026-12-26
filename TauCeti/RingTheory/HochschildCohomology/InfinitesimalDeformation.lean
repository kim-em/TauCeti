/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinitesimal deformations of an algebra and $`\mathrm{HH}^2(A, A)`

Let $`A` be an associative algebra over a commutative ring $`R`, and write
$`A[\varepsilon] = A \oplus \varepsilon A` for its extension of scalars to the dual numbers
$`R[\varepsilon] = R[X]/(X^2)`, modelled on $`A \times A` with $`\varepsilon \cdot (a, b) = (0, a)`.
An $`R[\varepsilon]`-bilinear multiplication on $`A[\varepsilon]` that reduces to the multiplication
of $`A` modulo $`\varepsilon` is determined by its values $`ac + \varepsilon \varphi(a, c)` on $`A`,
so it is

$`(a + \varepsilon b)(c + \varepsilon d) = ac + \varepsilon(ad + bc + \varphi(a, c))`
({forward (full := TauCeti.infinitesimalDeformationMul)}`infinitesimalDeformationMul`)

for an $`R`-bilinear map $`\varphi`, a Hochschild $`2`-cochain of $`A` with coefficients in $`A`.
Following Gerstenhaber, $`\varphi` is an *infinitesimal deformation* of $`A`
({forward (full := TauCeti.IsInfinitesimalDeformation)}`IsInfinitesimalDeformation`) when this
multiplication is associative. Expanding both sides, associativity says exactly that

$`a \varphi(b, c) - \varphi(ab, c) + \varphi(a, bc) - \varphi(a, b) c = 0`,

that is, that $`\varphi` is a Hochschild $`2`-cocycle
({forward (full := TauCeti.isInfinitesimalDeformation_iff_mem_hochschildBimoduleCocycles)}`isInfinitesimalDeformation_iff_mem_hochschildBimoduleCocycles`).
The deformed algebra is then unital with unit $`1 - \varepsilon \varphi(1, 1)`
({forward (full := TauCeti.infinitesimalDeformationMul_one_sub_left)}`infinitesimalDeformationMul_one_sub_left`,
{forward (full := TauCeti.infinitesimalDeformationMul_one_sub_right)}`infinitesimalDeformationMul_one_sub_right`).

Two deformations $`\varphi` and $`\psi` are equivalent when some $`R[\varepsilon]`-linear map
$`F : A[\varepsilon] \to A[\varepsilon]` reducing to the identity modulo $`\varepsilon` carries the
first multiplication to the second
({forward (full := TauCeti.IsInfinitesimalEquivalence)}`IsInfinitesimalEquivalence`). Such a map is
$`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))` for an $`R`-linear $`g : A \to A`, and it is
multiplicative exactly when $`\varphi - \psi` is the Hochschild coboundary of $`g`
({forward (full := TauCeti.isInfinitesimalEquivalence_iff)}`isInfinitesimalEquivalence_iff`). Hence
two deformations are equivalent exactly when they differ by a coboundary
({forward (full := TauCeti.infinitesimallyEquivalent_iff_sub_mem_hochschildBimoduleCoboundaries)}`infinitesimallyEquivalent_iff_sub_mem_hochschildBimoduleCoboundaries`),
and the equivalence classes of infinitesimal deformations are the elements of the Hochschild
cohomology $`\mathrm{HH}^2(A, A)`
({forward (full := TauCeti.InfinitesimalDeformation.equivHochschildBimoduleCohomology)}`InfinitesimalDeformation.equivHochschildBimoduleCohomology`).

## Main definitions

* {forward}`TauCeti.infinitesimalDeformationMul`: the multiplication on
  $`A[\varepsilon] = A \times A` deformed by a Hochschild $`2`-cochain.
* {forward}`TauCeti.IsInfinitesimalDeformation`: the deformed multiplication is associative.
* {forward}`TauCeti.IsInfinitesimalEquivalence`: an $`R[\varepsilon]`-linear map reducing to the
  identity which carries one deformed multiplication to another.
* {forward}`TauCeti.InfinitesimallyEquivalent`: two deformations related by such a map.
* {forward}`TauCeti.InfinitesimalDeformation`: the infinitesimal deformations of $`A`, with the
  setoid {forward}`TauCeti.InfinitesimalDeformation.setoid` of infinitesimal equivalence, and
  {forward}`TauCeti.InfinitesimalDeformation.cocycleEquiv` identifying them with Hochschild
  $`2`-cocycles.

## Main results

* {forward}`TauCeti.isInfinitesimalDeformation_iff_mem_hochschildBimoduleCocycles`: infinitesimal
  deformations are the Hochschild $`2`-cocycles.
* {forward}`TauCeti.zero_infinitesimalDeformationMul`,
  {forward}`TauCeti.add_infinitesimalDeformationMul`,
  {forward}`TauCeti.smul_infinitesimalDeformationMul` and their right-hand versions: the deformed
  multiplication is $`R`-bilinear.
* {forward}`TauCeti.IsInfinitesimalEquivalence.apply_eq`: infinitesimal equivalences are shears
  $`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))`, and
  {forward}`TauCeti.IsInfinitesimalEquivalence.exists_inverse`: they are invertible, over any
  additive group $`A` with a multiplication.
* {forward}`TauCeti.InfinitesimallyEquivalent.refl`,
  {forward}`TauCeti.InfinitesimallyEquivalent.symm` and
  {forward}`TauCeti.InfinitesimallyEquivalent.trans`: infinitesimal equivalence is an equivalence
  relation.
* {forward}`TauCeti.isInfinitesimalEquivalence_iff`: the equivalences are the maps
  $`id + \varepsilon g` for which $`\varphi - \psi = \delta g`.
* {forward}`TauCeti.infinitesimallyEquivalent_iff_sub_mem_hochschildBimoduleCoboundaries`:
  deformations are equivalent exactly when they differ by a Hochschild coboundary.
* {forward}`TauCeti.InfinitesimalDeformation.equivHochschildBimoduleCohomology`: equivalence classes
  of infinitesimal deformations correspond to the elements of $`\mathrm{HH}^2(A, A)`.

## References

* M. Gerstenhaber, _On the deformation of rings and algebras_, Annals of Mathematics 79 (1964),
  59--103.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

section Deformation

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Mul A] [Module R A]

/-- The multiplication
$`(a + \varepsilon b)(c + \varepsilon d) = ac + \varepsilon(ad + bc + \varphi(a, c))` on
$`A[\varepsilon]`, modelled on $`A \times A`, deformed by the Hochschild $`2`-cochain {lean}`φ`.
Every $`R[\varepsilon]`-bilinear multiplication on $`A[\varepsilon]` reducing to the multiplication
of {lean}`A` modulo $`\varepsilon` has this form. -/
def infinitesimalDeformationMul (φ : (Fin 2 → A) →ₘₗ[R] A) (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + φ ![x.1, y.1])

/-- Modulo $`\varepsilon`, the deformed multiplication is the multiplication of {lean}`A`. -/
@[simp]
theorem infinitesimalDeformationMul_fst (φ : (Fin 2 → A) →ₘₗ[R] A) (x y : A × A) :
    (infinitesimalDeformationMul φ x y).1 = x.1 * y.1 := by
  rw [infinitesimalDeformationMul]

/-- The $`\varepsilon`-component of the deformed multiplication. -/
@[simp]
theorem infinitesimalDeformationMul_snd (φ : (Fin 2 → A) →ₘₗ[R] A) (x y : A × A) :
    (infinitesimalDeformationMul φ x y).2 = x.1 * y.2 + x.2 * y.1 + φ ![x.1, y.1] := by
  rw [infinitesimalDeformationMul]

/-- A Hochschild $`2`-cochain {lean}`φ` is an *infinitesimal deformation* of {lean}`A` when the
multiplication $`\mu + \varepsilon\varphi` on $`A[\varepsilon]` is associative. -/
def IsInfinitesimalDeformation (φ : (Fin 2 → A) →ₘₗ[R] A) : Prop :=
  ∀ x y z : A × A, infinitesimalDeformationMul φ (infinitesimalDeformationMul φ x y) z =
    infinitesimalDeformationMul φ x (infinitesimalDeformationMul φ y z)

/-- Unfolding {name}`TauCeti.IsInfinitesimalDeformation`: the deformed multiplication is
associative. -/
theorem isInfinitesimalDeformation_iff {φ : (Fin 2 → A) →ₘₗ[R] A} :
    IsInfinitesimalDeformation φ ↔
      ∀ x y z : A × A, infinitesimalDeformationMul φ (infinitesimalDeformationMul φ x y) z =
        infinitesimalDeformationMul φ x (infinitesimalDeformationMul φ y z) :=
  Iff.rfl

variable (R A) in
/-- The *infinitesimal deformations* of {lean}`A`: the Hochschild $`2`-cochains $`\varphi` for which
the multiplication $`\mu + \varepsilon\varphi` on $`A[\varepsilon]` is associative. -/
abbrev InfinitesimalDeformation : Type _ :=
  {φ : (Fin 2 → A) →ₘₗ[R] A // IsInfinitesimalDeformation φ}

/-- An *infinitesimal equivalence* from the deformation $`\mu + \varepsilon\varphi` to
$`\mu + \varepsilon\psi`: an {lean}`R`-linear map $`F : A[\varepsilon] \to A[\varepsilon]` which
reduces to the identity modulo $`\varepsilon`, commutes with multiplication by $`\varepsilon`,
$`\varepsilon \cdot (a, b) = (0, a)`, and carries the first deformed multiplication to the second.
-/
structure IsInfinitesimalEquivalence (φ ψ : (Fin 2 → A) →ₘₗ[R] A) (F : A × A →ₗ[R] A × A) :
    Prop where
  /-- {lean}`F` reduces to the identity modulo $`\varepsilon`. -/
  fst_apply (x : A × A) : (F x).1 = x.1
  /-- {lean}`F` commutes with multiplication by $`\varepsilon`, given that it reduces to the
  identity. -/
  apply_zero_prod (a : A) : F (0, a) = (0, a)
  /-- {lean}`F` carries $`\mu + \varepsilon\varphi` to $`\mu + \varepsilon\psi`. -/
  map_mul (x y : A × A) :
    F (infinitesimalDeformationMul φ x y) = infinitesimalDeformationMul ψ (F x) (F y)

/-- Two Hochschild $`2`-cochains are *infinitesimally equivalent* when some infinitesimal
equivalence carries the first deformed multiplication to the second. -/
def InfinitesimallyEquivalent (φ ψ : (Fin 2 → A) →ₘₗ[R] A) : Prop :=
  ∃ F : A × A →ₗ[R] A × A, IsInfinitesimalEquivalence φ ψ F

/-- Unfolding {name}`TauCeti.InfinitesimallyEquivalent`: some infinitesimal equivalence exists. -/
theorem infinitesimallyEquivalent_iff {φ ψ : (Fin 2 → A) →ₘₗ[R] A} :
    InfinitesimallyEquivalent φ ψ ↔ ∃ F : A × A →ₗ[R] A × A, IsInfinitesimalEquivalence φ ψ F :=
  Iff.rfl

/-- The identity is an infinitesimal equivalence from a deformation to itself. -/
theorem IsInfinitesimalEquivalence.refl (φ : (Fin 2 → A) →ₘₗ[R] A) :
    IsInfinitesimalEquivalence φ φ LinearMap.id where
  fst_apply _ := by simp
  apply_zero_prod _ := by simp
  map_mul _ _ := by simp

/-- Infinitesimal equivalences compose. -/
theorem IsInfinitesimalEquivalence.comp {φ ψ χ : (Fin 2 → A) →ₘₗ[R] A}
    {F G : A × A →ₗ[R] A × A} (hF : IsInfinitesimalEquivalence φ ψ F)
    (hG : IsInfinitesimalEquivalence ψ χ G) : IsInfinitesimalEquivalence φ χ (G ∘ₗ F) where
  fst_apply x := by rw [LinearMap.comp_apply, hG.fst_apply, hF.fst_apply]
  apply_zero_prod a := by rw [LinearMap.comp_apply, hF.apply_zero_prod, hG.apply_zero_prod]
  map_mul x y := by simp only [LinearMap.comp_apply, hF.map_mul, hG.map_mul]

/-- Every Hochschild $`2`-cochain is infinitesimally equivalent to itself. -/
@[refl]
theorem InfinitesimallyEquivalent.refl (φ : (Fin 2 → A) →ₘₗ[R] A) :
    InfinitesimallyEquivalent φ φ :=
  ⟨_, .refl φ⟩

/-- Infinitesimal equivalence is transitive. -/
@[trans]
theorem InfinitesimallyEquivalent.trans {φ ψ χ : (Fin 2 → A) →ₘₗ[R] A}
    (h₁ : InfinitesimallyEquivalent φ ψ) (h₂ : InfinitesimallyEquivalent ψ χ) :
    InfinitesimallyEquivalent φ χ :=
  let ⟨_, hF⟩ := h₁
  let ⟨_, hG⟩ := h₂
  ⟨_, hF.comp hG⟩

/-- *Infinitesimal equivalences are shears*: an infinitesimal equivalence {lean}`F` is
$`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))` for
$`g = \operatorname{snd} \circ F \circ \operatorname{inl}`. -/
theorem IsInfinitesimalEquivalence.apply_eq {φ ψ : (Fin 2 → A) →ₘₗ[R] A}
    {F : A × A →ₗ[R] A × A} (hF : IsInfinitesimalEquivalence φ ψ F) (x : A × A) :
    F x = (x.1, x.2 + (LinearMap.snd R A A ∘ₗ F ∘ₗ LinearMap.inl R A A) x.1) := by
  have hx : F x = F (x.1, 0) + F (0, x.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine Prod.ext (hF.fst_apply x) ?_
  rw [hx, Prod.snd_add, hF.apply_zero_prod, add_comm]
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.snd_apply]

end Deformation

section Inverse

variable {R A : Type*} [Semiring R] [AddCommGroup A] [Mul A] [Module R A]

/-- *Inverse of an infinitesimal equivalence.* An infinitesimal equivalence {lean}`F` from
$`\mu + \varepsilon\varphi` to $`\mu + \varepsilon\psi` has a two-sided inverse which is an
infinitesimal equivalence from $`\mu + \varepsilon\psi` to $`\mu + \varepsilon\varphi`: if {lean}`F`
is the shear $`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))`, its inverse is the shear for
$`-g`. -/
theorem IsInfinitesimalEquivalence.exists_inverse {φ ψ : (Fin 2 → A) →ₘₗ[R] A}
    {F : A × A →ₗ[R] A × A} (hF : IsInfinitesimalEquivalence φ ψ F) :
    ∃ G : A × A →ₗ[R] A × A, IsInfinitesimalEquivalence ψ φ G ∧ G ∘ₗ F = LinearMap.id ∧
      F ∘ₗ G = LinearMap.id := by
  set g := LinearMap.snd R A A ∘ₗ F ∘ₗ LinearMap.inl R A A
  set G := LinearMap.id - LinearMap.inr R A A ∘ₗ g ∘ₗ LinearMap.fst R A A
  have hG (x : A × A) : G x = (x.1, x.2 - g x.1) := by
    simp [G, Prod.ext_iff]
  have hGF (x : A × A) : G (F x) = x := by
    rw [hG, hF.apply_eq x, add_sub_cancel_right]
  have hFG (x : A × A) : F (G x) = x := by
    rw [hF.apply_eq, hG, sub_add_cancel]
  refine ⟨G, ⟨fun x ↦ by rw [hG], fun a ↦ by rw [hG, map_zero, sub_zero], fun x y ↦ ?_⟩,
    LinearMap.ext hGF, LinearMap.ext hFG⟩
  rw [← hFG x, ← hFG y, ← hF.map_mul, hGF, hGF, hGF]

/-- Infinitesimal equivalence is symmetric. -/
@[symm]
theorem InfinitesimallyEquivalent.symm {φ ψ : (Fin 2 → A) →ₘₗ[R] A}
    (h : InfinitesimallyEquivalent φ ψ) : InfinitesimallyEquivalent ψ φ :=
  let ⟨_, hF⟩ := h
  let ⟨G, hG, _⟩ := hF.exists_inverse
  ⟨G, hG⟩

namespace InfinitesimalDeformation

variable (R A) in
/-- Infinitesimal equivalence, as an equivalence relation on infinitesimal deformations. -/
def setoid : Setoid (InfinitesimalDeformation R A) where
  r φ ψ := InfinitesimallyEquivalent φ.val ψ.val
  iseqv := ⟨fun φ ↦ .refl φ.val, .symm, .trans⟩

/-- Two infinitesimal deformations are related by {name}`TauCeti.InfinitesimalDeformation.setoid`
exactly when they are infinitesimally equivalent. -/
theorem setoid_r_iff {φ ψ : InfinitesimalDeformation R A} :
    (setoid R A) φ ψ ↔ InfinitesimallyEquivalent φ.val ψ.val :=
  Iff.rfl

end InfinitesimalDeformation

end Inverse

section Bilinear

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- $`0` is absorbing on the left for the deformed multiplication. -/
@[simp]
theorem zero_infinitesimalDeformationMul {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (φ : (Fin 2 → A) →ₘₗ[R] A) (y : A × A) :
    infinitesimalDeformationMul φ 0 y = 0 :=
  Prod.ext (by simp) (by simp [φ.map_coord_zero (m := ![0, y.1]) 0 rfl])

/-- $`0` is absorbing on the right for the deformed multiplication. -/
@[simp]
theorem infinitesimalDeformationMul_zero {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (φ : (Fin 2 → A) →ₘₗ[R] A) (x : A × A) :
    infinitesimalDeformationMul φ x 0 = 0 :=
  Prod.ext (by simp) (by simp [φ.map_coord_zero (m := ![x.1, 0]) 1 rfl])

/-- The deformed product of two elements of $`A \subseteq A[\varepsilon]` is
$`ab + \varepsilon \varphi(a, b)`. -/
@[simp]
theorem infinitesimalDeformationMul_mk_zero_mk_zero {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module R A] (φ : (Fin 2 → A) →ₘₗ[R] A) (a b : A) :
    infinitesimalDeformationMul φ (a, 0) (b, 0) = (a * b, φ ![a, b]) :=
  Prod.ext rfl (by simp)

/-- The deformed multiplication is additive in its first argument. -/
theorem add_infinitesimalDeformationMul [Mul A] [RightDistribClass A] (φ : (Fin 2 → A) →ₘₗ[R] A)
    (x x' y : A × A) :
    infinitesimalDeformationMul φ (x + x') y =
      infinitesimalDeformationMul φ x y + infinitesimalDeformationMul φ x' y := by
  refine Prod.ext (by simp [add_mul]) ?_
  simp only [infinitesimalDeformationMul_snd, Prod.fst_add, Prod.snd_add, Prod.snd_add, add_mul,
    φ.map_vecCons_add_left]
  abel

/-- The deformed multiplication is additive in its second argument. -/
theorem infinitesimalDeformationMul_add [Mul A] [LeftDistribClass A] (φ : (Fin 2 → A) →ₘₗ[R] A)
    (x y y' : A × A) :
    infinitesimalDeformationMul φ x (y + y') =
      infinitesimalDeformationMul φ x y + infinitesimalDeformationMul φ x y' := by
  refine Prod.ext (by simp [mul_add]) ?_
  simp only [infinitesimalDeformationMul_snd, Prod.fst_add, Prod.snd_add, mul_add,
    φ.map_vecCons_add_right]
  abel

/-- The deformed multiplication is {lean}`R`-linear in its first argument. -/
theorem smul_infinitesimalDeformationMul [Mul A] [IsScalarTower R A A] (φ : (Fin 2 → A) →ₘₗ[R] A)
    (c : R) (x y : A × A) :
    infinitesimalDeformationMul φ (c • x) y = c • infinitesimalDeformationMul φ x y :=
  Prod.ext (by simp [smul_mul_assoc])
    (by simp [smul_mul_assoc, φ.map_vecCons_smul_left, smul_add])

/-- The deformed multiplication is {lean}`R`-linear in its second argument. -/
theorem infinitesimalDeformationMul_smul [Mul A] [SMulCommClass R A A] (φ : (Fin 2 → A) →ₘₗ[R] A)
    (c : R) (x y : A × A) :
    infinitesimalDeformationMul φ x (c • y) = c • infinitesimalDeformationMul φ x y :=
  Prod.ext (by simp [mul_smul_comm])
    (by simp [mul_smul_comm, φ.map_vecCons_smul_right, smul_add])

end Bilinear

section Unit

variable {R A : Type*} [Semiring R] [NonAssocRing A] [Module R A]

/-- For an infinitesimal deformation {lean}`φ`, $`\varphi(1, a) = \varphi(1, 1) a`: compare the
$`\varepsilon`-components of $`((1, 0)(1, 0))(a, 0)` and $`(1, 0)((1, 0)(a, 0))`. -/
private theorem apply_one_left {φ : (Fin 2 → A) →ₘₗ[R] A} (hφ : IsInfinitesimalDeformation φ)
    (a : A) : φ ![1, a] = φ ![1, 1] * a := by
  have h := congrArg Prod.snd (hφ (1, 0) (1, 0) (a, 0))
  simp only [infinitesimalDeformationMul_mk_zero_mk_zero, infinitesimalDeformationMul_snd,
    mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
  simpa using h.symm

/-- For an infinitesimal deformation {lean}`φ`, $`\varphi(a, 1) = a \varphi(1, 1)`: compare the
$`\varepsilon`-components of $`((a, 0)(1, 0))(1, 0)` and $`(a, 0)((1, 0)(1, 0))`. -/
private theorem apply_one_right {φ : (Fin 2 → A) →ₘₗ[R] A} (hφ : IsInfinitesimalDeformation φ)
    (a : A) : φ ![a, 1] = a * φ ![1, 1] := by
  have h := congrArg Prod.snd (hφ (a, 0) (1, 0) (1, 0))
  simp only [infinitesimalDeformationMul_mk_zero_mk_zero, infinitesimalDeformationMul_snd,
    mul_zero, add_zero, zero_add, mul_one] at h
  simpa using h

/-- For an infinitesimal deformation {lean}`φ`, the element $`1 - \varepsilon \varphi(1, 1)` is a
left unit for the deformed multiplication. -/
@[simp]
theorem infinitesimalDeformationMul_one_sub_left {φ : (Fin 2 → A) →ₘₗ[R] A}
    (hφ : IsInfinitesimalDeformation φ) (x : A × A) :
    infinitesimalDeformationMul φ (1, -φ ![1, 1]) x = x := by
  refine Prod.ext (one_mul _) ?_
  rw [infinitesimalDeformationMul_snd, apply_one_left hφ x.1, neg_mul, one_mul,
    neg_add_cancel_right]

/-- For an infinitesimal deformation {lean}`φ`, the element $`1 - \varepsilon \varphi(1, 1)` is a
right unit for the deformed multiplication. -/
@[simp]
theorem infinitesimalDeformationMul_one_sub_right {φ : (Fin 2 → A) →ₘₗ[R] A}
    (hφ : IsInfinitesimalDeformation φ) (x : A × A) :
    infinitesimalDeformationMul φ x (1, -φ ![1, 1]) = x := by
  refine Prod.ext (mul_one _) ?_
  rw [infinitesimalDeformationMul_snd, apply_one_right hφ x.1, mul_neg, mul_one]
  abel

end Unit

section Cocycle

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- *Infinitesimal deformations are Hochschild $`2`-cocycles*: the multiplication
$`\mu + \varepsilon\varphi` on $`A[\varepsilon]` is associative exactly when {lean}`φ` is a
Hochschild $`2`-cocycle of {lean}`A` with coefficients in {lean}`A`. -/
theorem isInfinitesimalDeformation_iff_mem_hochschildBimoduleCocycles
    {φ : (Fin 2 → A) →ₘₗ[R] A} :
    IsInfinitesimalDeformation φ ↔ φ ∈ hochschildBimoduleCocycles R A A 2 := by
  -- With coefficients in `A`, the cocycle condition reads
  -- `a φ(b, c) - φ(ab, c) + φ(a, bc) - φ(a, b) c = 0`.
  simp only [mem_hochschildBimoduleCocycles_two_iff, smul_eq_mul, op_smul_eq_mul]
  refine ⟨fun h a b c ↦ ?_, fun h x y z ↦ ?_⟩
  · have h₂ := congrArg Prod.snd (h (a, 0) (b, 0) (c, 0))
    simp only [infinitesimalDeformationMul_mk_zero_mk_zero, infinitesimalDeformationMul_snd,
      mul_zero, zero_mul, add_zero, zero_add] at h₂
    rw [← neg_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.2 h₂)
    abel
  · have h₃ := h x.1 y.1 z.1
    refine Prod.ext (mul_assoc _ _ _) ?_
    simp only [infinitesimalDeformationMul_snd, infinitesimalDeformationMul_fst]
    rw [← sub_eq_zero, ← neg_eq_zero]
    refine Eq.trans ?_ h₃
    noncomm_ring

end Cocycle

section Equivalence

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The coboundary of the $`1`-cochain {lean}`g`, written with tuples {lean}`![a, b]`. -/
private theorem hochschildBimoduleCoboundary_ofSubsingleton_vecCons (g : A →ₗ[R] A) (a b : A) :
    hochschildBimoduleCoboundary R A A 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A A 0 g) ![a, b] =
      a * g b - g (a * b) + g a * b := by
  rw [hochschildBimoduleCoboundary_ofSubsingleton]
  simp

/-- The map $`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))` multiplies like an infinitesimal
equivalence from {lean}`φ` to {lean}`ψ` exactly when $`\varphi - \psi` is the coboundary of
{lean}`g`. -/
private theorem map_mul_iff (φ ψ : (Fin 2 → A) →ₘₗ[R] A) (g : A →ₗ[R] A) :
    (∀ x y : A × A,
      ((infinitesimalDeformationMul φ x y).1,
          (infinitesimalDeformationMul φ x y).2 + g (infinitesimalDeformationMul φ x y).1) =
        infinitesimalDeformationMul ψ (x.1, x.2 + g x.1) (y.1, y.2 + g y.1)) ↔
      φ - ψ = hochschildBimoduleCoboundary R A A 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A A 0 g) := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext v
    rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm,
      hochschildBimoduleCoboundary_ofSubsingleton_vecCons, sub_apply]
    have h₂ := congrArg Prod.snd (h (v 0, 0) (v 1, 0))
    simp only [infinitesimalDeformationMul_mk_zero_mk_zero, infinitesimalDeformationMul_snd,
      zero_add] at h₂
    rw [eq_sub_of_add_eq h₂]
    abel
  · have h₂ := congrArg (· ![x.1, y.1]) h
    simp only [sub_apply,
      hochschildBimoduleCoboundary_ofSubsingleton_vecCons] at h₂
    refine Prod.ext rfl ?_
    simp only [infinitesimalDeformationMul_snd, infinitesimalDeformationMul_fst, mul_add, add_mul]
    rw [sub_eq_iff_eq_add] at h₂
    rw [h₂]
    abel

/-- The infinitesimal equivalences from $`\mu + \varepsilon\varphi` to $`\mu + \varepsilon\psi` are
the maps $`a + \varepsilon b \mapsto a + \varepsilon(b + g(a))` for the {lean}`R`-linear maps
$`g : A \to A` whose Hochschild coboundary is $`\varphi - \psi`. -/
theorem isInfinitesimalEquivalence_iff {φ ψ : (Fin 2 → A) →ₘₗ[R] A}
    {F : A × A →ₗ[R] A × A} :
    IsInfinitesimalEquivalence φ ψ F ↔
      ∃ g : A →ₗ[R] A, (∀ x : A × A, F x = (x.1, x.2 + g x.1)) ∧
        φ - ψ = hochschildBimoduleCoboundary R A A 1
          (MultilinearMap.ofSubsingleton (RingHom.id R) A A 0 g) := by
  refine ⟨fun hF ↦ ?_, fun ⟨g, hFg, hg⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ : ∃ g : A →ₗ[R] A, ∀ x : A × A, F x = (x.1, x.2 + g x.1) :=
      ⟨_, hF.apply_eq⟩
    refine ⟨g, hg, (map_mul_iff φ ψ g).1 fun x y ↦ ?_⟩
    have h := hF.map_mul x y
    rwa [hg x, hg y, hg] at h
  · refine ⟨fun x ↦ by rw [hFg], fun a ↦ by rw [hFg, map_zero, add_zero], fun x y ↦ ?_⟩
    simp only [hFg]
    exact (map_mul_iff φ ψ g).2 hg x y

/-- *Equivalent infinitesimal deformations differ by a coboundary*: two Hochschild
$`2`-cochains are infinitesimally equivalent exactly when their difference is a Hochschild
coboundary. -/
theorem infinitesimallyEquivalent_iff_sub_mem_hochschildBimoduleCoboundaries
    {φ ψ : (Fin 2 → A) →ₘₗ[R] A} :
    InfinitesimallyEquivalent φ ψ ↔ φ - ψ ∈ hochschildBimoduleCoboundaries R A A 2 := by
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨g, -, hg⟩ := isInfinitesimalEquivalence_iff.1 hF
    exact ⟨_, hg.symm⟩
  · rintro ⟨χ, hχ⟩
    obtain ⟨g, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id R) A A (0 : Fin 1)).surjective χ
    exact ⟨LinearMap.id + LinearMap.inr R A A ∘ₗ g ∘ₗ LinearMap.fst R A A,
      isInfinitesimalEquivalence_iff.2 ⟨g, fun x ↦ by simp [Prod.ext_iff], hχ.symm⟩⟩

namespace InfinitesimalDeformation

variable (R A) in
/-- *Infinitesimal deformations are Hochschild $`2`-cocycles*, as subtypes of the
$`2`-cochains. -/
def cocycleEquiv : InfinitesimalDeformation R A ≃ hochschildBimoduleCocycles R A A 2 :=
  Equiv.subtypeEquivRight fun _ ↦ isInfinitesimalDeformation_iff_mem_hochschildBimoduleCocycles

/-- The cocycle of an infinitesimal deformation is its underlying cochain. -/
@[simp]
theorem coe_cocycleEquiv (φ : InfinitesimalDeformation R A) :
    (cocycleEquiv R A φ : _) = φ.val := by
  simp [cocycleEquiv]

/-- The underlying cochain of the deformation of a cocycle is the cocycle. -/
@[simp]
theorem val_cocycleEquiv_symm (ψ : hochschildBimoduleCocycles R A A 2) :
    ((cocycleEquiv R A).symm ψ).val = ψ := by
  simp [cocycleEquiv]

end InfinitesimalDeformation

end Equivalence

section Cohomology

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace InfinitesimalDeformation

/-- Two infinitesimal deformations are equivalent exactly when their cocycles have the same
class in $`\mathrm{HH}^2(A, A)`. -/
theorem infinitesimallyEquivalent_iff_mk_eq_mk {φ ψ : InfinitesimalDeformation R A} :
    InfinitesimallyEquivalent φ.val ψ.val ↔
      hochschildBimoduleCohomology.mk R A A 2 (cocycleEquiv R A φ) =
        hochschildBimoduleCohomology.mk R A A 2 (cocycleEquiv R A ψ) := by
  rw [hochschildBimoduleCohomology.mk_eq_mk_iff,
    infinitesimallyEquivalent_iff_sub_mem_hochschildBimoduleCoboundaries, coe_cocycleEquiv,
    coe_cocycleEquiv]

variable (R A) in
/-- *$`\mathrm{HH}^2` classifies infinitesimal deformations*: the equivalence classes of
infinitesimal deformations of {lean}`A` correspond to the elements of the Hochschild cohomology
$`\mathrm{HH}^2(A, A)`, by sending a deformation $`\mu + \varepsilon\varphi` to the class of the
cocycle $`\varphi`. -/
def equivHochschildBimoduleCohomology :
    Quotient (setoid R A) ≃ hochschildBimoduleCohomology R A A 2 :=
  (Quotient.congrRight fun _ _ ↦ setoid_r_iff.trans infinitesimallyEquivalent_iff_mk_eq_mk).trans
    (Setoid.quotientKerEquivOfSurjective (fun φ ↦ hochschildBimoduleCohomology.mk R A A 2
      (cocycleEquiv R A φ))
      ((hochschildBimoduleCohomology.mk_surjective R A A 2).comp (cocycleEquiv R A).surjective))

/-- The class in $`\mathrm{HH}^2(A, A)` of the equivalence class of a deformation {lean}`φ` is the
cohomology class of the cocycle {lean}`φ`. -/
@[simp]
theorem equivHochschildBimoduleCohomology_mk (φ : InfinitesimalDeformation R A) :
    equivHochschildBimoduleCohomology R A ⟦φ⟧ =
      hochschildBimoduleCohomology.mk R A A 2 (cocycleEquiv R A φ) := by
  rw [equivHochschildBimoduleCohomology]
  rfl

/-- The equivalence class of deformations corresponding to the class of a cocycle {lean}`ψ` is that
of the deformation $`\mu + \varepsilon\psi`. -/
@[simp]
theorem equivHochschildBimoduleCohomology_symm_mk (ψ : hochschildBimoduleCocycles R A A 2) :
    (equivHochschildBimoduleCohomology R A).symm (hochschildBimoduleCohomology.mk R A A 2 ψ) =
      ⟦(cocycleEquiv R A).symm ψ⟧ := by
  rw [Equiv.symm_apply_eq, equivHochschildBimoduleCohomology_mk, Equiv.apply_symm_apply]

end InfinitesimalDeformation

end Cohomology

end TauCeti
