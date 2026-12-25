/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Prod.Shear
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Parabolic.Levi
import scripts.DocRoles

set_option doc.verso true

/-!
# Radical elements and the Levi decomposition of the Siegel parabolic subgroup

For a commutative ring $`R` with involution $`\sigma` and $`\varepsilon = \pm1`, the hyperbolic
signed hermitian space $`H^{\iota}` on $`(\iota \to R) \times (\iota \to R)` has the first
coordinate subspace $`L = \{(x, 0)\}` as a Lagrangian
({name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Lagrangian")}`TauCeti.SignedHermitianSpace.isLagrangian_range_inl_hyperbolic`),
and every finite-dimensional Lagrangian of a signed hermitian space over a field with nontrivial
involution $`\sigma` is the image of $`L` under a complete hyperbolic splitting
({name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Lagrangian")}`TauCeti.SignedHermitianSpace.IsLagrangian.exists_isometryEquiv_map_range_inl_eq`).
The stabilizer of $`L` in the unitary group is the Siegel parabolic subgroup of the splitting. This
file constructs the elements of its unipotent radical and the conjugation action of the Levi
elements on them, proves the Levi decomposition $`P = N \rtimes M`, and transports all of this to a
complete hyperbolic splitting $`e : H^{\iota} \cong H`.

* The *radical element* $`n(\beta)` ({forward}`TauCeti.SignedHermitianSpace.hyperbolicRadical`), for
  a matrix $`\beta`, is the shear $`(x, y) \mapsto (x + \beta y, y)`. It fixes $`L` pointwise and
  acts trivially modulo $`L`, and $`n(\beta) n(\beta') = n(\beta + \beta')`. It is an isometry of
  $`H^{\iota}` exactly when $`\beta` is $`(-\varepsilon)`-hermitian,
  $`(\sigma(\beta))^T = -(\varepsilon \beta)`
  ({forward}`TauCeti.SignedHermitianSpace.hyperbolicRadicalParams`); for a hermitian form
  ($`\varepsilon = 1`) these are the skew-hermitian matrices.
* The Levi elements $`m(a)` ({name}`TauCeti.SignedHermitianSpace.hyperbolicLevi`) normalize the
  radical: $`m(a) n(\beta) m(a)^{-1} = n(A \beta a^{-1})` with $`A = (\sigma(a^{-1}))^T` the action
  of $`m(a)` on $`L`.
* *Levi decomposition.* An isometry of $`H^{\iota}` preserves $`L` exactly when it is
  $`n(\beta) m(a)` for a $`(-\varepsilon)`-hermitian $`\beta` and some $`a`, and $`\beta` and $`a`
  are unique. The matrix $`a` is the action on the second coordinates; pairing $`L` with them shows
  that the action on $`L` is $`(\sigma(a^{-1}))^T`.
* In a complete splitting $`e`, the radical elements
  {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.radical` e β are the conjugates of the
  $`n(\beta)` by $`e`, next to the Levi elements
  {name}`TauCeti.SignedHermitianSpace.IsometryEquiv.levi` e a of
  {module}`TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Parabolic.Levi`, and the
  statements above hold for the parabolic subgroup stabilizing the Lagrangian $`e(L)`.

Everything works over a commutative ring, with no assumption on $`2` or on trace-zero units, because
the radical is parametrized by the $`(-\varepsilon)`-hermitian matrices themselves rather than by
the hermitian part of an arbitrary matrix. Write $`k` for the frame of $`L` (the images of the first
coordinate vectors) and $`l` for the dual frame (those of the second). For a hermitian form over a
ring containing $`\frac{1}{2}` and a unit $`j` with $`\sigma j = -j`, the element $`n(\nu)` that
fixes $`k` and sends $`l` to $`l - k \frac{1}{2} j^{-1} (\nu + \nu^*)` is $`n(\beta)` with
$`\beta = -\frac{1}{2} j^{-1} (\nu + \nu^*)`. The same elements, written in a fixed basis for a Witt
decomposition with a core and with that normalization, are
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting")}`TauCeti.IsotropicSplitting.unipotent`
and
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting")}`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`.

## Main definitions

* {forward}`TauCeti.SignedHermitianSpace.hyperbolicRadical`: the shears $`n(\beta)` of $`H^{\iota}`.
* {forward}`TauCeti.SignedHermitianSpace.hyperbolicRadicalParams` σ ε ι: the
  $`(-\varepsilon)`-hermitian matrices.
* {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.radical`: the radical elements of a complete
  splitting.

## Main statements

* {forward}`TauCeti.SignedHermitianSpace.hyperbolicRadical_mem_isometryGroup_iff`: $`n(\beta)` is an
  isometry exactly when $`\beta` is $`(-\varepsilon)`-hermitian.
* {forward}`TauCeti.SignedHermitianSpace.hyperbolicLevi_mul_hyperbolicRadical_mul_inv`: the
  conjugation action of the Levi elements on the radical.
* {forward}`TauCeti.SignedHermitianSpace.exists_eq_hyperbolicRadical_iff`: the radical is the group
  of the isometries fixing $`L` pointwise and acting trivially modulo $`L`.
* {forward}`TauCeti.SignedHermitianSpace.exists_eq_hyperbolicRadical_mul_hyperbolicLevi_iff` and
  {forward}`TauCeti.SignedHermitianSpace.hyperbolicRadical_mul_hyperbolicLevi_inj`: the Levi
  decomposition of the stabilizer of $`L` and its uniqueness.
* {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.exists_eq_radical_mul_levi_iff`,
  {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.radical_mul_levi_inj`,
  {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.exists_eq_radical_iff` and
  {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.levi_mul_radical_mul_inv`: the same in a
  complete splitting.

## Provenance

The radical elements, their group law and the conjugation by Levi elements correspond to the
source's radical-element definition, the source's lemma on products of radical elements and the
source's lemma on Levi conjugation of radical elements (file
grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which its complete
splittings the source's complete-splitting structure use. There they are matrices in adelic frames
over a CM field, normalized by $`\frac{1}{2} j^{-1}`; here they are stated in the hyperbolic
coordinates of a complete splitting of a signed hermitian space over a commutative ring with
involution.

The Lean code here is ported from the closed Tau Ceti pull request #47971 by dga471
(https://github.com/TauCetiProject/TauCeti/pull/47971): its definitions of the
$`(-\varepsilon)`-hermitian matrices and the shears $`n(\beta)`, the isometry criterion, the
characterization of the radical, the conjugation by Levi elements and the Levi decomposition, with
the congruence lemma generalized to rectangular matrices, and the radical elements of a complete
splitting.

## References

* W. Scharlau, _Quadratic and Hermitian Forms_, Springer (1985), Chapter 7.
* S. Kudla, _Notes on the local theta correspondence_ (1996), §1.
-/

public section

open Matrix Multiplicative

namespace TauCeti.SignedHermitianSpace

variable {R : Type*}

section Params

variable [Ring R] (σ : R →+* R) (ε : ℤˣ) (ι : Type*)

/-- The *$`(-\varepsilon)`-hermitian matrices* $`\beta`, those with
$`(\sigma(\beta))^T = -(\varepsilon \beta)`: the additive group parametrizing the unipotent radical
of the Siegel parabolic subgroup of the hyperbolic space $`H^{\iota}`. For a hermitian form
($`\varepsilon = 1`) these are the skew-hermitian matrices, and for a skew-hermitian form
($`\varepsilon = -1`) the hermitian ones. -/
def hyperbolicRadicalParams : AddSubgroup (Matrix ι ι R) where
  carrier := {β | (β.map σ)ᵀ = -(ε • β)}
  add_mem' {β β'} hβ hβ' := by
    simp only [Set.mem_ofPred_eq] at hβ hβ' ⊢
    rw [Matrix.map_add _ (map_add σ), transpose_add, hβ, hβ', smul_add, neg_add]
  zero_mem' := by simp
  neg_mem' {β} hβ := by
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    rw [Matrix.map_neg _ (map_neg σ), transpose_neg, hβ, smul_neg]

variable {σ ε ι}

/-- Membership in the $`(-\varepsilon)`-hermitian matrices. -/
@[simp]
theorem mem_hyperbolicRadicalParams {β : Matrix ι ι R} :
    β ∈ hyperbolicRadicalParams σ ε ι ↔ (β.map σ)ᵀ = -(ε • β) :=
  Iff.rfl

end Params

variable [CommRing R] {ι : Type*} [Fintype ι]

/-! ### Radical elements in hyperbolic coordinates -/

/-- The *radical element* $`n(\beta)` of the hyperbolic space in coordinates: the shear
$`(x, y) \mapsto (x + \beta y, y)`, fixing the first coordinate subspace pointwise and acting
trivially on the quotient by it. It is a homomorphism from the additive group of matrices, and an
isometry of the hyperbolic form exactly for the $`(-\varepsilon)`-hermitian $`\beta`
({forward}`TauCeti.SignedHermitianSpace.hyperbolicRadical_mem_isometryGroup_iff`). -/
def hyperbolicRadical :
    Multiplicative (Matrix ι ι R) →* ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)) where
  toFun β := LinearMap.shear (mulVecLin (toAdd β))
  map_one' := by ext <;> simp
  map_mul' β β' := by
    ext x <;> simp [add_assoc, add_comm (toAdd β' *ᵥ x.2)]

/-- The formula for the radical element $`n(\beta)` in hyperbolic coordinates. -/
@[simp]
theorem hyperbolicRadical_apply (β : Multiplicative (Matrix ι ι R))
    (x : (ι → R) × (ι → R)) : hyperbolicRadical β x = (x.1 + toAdd β *ᵥ x.2, x.2) :=
  LinearMap.shear_apply _ x

/-- The inverse of the radical element $`n(\beta)` is the shear by $`-\beta`. -/
@[simp]
theorem hyperbolicRadical_symm_apply (β : Multiplicative (Matrix ι ι R))
    (x : (ι → R) × (ι → R)) : (hyperbolicRadical β).symm x = (x.1 - toAdd β *ᵥ x.2, x.2) :=
  LinearMap.shear_symm_apply _ x

/-- The shear $`n(\beta)` determines $`\beta`. -/
theorem hyperbolicRadical_injective :
    Function.Injective (hyperbolicRadical (R := R) (ι := ι)) := by
  intro β β' h
  apply toAdd.injective
  apply mulVec_injective
  funext y
  simpa using congrArg Prod.fst (DFunLike.congr_fun h (0, y))

variable {σ : R →+* R} {ε : ℤˣ}

/-- Congruence by any rectangular matrix {lean}`N` carries $`(-\varepsilon)`-hermitian matrices to
$`(-\varepsilon)`-hermitian matrices: $`(\sigma N)^T \beta N` is $`(-\varepsilon)`-hermitian with
{lean}`β`. -/
theorem transpose_map_mul_mul_mem_hyperbolicRadicalParams [RingHomInvPair σ σ] {κ : Type*}
    (N : Matrix ι κ R) {β : Matrix ι ι R} (hβ : β ∈ hyperbolicRadicalParams σ ε ι) :
    (N.map σ)ᵀ * β * N ∈ hyperbolicRadicalParams σ ε κ := by
  have hσ : Function.Involutive σ := fun _ ↦ RingHomInvPair.comp_apply_eq₂
  rw [mem_hyperbolicRadicalParams] at hβ ⊢
  rw [transpose_map_transpose_map_mul_mul hσ, hβ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The Levi elements normalize the radical: $`m(a) n(\beta) m(a)^{-1} = n(A \beta a^{-1})`, where
$`A = (\sigma(a^{-1}))^T` is the action of $`m(a)` on the first coordinate subspace. -/
theorem hyperbolicLevi_mul_hyperbolicRadical_mul_inv [DecidableEq ι] (a : GL ι R)
    (β : Matrix ι ι R) :
    hyperbolicLevi σ a * hyperbolicRadical (ofAdd β) * (hyperbolicLevi σ a)⁻¹ =
      hyperbolicRadical (ofAdd
        ((((a⁻¹ : GL ι R) : Matrix ι ι R).map σ)ᵀ * β * ((a⁻¹ : GL ι R) : Matrix ι ι R))) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  · simp [mul_apply_eq_comp, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  · simp [mul_apply_eq_comp]

/-- The Levi decomposition $`n(\beta) m(a)` is unique. -/
@[simp]
theorem hyperbolicRadical_mul_hyperbolicLevi_inj [DecidableEq ι] {β β' : Matrix ι ι R}
    {a a' : GL ι R} :
    hyperbolicRadical (ofAdd β) * hyperbolicLevi σ a =
        hyperbolicRadical (ofAdd β') * hyperbolicLevi σ a' ↔ β = β' ∧ a = a' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have ha : a = a' := by
    apply Units.ext
    apply mulVec_injective
    funext y
    simpa [mul_apply_eq_comp] using congrArg Prod.snd (DFunLike.congr_fun h (0, y))
  subst ha
  exact ⟨toAdd.symm.injective (hyperbolicRadical_injective (mul_right_cancel h)), rfl⟩

variable [RingHomInvPair σ σ]

/-- The hyperbolic form changes under the shear $`n(\beta)` by the pairing of the second coordinates
through {lean}`(β.map σ)ᵀ + ε • β`. -/
theorem hyperbolic_form_hyperbolicRadical_apply (β : Matrix ι ι R) (x y : (ι → R) × (ι → R)) :
    (hyperbolic R σ ε ι).form (hyperbolicRadical (ofAdd β) x) (hyperbolicRadical (ofAdd β) y) =
      (hyperbolic R σ ε ι).form x y + (σ ∘ x.2) ⬝ᵥ (((β.map σ)ᵀ + ε • β) *ᵥ y.2) := by
  have hσ : σ ∘ (β *ᵥ x.2) = β.map σ *ᵥ (σ ∘ x.2) := funext (RingHom.map_mulVec σ β x.2)
  have h₁ : (σ ∘ (β *ᵥ x.2)) ⬝ᵥ y.2 = (σ ∘ x.2) ⬝ᵥ ((β.map σ)ᵀ *ᵥ y.2) := by
    rw [hσ, dotProduct_comm, dotProduct_transpose_mulVec]
  have hadd : σ ∘ (x.1 + β *ᵥ x.2) = σ ∘ x.1 + σ ∘ (β *ᵥ x.2) := funext fun _ ↦ map_add σ _ _
  simp only [hyperbolic_form_apply_eq_dotProduct, hyperbolicRadical_apply, toAdd_ofAdd, hadd,
    add_dotProduct, dotProduct_add, h₁, add_mulVec, smul_mulVec, dotProduct_smul, smul_add]
  abel

/-- The radical element $`n(\beta)` is an isometry of the hyperbolic space exactly when {lean}`β` is
$`(-\varepsilon)`-hermitian. -/
theorem hyperbolicRadical_mem_isometryGroup_iff (β : Matrix ι ι R) :
    hyperbolicRadical (ofAdd β) ∈ (hyperbolic R σ ε ι).form.isometryGroup ↔
      β ∈ hyperbolicRadicalParams σ ε ι := by
  classical
  simp only [LinearMap.mem_isometryGroup_iff, hyperbolic_form_hyperbolicRadical_apply,
    add_eq_left, mem_hyperbolicRadicalParams, eq_neg_iff_add_eq_zero]
  refine ⟨fun h ↦ ?_, fun h x y ↦ by simp [h]⟩
  ext i j
  have hsingle : σ ∘ Pi.single i (1 : R) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply, apply_ite σ]
  simpa [hsingle, mulVec_single_one] using h (0, Pi.single i 1) (0, Pi.single j 1)

/-- The radical elements $`n(\beta)`, for $`(-\varepsilon)`-hermitian $`\beta`, are exactly the
isometries of the hyperbolic space that fix the first coordinate subspace pointwise and act
trivially modulo it. -/
theorem exists_eq_hyperbolicRadical_iff
    (g : ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R))) :
    (∃ β ∈ hyperbolicRadicalParams σ ε ι, g = hyperbolicRadical (ofAdd β)) ↔
      g ∈ (hyperbolic R σ ε ι).form.isometryGroup ∧ (∀ x, g (x, 0) = (x, 0)) ∧
        ∀ y, (g (0, y)).2 = y := by
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨(hyperbolicRadical_mem_isometryGroup_iff β).2 hβ, by simp, by simp⟩
  · rintro ⟨hg, hfirst, hsecond⟩
    classical
    let β : Matrix ι ι R := LinearMap.toMatrix'
      ((LinearMap.fst R _ _).comp (g.toLinearMap.comp (LinearMap.inr R _ _)))
    have hβ (y : ι → R) : β *ᵥ y = (g (0, y)).1 := by simp [β, LinearMap.toMatrix'_mulVec]
    have hg_eq : g = hyperbolicRadical (ofAdd β) := by
      refine LinearEquiv.ext fun ⟨x, y⟩ ↦ ?_
      have hsplit : ((x, y) : (ι → R) × (ι → R)) = (x, 0) + (0, y) := by simp
      rw [hsplit, map_add, map_add, hfirst]
      ext <;> simp [hβ, hsecond, Prod.mk_zero_zero]
    refine ⟨β, ?_, hg_eq⟩
    rw [← hyperbolicRadical_mem_isometryGroup_iff, ← hg_eq]
    exact hg

/-- *Levi decomposition* of the Siegel parabolic subgroup in hyperbolic coordinates: an isometry of
the hyperbolic space preserves the first coordinate subspace exactly when it is $`n(\beta) m(a)` for
a $`(-\varepsilon)`-hermitian $`\beta` and some $`a \in \operatorname{GL}_{\iota}(R)`. -/
theorem exists_eq_hyperbolicRadical_mul_hyperbolicLevi_iff [DecidableEq ι]
    (g : ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R))) :
    (∃ β ∈ hyperbolicRadicalParams σ ε ι, ∃ a : GL ι R,
        g = hyperbolicRadical (ofAdd β) * hyperbolicLevi σ a) ↔
      g ∈ (hyperbolic R σ ε ι).form.isometryGroup ∧ ∀ x, (g (x, 0)).2 = 0 := by
  constructor
  · rintro ⟨β, hβ, a, rfl⟩
    refine ⟨Subgroup.mul_mem _ ((hyperbolicRadical_mem_isometryGroup_iff β).2 hβ)
      (hyperbolicLevi_mem_isometryGroup a), fun x ↦ ?_⟩
    simp [mul_apply_eq_comp]
  · rintro ⟨hg, hfirst⟩
    obtain ⟨a, ha₁, ha₂⟩ := exists_hyperbolicLevi_apply_inl_eq g hg hfirst
    -- `g m(a)⁻¹` fixes the first coordinate subspace and acts trivially modulo it.
    have hn : g * (hyperbolicLevi σ a)⁻¹ ∈ (hyperbolic R σ ε ι).form.isometryGroup :=
      Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (hyperbolicLevi_mem_isometryGroup a))
    have hx (x : ι → R) : (g * (hyperbolicLevi σ a)⁻¹) (x, 0) = (x, 0) := by
      obtain ⟨w, hw⟩ : ∃ w, (hyperbolicLevi σ a)⁻¹ (x, 0) = (w, 0) :=
        ⟨_, by rw [← map_inv, hyperbolicLevi_apply, mulVec_zero]⟩
      rw [mul_apply_eq_comp, hw, ha₁, ← hw, LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply]
    have hy (y : ι → R) : ((g * (hyperbolicLevi σ a)⁻¹) (0, y)).2 = y := by
      rw [mul_apply_eq_comp, ← map_inv, hyperbolicLevi_apply, mulVec_zero, ha₂, mulVec_mulVec,
        Units.mul_inv, one_mulVec]
    obtain ⟨β, hβ, h⟩ := (exists_eq_hyperbolicRadical_iff (g * (hyperbolicLevi σ a)⁻¹)).2
      ⟨hn, hx, hy⟩
    exact ⟨β, hβ, a, by rw [← h, inv_mul_cancel_right]⟩

/-! ### Radical elements in a complete hyperbolic splitting -/

variable {V : Type*} [AddCommGroup V] [Module R V] {H : SignedHermitianSpace R V σ ε}

namespace IsometryEquiv

/-- The radical elements of the parabolic subgroup of a complete hyperbolic splitting
$`e : H^{\iota} \cong H`, stabilizing the Lagrangian image of the first coordinate subspace: the
conjugates by {lean}`e` of the shears $`n(\beta)`, for the $`(-\varepsilon)`-hermitian matrices
$`\beta`. -/
def radical (e : IsometryEquiv (hyperbolic R σ ε ι) H) :
    Multiplicative (hyperbolicRadicalParams σ ε ι) →* H.form.isometryGroup :=
  e.isometryGroupCongr.toMonoidHom.comp
    ((hyperbolicRadical.comp
      (AddMonoidHom.toMultiplicative (hyperbolicRadicalParams σ ε ι).subtype)).codRestrict _
        fun β ↦ (hyperbolicRadical_mem_isometryGroup_iff _).2 (toAdd β).property)

/-- Conjugating a radical element by the splitting gives back the coordinate shear. -/
@[simp]
theorem coe_isometryGroupCongr_symm_radical (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    (β : Multiplicative (hyperbolicRadicalParams σ ε ι)) :
    ((e.isometryGroupCongr.symm (e.radical β) : (hyperbolic R σ ε ι).form.isometryGroup) :
      ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R))) =
      hyperbolicRadical (ofAdd ((toAdd β : hyperbolicRadicalParams σ ε ι) : Matrix ι ι R)) := by
  simp only [radical, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.symm_apply_apply]
  -- The value of `codRestrict` coerces back to the restricted map, and `toMultiplicative` of the
  -- subtype map is `ofAdd ∘ (↑) ∘ toAdd`; both hold by definition, and no simp lemma applies to
  -- the coerced `codRestrict` value here.
  rfl

/-- The defining conjugation formula for a radical element in a splitting. -/
theorem radical_apply (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    (β : Multiplicative (hyperbolicRadicalParams σ ε ι)) (v : V) :
    (e.radical β : V ≃ₗ[R] V) v =
      e (hyperbolicRadical (ofAdd ((toAdd β : hyperbolicRadicalParams σ ε ι) : Matrix ι ι R))
        (e.symm v)) := by
  rw [← coe_isometryGroupCongr_symm_radical e β, coe_isometryGroupCongr_symm_apply,
    e.apply_symm_apply, e.apply_symm_apply]

/-- In the coordinates of the splitting, a radical element is the coordinate shear. -/
@[simp]
theorem radical_apply_image (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    (β : Multiplicative (hyperbolicRadicalParams σ ε ι)) (x : (ι → R) × (ι → R)) :
    (e.radical β : V ≃ₗ[R] V) (e x) =
      e (hyperbolicRadical (ofAdd ((toAdd β : hyperbolicRadicalParams σ ε ι) : Matrix ι ι R))
        x) := by
  rw [radical_apply, e.symm_apply_apply]

/-- The radical elements of a complete splitting are parametrized faithfully. -/
theorem radical_injective (e : IsometryEquiv (hyperbolic R σ ε ι) H) :
    Function.Injective e.radical := by
  intro β β' h
  have h₀ := e.eq_iff_coe_isometryGroupCongr_symm_eq.1 h
  simp only [coe_isometryGroupCongr_symm_radical] at h₀
  exact toAdd.injective (Subtype.ext (toAdd.symm.injective (hyperbolicRadical_injective h₀)))

/-- The radical elements of a complete splitting are exactly the isometries fixing its
Lagrangian pointwise and acting trivially modulo that Lagrangian. -/
theorem exists_eq_radical_iff (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    (g : H.form.isometryGroup) :
    (∃ β, g = e.radical β) ↔
      (∀ x, (g : V ≃ₗ[R] V) (e (x, 0)) = e (x, 0)) ∧
        ∀ y, (e.symm ((g : V ≃ₗ[R] V) (e (0, y)))).2 = y := by
  constructor
  · rintro ⟨β, rfl⟩
    constructor <;> intro x <;> simp
  · rintro ⟨hfirst, hsecond⟩
    let g₀ := e.isometryGroupCongr.symm g
    obtain ⟨β, hβ, h₀⟩ := (exists_eq_hyperbolicRadical_iff
      (g₀ : ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)))).2
        ⟨g₀.property, fun x ↦ by simp [g₀, hfirst],
          fun y ↦ by simpa [g₀] using hsecond y⟩
    refine ⟨ofAdd ⟨β, hβ⟩, e.eq_iff_coe_isometryGroupCongr_symm_eq.2 ?_⟩
    rw [coe_isometryGroupCongr_symm_radical]
    exact h₀

variable [DecidableEq ι]

/-- The Levi elements of a splitting normalize its radical:
$`m(a) n(\beta) m(a)^{-1} = n(A \beta a^{-1})`, where $`A = (\sigma(a^{-1}))^T`. -/
theorem levi_mul_radical_mul_inv (e : IsometryEquiv (hyperbolic R σ ε ι) H) (a : GL ι R)
    (β : hyperbolicRadicalParams σ ε ι) :
    e.levi a * e.radical (ofAdd β) * (e.levi a)⁻¹ =
      e.radical (ofAdd ⟨(((a⁻¹ : GL ι R) : Matrix ι ι R).map σ)ᵀ * β *
          ((a⁻¹ : GL ι R) : Matrix ι ι R),
        transpose_map_mul_mul_mem_hyperbolicRadicalParams _ β.property⟩) := by
  rw [e.eq_iff_coe_isometryGroupCongr_symm_eq]
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_isometryGroupCongr_symm_levi, coe_isometryGroupCongr_symm_radical, toAdd_ofAdd]
  exact hyperbolicLevi_mul_hyperbolicRadical_mul_inv a β

/-- *Levi decomposition* of the Siegel parabolic subgroup of a complete hyperbolic splitting
$`e : H^{\iota} \cong H`: an isometry {lean}`g` of {lean}`H` preserves the Lagrangian $`e(L)`, the
image of the first coordinate subspace, exactly when it is a radical element times a Levi element of
the splitting. -/
theorem exists_eq_radical_mul_levi_iff (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    (g : H.form.isometryGroup) :
    (∃ β a, g = e.radical β * e.levi a) ↔
      ∀ x, (e.symm ((g : V ≃ₗ[R] V) (e (x, 0)))).2 = 0 := by
  constructor
  · rintro ⟨β, a, rfl⟩ x
    simp [mul_apply_eq_comp]
  · intro h
    let g₀ := e.isometryGroupCongr.symm g
    obtain ⟨β, hβ, a, h₀⟩ := (exists_eq_hyperbolicRadical_mul_hyperbolicLevi_iff
      (g₀ : ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)))).2
        ⟨g₀.property, fun x ↦ by simpa [g₀] using h x⟩
    refine ⟨ofAdd ⟨β, hβ⟩, a, e.eq_iff_coe_isometryGroupCongr_symm_eq.2 ?_⟩
    rw [map_mul, Subgroup.coe_mul, coe_isometryGroupCongr_symm_radical,
      coe_isometryGroupCongr_symm_levi]
    exact h₀

/-- The Levi decomposition in a complete hyperbolic splitting is unique. -/
@[simp]
theorem radical_mul_levi_inj (e : IsometryEquiv (hyperbolic R σ ε ι) H)
    {β β' : Multiplicative (hyperbolicRadicalParams σ ε ι)} {a a' : GL ι R} :
    e.radical β * e.levi a = e.radical β' * e.levi a' ↔ β = β' ∧ a = a' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h₀ := e.eq_iff_coe_isometryGroupCongr_symm_eq.1 h
  simp only [map_mul, Subgroup.coe_mul, coe_isometryGroupCongr_symm_levi,
    coe_isometryGroupCongr_symm_radical] at h₀
  obtain ⟨hβ, ha⟩ := hyperbolicRadical_mul_hyperbolicLevi_inj.1 h₀
  exact ⟨toAdd.injective (Subtype.ext hβ), ha⟩

end IsometryEquiv

end TauCeti.SignedHermitianSpace
