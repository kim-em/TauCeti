/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.CharP.Invertible
public import TauCeti.LinearAlgebra.Charpoly.Comp
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric representation of the unitary Friedberg–Jacquet pair and its contractions

Let $`(W_1, h_1)` and $`(W_2, h_2)` be finite-dimensional signed hermitian spaces of the same sign
over a field $`K` with involution $`\sigma`, for instance hermitian spaces over a quadratic
extension $`E/F`, and let $`W = W_1 \bot W_2` be their orthogonal sum. The involution
$`\theta = \operatorname{Ad}(1, -1)` of the unitary group $`U(W)` fixes $`U(W_1) \times U(W_2)`, and
its $`(-1)`-eigenspace in the Lie algebra $`\mathfrak{u}(W)` of skew-adjoint endomorphisms of $`W`
is the _infinitesimal symmetric space_ of the pair $`(U(W), U(W_1) \times U(W_2))`. This file
identifies it with $`\operatorname{Hom}(W_2, W_1)` and defines the two signed contractions to the
self-adjoint endomorphisms of $`W_1` and of $`W_2`.

* *The symmetric representation.* $`U(W_1) \times U(W_2)` acts on $`\operatorname{Hom}(W_2, W_1)` by
  $`(g_1, g_2) \cdot X = g_1 X g_2^{-1}` ({forward}`TauCeti.FriedbergJacquet.homRepresentation`),
  and the adjoint $`X^{\tau} : W_1 \to W_2` of {name}`TauCeti.signedHermitianHomAdjoint` transforms
  by $`(g_1 X g_2^{-1})^{\tau} = g_2 X^{\tau} g_1^{-1}`.
* *The block embedding.* $`X \mapsto \delta(X) = [[0, X], [-X^{\tau}, 0]]` is a linear isomorphism,
  over any ring of scalars $`F` fixed by $`\sigma`, from $`\operatorname{Hom}(W_2, W_1)` onto the
  infinitesimal symmetric space, with inverse the top-right block; it intertwines the symmetric
  representation with conjugation by $`\operatorname{diag}(g_1, g_2)`. Characteristic $`2` must be
  excluded: there $`\theta` is the identity, so every skew-adjoint endomorphism, the identity of
  $`W` for instance, lies in its $`(-1)`-eigenspace.
* *The signed contractions.* $`r_1(X) = -X X^{\tau}` and $`r_2(X) = -X^{\tau} X` are self-adjoint
  endomorphisms of $`W_1` and $`W_2`; $`r_1` is $`U(W_1)`-equivariant and $`U(W_2)`-invariant,
  $`r_2` the reverse, and $`r_2(X) = r_1(X^{\tau})`. The characteristic polynomials of $`r_1(X)` and
  $`r_2(X)` agree up to a power of $`X`, and are equal when $`W_1` and $`W_2` have the same
  dimension. Between standard hermitian spaces $`r_1(A) = -A A^{H}` and $`r_2(A) = -A^{H} A`, with
  $`A^{H}` the conjugate transpose.

The sign of the contraction matters: for the standard rank-one hermitian forms and $`X = 1`,
$`\delta(X)^2 = -1` and $`r_1(X) = -1`, whereas the unsigned Gram map $`X \mapsto X X^{\tau}` would
give $`1`.

Here $`K` is a field, which covers a quadratic field extension $`E/F`. The split quadratic algebra
$`F \times F` is not a field; its coordinate model, with Hom maps the pairs $`(A, B)` and signed
contraction $`-(A \cdot B)`, is in
{module -checked}`TauCeti.RepresentationTheory.FriedbergJacquet.SplitInvariants`.

## Main definitions

* {forward}`TauCeti.FriedbergJacquet.homRepresentation`: the representation
  $`(g_1, g_2) \cdot X = g_1 X g_2^{-1}`.
* {forward}`TauCeti.FriedbergJacquet.offDiagonalBlock`: the block endomorphism
  $`\delta(X) = [[0, X], [-X^{\tau}, 0]]`.
* {forward}`TauCeti.FriedbergJacquet.blockInvolution`: the involution
  $`\theta = \operatorname{Ad}(1, -1)` of $`\operatorname{End}(W_1 \times W_2)`.
* {forward}`TauCeti.FriedbergJacquet.infinitesimalSymmetricSpace`: the $`(-1)`-eigenspace of
  $`\theta` in $`\mathfrak{u}(W)`.
* {forward}`TauCeti.FriedbergJacquet.homEquivInfinitesimalSymmetricSpace`: the isomorphism
  $`X \mapsto \delta(X)`.
* {forward}`TauCeti.FriedbergJacquet.leftContraction`,
  {forward}`TauCeti.FriedbergJacquet.rightContraction`: the signed contractions $`r_1` and $`r_2`.

## References

* S. Leslie, _The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods_,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1 (the off-diagonal representation and
  the contractions, equation (2.1)).
* S. Leslie, _Endoscopy for unitary symmetric spaces_, arXiv:1910.09685, §3.
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {F K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ}
  (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

/-! ### The symmetric representation -/

/-- The *symmetric representation* of the unitary Friedberg–Jacquet pair: the group
$`U(W_1) \times U(W_2)` acts on $`\operatorname{Hom}(W_2, W_1)` by
$`(g_1, g_2) \cdot X = g_1 X g_2^{-1}`. It is Mathlib's representation {name}`Representation.linHom`
on linear maps, for the tautological actions of the two unitary groups through the two projections.
-/
noncomputable def homRepresentation :
    Representation K (H₁.form.isometryGroup × H₂.form.isometryGroup) (V₂ →ₗ[K] V₁) :=
  Representation.linHom
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (H₂.form.isometryGroup.subtype.comp (MonoidHom.snd _ _)))
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (H₁.form.isometryGroup.subtype.comp (MonoidHom.fst _ _)))

/-- The symmetric representation acts by $`(g_1, g_2) \cdot X = g_1 X g_2^{-1}`. -/
@[simp]
theorem homRepresentation_apply (g : H₁.form.isometryGroup × H₂.form.isometryGroup)
    (X : V₂ →ₗ[K] V₁) :
    homRepresentation H₁ H₂ g X =
      (g.1 : V₁ ≃ₗ[K] V₁).toLinearMap ∘ₗ X ∘ₗ (g.2 : V₂ ≃ₗ[K] V₂).symm.toLinearMap :=
  LinearMap.ext fun _ ↦ by simp [homRepresentation, Representation.linHom_apply]

/-! ### The involution $`\theta` -/

variable (K V₁ V₂) in
/-- The involution $`\theta = \operatorname{Ad}(1, -1)` of $`\operatorname{End}(W_1 \times W_2)`:
conjugation by $`(v_1, v_2) \mapsto (v_1, -v_2)`. Away from characteristic $`2` its fixed points are
the block-diagonal endomorphisms and its $`(-1)`-eigenvectors the off-diagonal ones. -/
noncomputable def blockInvolution : Module.End K (V₁ × V₂) ≃ₗ[K] Module.End K (V₁ × V₂) :=
  ((LinearEquiv.refl K V₁).prodCongr (LinearEquiv.neg K)).conj

@[simp]
theorem blockInvolution_apply (T : Module.End K (V₁ × V₂)) (v : V₁ × V₂) :
    blockInvolution K V₁ V₂ T v = ((T (v.1, -v.2)).1, -(T (v.1, -v.2)).2) := by
  simp [blockInvolution, LinearEquiv.conj_apply]

/-- $`\theta` is an involution: $`\theta(\theta(T)) = T`. -/
@[simp]
theorem blockInvolution_blockInvolution (T : Module.End K (V₁ × V₂)) :
    blockInvolution K V₁ V₂ (blockInvolution K V₁ V₂ T) = T :=
  LinearMap.ext fun v ↦ by simp

/-- $`\theta` is its own inverse. -/
@[simp]
theorem blockInvolution_symm : (blockInvolution K V₁ V₂).symm = blockInvolution K V₁ V₂ :=
  LinearEquiv.ext fun T ↦ by rw [LinearEquiv.symm_apply_eq, blockInvolution_blockInvolution]

variable [FiniteDimensional K V₂]

/-! ### The block embedding into the infinitesimal symmetric space -/

/-- The *off-diagonal block* $`\delta(X) = [[0, X], [-X^{\tau}, 0]]` of $`X : W_2 \to W_1`: the
endomorphism $`(v_1, v_2) \mapsto (X v_2, -X^{\tau} v_1)` of $`W_1 \times W_2`. -/
noncomputable def offDiagonalBlock (X : V₂ →ₗ[K] V₁) : Module.End K (V₁ × V₂) :=
  (X ∘ₗ LinearMap.snd K V₁ V₂).prod
    (-(signedHermitianHomAdjoint H₂ H₁ X ∘ₗ LinearMap.fst K V₁ V₂))

@[simp]
theorem offDiagonalBlock_apply (X : V₂ →ₗ[K] V₁) (v : V₁ × V₂) :
    offDiagonalBlock H₁ H₂ X v = (X v.2, -signedHermitianHomAdjoint H₂ H₁ X v.1) :=
  (rfl)

/-- $`\delta(X)` is the two-block endomorphism $`(v_1, v_2) \mapsto (X v_2, (-X^{\tau}) v_1)` of
$`W_1 \times W_2`. -/
theorem offDiagonalBlock_eq_prod (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ X = (X ∘ₗ LinearMap.snd K V₁ V₂).prod
      ((-signedHermitianHomAdjoint H₂ H₁ X) ∘ₗ LinearMap.fst K V₁ V₂) := by
  rw [offDiagonalBlock, LinearMap.neg_comp]

/-- The top-right block of $`\delta(X)` is {lean}`X`. -/
@[simp]
theorem fst_comp_offDiagonalBlock_comp_inr (X : V₂ →ₗ[K] V₁) :
    LinearMap.fst K V₁ V₂ ∘ₗ offDiagonalBlock H₁ H₂ X ∘ₗ LinearMap.inr K V₁ V₂ = X := by
  ext; simp

/-- $`\delta` is injective: $`X` is the top-right block of $`\delta(X)`. -/
theorem offDiagonalBlock_injective : Function.Injective (offDiagonalBlock H₁ H₂) :=
  Function.LeftInverse.injective (g := fun T ↦ LinearMap.fst K V₁ V₂ ∘ₗ T ∘ₗ LinearMap.inr K V₁ V₂)
    (fst_comp_offDiagonalBlock_comp_inr H₁ H₂)

@[simp]
theorem offDiagonalBlock_zero : offDiagonalBlock H₁ H₂ 0 = 0 := by
  ext v <;> simp

@[simp]
theorem offDiagonalBlock_add (X Y : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ (X + Y) = offDiagonalBlock H₁ H₂ X + offDiagonalBlock H₁ H₂ Y := by
  ext v <;> simp [add_comm]

@[simp]
theorem offDiagonalBlock_neg (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ (-X) = -offDiagonalBlock H₁ H₂ X := by
  ext v <;> simp

/-- $`\delta(X)` lies in the $`(-1)`-eigenspace of $`\theta`. -/
@[simp]
theorem blockInvolution_offDiagonalBlock (X : V₂ →ₗ[K] V₁) :
    blockInvolution K V₁ V₂ (offDiagonalBlock H₁ H₂ X) = -offDiagonalBlock H₁ H₂ X := by
  ext v <;> simp

/-! ### The signed contractions -/

/-- The *signed contraction* $`r_1(X) = -X X^{\tau}` of $`X : W_2 \to W_1`, an endomorphism of
$`W_1`. -/
noncomputable def leftContraction (X : V₂ →ₗ[K] V₁) : Module.End K V₁ :=
  -(X ∘ₗ signedHermitianHomAdjoint H₂ H₁ X)

/-- The *signed contraction* $`r_2(X) = -X^{\tau} X` of $`X : W_2 \to W_1`, an endomorphism of
$`W_2`. -/
noncomputable def rightContraction (X : V₂ →ₗ[K] V₁) : Module.End K V₂ :=
  -(signedHermitianHomAdjoint H₂ H₁ X ∘ₗ X)

theorem leftContraction_def (X : V₂ →ₗ[K] V₁) :
    leftContraction H₁ H₂ X = -(X ∘ₗ signedHermitianHomAdjoint H₂ H₁ X) :=
  (rfl)

theorem rightContraction_def (X : V₂ →ₗ[K] V₁) :
    rightContraction H₁ H₂ X = -(signedHermitianHomAdjoint H₂ H₁ X ∘ₗ X) :=
  (rfl)

@[simp]
theorem leftContraction_apply (X : V₂ →ₗ[K] V₁) (v : V₁) :
    leftContraction H₁ H₂ X v = -X (signedHermitianHomAdjoint H₂ H₁ X v) :=
  (rfl)

@[simp]
theorem rightContraction_apply (X : V₂ →ₗ[K] V₁) (v : V₂) :
    rightContraction H₁ H₂ X v = -signedHermitianHomAdjoint H₂ H₁ X (X v) :=
  (rfl)

@[simp]
theorem leftContraction_zero : leftContraction H₁ H₂ 0 = 0 := by
  simp [leftContraction_def]

@[simp]
theorem rightContraction_zero : rightContraction H₁ H₂ 0 = 0 := by
  simp [rightContraction_def]

/-- The off-diagonal block squares to the block-diagonal endomorphism of the two contractions:
$`\delta(X)^2 = \operatorname{diag}(r_1(X), r_2(X))`. -/
theorem offDiagonalBlock_sq (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ X ^ 2 =
      (leftContraction H₁ H₂ X).prodMap (rightContraction H₁ H₂ X) := by
  ext v <;> simp [sq]

/-! ### The adjoint and the block embedding as equivariant maps -/

/-- The adjoint transforms by $`(g_1 X g_2^{-1})^{\tau} = g_2 X^{\tau} g_1^{-1}`: taking adjoints
intertwines the symmetric representations on $`\operatorname{Hom}(W_2, W_1)` and on
$`\operatorname{Hom}(W_1, W_2)`, the latter with the factors of the group exchanged. -/
theorem signedHermitianHomAdjoint_homRepresentation
    (g : H₁.form.isometryGroup × H₂.form.isometryGroup) (X : V₂ →ₗ[K] V₁) :
    signedHermitianHomAdjoint H₂ H₁ (homRepresentation H₁ H₂ g X) =
      homRepresentation H₂ H₁ g.swap (signedHermitianHomAdjoint H₂ H₁ X) := by
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := g
  refine signedHermitianHomAdjoint_unique H₂ H₁ fun v w ↦ ?_
  -- Move `g₁` to the right and `g₂` to the left; both are isometries.
  have h₁ := LinearMap.mem_isometryGroup_iff.1 hg₁ (X (g₂.symm v)) (g₁.symm w)
  have h₂ := LinearMap.mem_isometryGroup_iff.1 hg₂ (g₂.symm v)
    (signedHermitianHomAdjoint H₂ H₁ X (g₁.symm w))
  simp only [LinearEquiv.apply_symm_apply] at h₁ h₂
  simp [h₁, h₂]

variable [FiniteDimensional K V₁]

/-- $`\delta(X)` is skew-adjoint for the orthogonal sum $`W_1 \bot W_2`: it lies in the Lie algebra
$`\mathfrak{u}(W)`. -/
@[simp]
theorem signedHermitianAdjoint_offDiagonalBlock (X : V₂ →ₗ[K] V₁) :
    signedHermitianAdjoint (H₁.prod H₂) (offDiagonalBlock H₁ H₂ X) = -offDiagonalBlock H₁ H₂ X :=
  signedHermitianAdjoint_unique _ fun v w ↦ by simp [add_comm]

variable [CommSemiring F] [Algebra F K] [Module F V₁] [Module F V₂] [IsScalarTower F K V₁]
  [IsScalarTower F K V₂]

/-- The *infinitesimal symmetric space* of the pair $`(U(W_1 \bot W_2), U(W_1) \times U(W_2))`: the
$`(-1)`-eigenspace of $`\theta = \operatorname{Ad}(1, -1)` in the Lie algebra
$`\mathfrak{u}(W_1 \bot W_2)` of skew-adjoint endomorphisms. It is a module over any ring of scalars
{lean}`F` fixed by the involution {lean}`σ`, such as the base field of a quadratic extension; for
nontrivial {lean}`σ` it is not stable under scalars from all of {lean}`K`, since
$`(c T)^* = \sigma c T^*`. -/
def infinitesimalSymmetricSpace (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    Submodule F (Module.End K (V₁ × V₂)) where
  carrier := {T | signedHermitianAdjoint (H₁.prod H₂) T = -T ∧ blockInvolution K V₁ V₂ T = -T}
  add_mem' {S T} hS hT :=
    ⟨by rw [map_add, hS.1, hT.1, neg_add], by rw [map_add, hS.2, hT.2, neg_add]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c T hT := by
    refine ⟨?_, ?_⟩
    · simpa [hT.1] using
        signedHermitianHomAdjoint_smul_of_map_algebraMap (H₁.prod H₂) (H₁.prod H₂) (hσ c) T
    · rw [← algebraMap_smul K c T, map_smul, hT.2, smul_neg]

variable {H₁ H₂} in
/-- Membership in the infinitesimal symmetric space: $`T^* = -T` and $`\theta T = -T`. -/
theorem mem_infinitesimalSymmetricSpace_iff
    {hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c} {T : Module.End K (V₁ × V₂)} :
    T ∈ infinitesimalSymmetricSpace H₁ H₂ hσ ↔
      signedHermitianAdjoint (H₁.prod H₂) T = -T ∧ blockInvolution K V₁ V₂ T = -T :=
  Iff.rfl

/-- $`\delta(X)` lies in the infinitesimal symmetric space. -/
theorem offDiagonalBlock_mem_infinitesimalSymmetricSpace
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ X ∈ infinitesimalSymmetricSpace H₁ H₂ hσ :=
  ⟨signedHermitianAdjoint_offDiagonalBlock H₁ H₂ X, blockInvolution_offDiagonalBlock H₁ H₂ X⟩

/-- Away from characteristic $`2`, every element {lean}`T` of the infinitesimal symmetric space is
the off-diagonal block of its top-right block. -/
theorem offDiagonalBlock_fst_comp_comp_inr (h2 : (2 : K) ≠ 0)
    {hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c} {T : Module.End K (V₁ × V₂)}
    (hT : T ∈ infinitesimalSymmetricSpace H₁ H₂ hσ) :
    offDiagonalBlock H₁ H₂ (LinearMap.fst K V₁ V₂ ∘ₗ T ∘ₗ LinearMap.inr K V₁ V₂) = T := by
  -- `θ T = -T` kills the diagonal blocks of `T`.
  have hθ (v : V₁ × V₂) : (T (v.1, -v.2)).1 = -(T v).1 ∧ (T (v.1, -v.2)).2 = (T v).2 := by
    have h := LinearMap.congr_fun hT.2 v
    simp only [blockInvolution_apply, LinearMap.neg_apply] at h
    exact ⟨congrArg Prod.fst h, neg_inj.1 (congrArg Prod.snd h)⟩
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have h₁ (v : V₁) : (T (v, 0)).1 = 0 :=
    eq_zero_of_eq_neg_of_invertible_two (R := K) (by simpa using (hθ (v, 0)).1)
  have h₂ (v : V₂) : (T (0, v)).2 = 0 := by
    have h := (hθ (0, v)).2
    rw [show ((0 : V₁), -v) = -((0 : V₁), v) by simp, map_neg] at h
    exact eq_zero_of_eq_neg_of_invertible_two (R := K) (by simpa using h.symm)
  -- `T* = -T` identifies the lower-left block with minus the adjoint of the upper-right one.
  have hadj : signedHermitianHomAdjoint H₂ H₁
      (LinearMap.fst K V₁ V₂ ∘ₗ T ∘ₗ LinearMap.inr K V₁ V₂) =
        -(LinearMap.snd K V₁ V₂ ∘ₗ T ∘ₗ LinearMap.inl K V₁ V₂) := by
    refine signedHermitianHomAdjoint_unique H₂ H₁ fun v w ↦ ?_
    have h := signedHermitianAdjoint_form_right (H₁.prod H₂) T (0, v) (w, 0)
    rw [hT.1] at h
    simpa [h₂] using h.symm
  refine LinearMap.ext fun v ↦ ?_
  have hv : T v = T (v.1, 0) + T (0, v.2) := by rw [← map_add]; simp
  rw [offDiagonalBlock_apply, hadj, hv]
  ext <;> simp [h₁, h₂]

omit [FiniteDimensional K V₁] in
/-- The off-diagonal block is linear over any ring of scalars {lean}`F` fixed by {lean}`σ`. -/
theorem offDiagonalBlock_smul (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (c : F)
    (X : V₂ →ₗ[K] V₁) : offDiagonalBlock H₁ H₂ (c • X) = c • offDiagonalBlock H₁ H₂ X := by
  ext v <;> simp [signedHermitianHomAdjoint_smul_of_map_algebraMap _ _ (hσ c)]

/-- Away from characteristic $`2`, the off-diagonal block $`X \mapsto \delta(X)` is an
{lean}`F`-linear isomorphism from $`\operatorname{Hom}(W_2, W_1)` onto the infinitesimal symmetric
space, for any ring of scalars {lean}`F` fixed by {lean}`σ`; its inverse takes the top-right block.
-/
noncomputable def homEquivInfinitesimalSymmetricSpace (h2 : (2 : K) ≠ 0)
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    (V₂ →ₗ[K] V₁) ≃ₗ[F] infinitesimalSymmetricSpace H₁ H₂ hσ where
  toFun X := ⟨offDiagonalBlock H₁ H₂ X, offDiagonalBlock_mem_infinitesimalSymmetricSpace H₁ H₂ hσ X⟩
  invFun T := LinearMap.fst K V₁ V₂ ∘ₗ (T : Module.End K (V₁ × V₂)) ∘ₗ LinearMap.inr K V₁ V₂
  map_add' X Y := Subtype.ext <| offDiagonalBlock_add H₁ H₂ X Y
  map_smul' c X := Subtype.ext <| offDiagonalBlock_smul H₁ H₂ hσ c X
  left_inv X := fst_comp_offDiagonalBlock_comp_inr H₁ H₂ X
  right_inv T := Subtype.ext <| offDiagonalBlock_fst_comp_comp_inr H₁ H₂ h2 T.property

@[simp]
theorem coe_homEquivInfinitesimalSymmetricSpace_apply (h2 : (2 : K) ≠ 0)
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₂ →ₗ[K] V₁) :
    (homEquivInfinitesimalSymmetricSpace H₁ H₂ h2 hσ X : Module.End K (V₁ × V₂)) =
      offDiagonalBlock H₁ H₂ X :=
  (rfl)

@[simp]
theorem homEquivInfinitesimalSymmetricSpace_symm_apply (h2 : (2 : K) ≠ 0)
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    (T : infinitesimalSymmetricSpace H₁ H₂ hσ) :
    (homEquivInfinitesimalSymmetricSpace H₁ H₂ h2 hσ).symm T =
      LinearMap.fst K V₁ V₂ ∘ₗ (T : Module.End K (V₁ × V₂)) ∘ₗ LinearMap.inr K V₁ V₂ :=
  (rfl)

omit [FiniteDimensional K V₁] in
/-- The block embedding intertwines the symmetric representation with conjugation by
$`\operatorname{diag}(g_1, g_2)`:
$`\delta(g_1 X g_2^{-1}) = \operatorname{diag}(g_1, g_2) \delta(X) \operatorname{diag}(g_1, g_2)^{-1}`.
-/
theorem offDiagonalBlock_homRepresentation (g : H₁.form.isometryGroup × H₂.form.isometryGroup)
    (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ (homRepresentation H₁ H₂ g X) =
      ((g.1 : V₁ ≃ₗ[K] V₁).prodCongr (g.2 : V₂ ≃ₗ[K] V₂)).conj (offDiagonalBlock H₁ H₂ X) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [offDiagonalBlock_apply, signedHermitianHomAdjoint_homRepresentation]
  simp [LinearEquiv.conj_apply]

/-! ### Properties of the signed contractions -/

/-- Exchanging $`W_1` and $`W_2`, the second contraction is the first one of the adjoint:
$`r_2(X) = r_1(X^{\tau})`. -/
theorem rightContraction_eq_leftContraction (X : V₂ →ₗ[K] V₁) :
    rightContraction H₁ H₂ X = leftContraction H₂ H₁ (signedHermitianHomAdjoint H₂ H₁ X) := by
  simp [leftContraction_def, rightContraction_def]

/-- The first contraction is self-adjoint: $`r_1(X)` lies in $`\operatorname{Herm}(W_1)`. -/
@[simp]
theorem signedHermitianAdjoint_leftContraction (X : V₂ →ₗ[K] V₁) :
    signedHermitianAdjoint H₁ (leftContraction H₁ H₂ X) = leftContraction H₁ H₂ X := by
  rw [← signedHermitianHomAdjoint_self, leftContraction_def, map_neg,
    signedHermitianHomAdjoint_comp H₁ H₂ H₁, signedHermitianHomAdjoint_signedHermitianHomAdjoint]

/-- The second contraction is self-adjoint: $`r_2(X)` lies in $`\operatorname{Herm}(W_2)`. -/
@[simp]
theorem signedHermitianAdjoint_rightContraction (X : V₂ →ₗ[K] V₁) :
    signedHermitianAdjoint H₂ (rightContraction H₁ H₂ X) = rightContraction H₁ H₂ X := by
  rw [rightContraction_eq_leftContraction, signedHermitianAdjoint_leftContraction]

omit [FiniteDimensional K V₁] in
/-- The first contraction is $`U(W_1)`-equivariant and $`U(W_2)`-invariant:
$`r_1(g_1 X g_2^{-1}) = g_1 r_1(X) g_1^{-1}`. -/
theorem leftContraction_homRepresentation (g : H₁.form.isometryGroup × H₂.form.isometryGroup)
    (X : V₂ →ₗ[K] V₁) :
    leftContraction H₁ H₂ (homRepresentation H₁ H₂ g X) =
      (g.1 : V₁ ≃ₗ[K] V₁).conj (leftContraction H₁ H₂ X) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [leftContraction_apply, signedHermitianHomAdjoint_homRepresentation]
  simp [LinearEquiv.conj_apply]

omit [FiniteDimensional K V₁] in
/-- The second contraction is $`U(W_2)`-equivariant and $`U(W_1)`-invariant:
$`r_2(g_1 X g_2^{-1}) = g_2 r_2(X) g_2^{-1}`. -/
theorem rightContraction_homRepresentation (g : H₁.form.isometryGroup × H₂.form.isometryGroup)
    (X : V₂ →ₗ[K] V₁) :
    rightContraction H₁ H₂ (homRepresentation H₁ H₂ g X) =
      (g.2 : V₂ ≃ₗ[K] V₂).conj (rightContraction H₁ H₂ X) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [rightContraction_apply, signedHermitianHomAdjoint_homRepresentation]
  simp [LinearEquiv.conj_apply]

/-- The characteristic polynomials of the two contractions $`r_1(X) = -X X^{\tau}` and
$`r_2(X) = -X^{\tau} X` agree up to a power of {lean}`X` accounting for the dimensions of $`W_1` and
$`W_2`:
$`X^{\dim W_2} \operatorname{charpoly}(r_1(X)) = X^{\dim W_1} \operatorname{charpoly}(r_2(X))`. -/
theorem X_pow_finrank_mul_charpoly_leftContraction_eq_X_pow_finrank_mul_charpoly_rightContraction
    (X : V₂ →ₗ[K] V₁) :
    Polynomial.X ^ finrank K V₂ * (leftContraction H₁ H₂ X).charpoly =
      Polynomial.X ^ finrank K V₁ * (rightContraction H₁ H₂ X).charpoly := by
  rw [leftContraction_def, rightContraction_def, ← LinearMap.neg_comp, ← LinearMap.comp_neg]
  exact LinearMap.X_pow_finrank_mul_charpoly_comp_comm _ _

/-- When $`W_1` and $`W_2` have the same dimension, the two contractions $`r_1(X) = -X X^{\tau}` and
$`r_2(X) = -X^{\tau} X` have the same characteristic polynomial. -/
theorem charpoly_leftContraction_eq_charpoly_rightContraction (h : finrank K V₁ = finrank K V₂)
    (X : V₂ →ₗ[K] V₁) :
    (leftContraction H₁ H₂ X).charpoly = (rightContraction H₁ H₂ X).charpoly := by
  rw [leftContraction_def, rightContraction_def, ← LinearMap.neg_comp, ← LinearMap.comp_neg]
  exact LinearMap.charpoly_comp_comm _ _ h

/-- Between standard hermitian spaces the first contraction of a matrix {lean}`A` is $`-A A^{H}`,
where $`A^{H}` is the transpose of {lean}`A` with {lean}`σ` applied to each entry. -/
theorem leftContraction_standard_toLin' [RingHomInvPair σ σ] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    leftContraction (SignedHermitianSpace.standard σ m) (SignedHermitianSpace.standard σ n)
        (Matrix.toLin' A) = Matrix.toLin' (-(A * (A.map σ).transpose)) := by
  rw [leftContraction_def, signedHermitianHomAdjoint_standard_toLin', Matrix.toLin'_apply',
    Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
    ← Matrix.toLin'_apply', map_neg]

/-- Between standard hermitian spaces the second contraction of a matrix {lean}`A` is $`-A^{H} A`,
where $`A^{H}` is the transpose of {lean}`A` with {lean}`σ` applied to each entry. -/
theorem rightContraction_standard_toLin' [RingHomInvPair σ σ] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    rightContraction (SignedHermitianSpace.standard σ m) (SignedHermitianSpace.standard σ n)
        (Matrix.toLin' A) = Matrix.toLin' (-((A.map σ).transpose * A)) := by
  rw [rightContraction_def, signedHermitianHomAdjoint_standard_toLin', Matrix.toLin'_apply',
    Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
    ← Matrix.toLin'_apply', map_neg]

end TauCeti.FriedbergJacquet
