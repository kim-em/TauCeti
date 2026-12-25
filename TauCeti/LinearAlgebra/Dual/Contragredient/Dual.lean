/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Basis.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The contragredient dual along a ring isomorphism

Let $`\sigma : S \simeq_{+*} R` be a ring isomorphism of commutative semirings and $`M` an
$`R`-module. The _contragredient dual_ $`\operatorname{ContragredientDual}(\sigma, M)` is the dual
space $`\operatorname{Hom}_R(M, R)` equipped with the $`S`-module structure obtained by restricting
scalars along $`\sigma`:

  $`(s \cdot \varphi)(x) = \varphi(\sigma(s) \cdot x) = \sigma(s) \cdot \varphi(x)`.

For the group algebra $`R = S = O[G]` of a commutative group $`G` over a commutative ring $`O`, with
$`\sigma = \#` the antipode $`g \mapsto g^{-1}`, this is the contragredient action
$`(g \cdot \varphi) x = \varphi (g^{-1} \cdot x)`. More generally, when $`R = R_{\Psi}` is a
character group ring of $`G` over $`O` and $`S = R^\# = R_{\Psi^{-1}}` is its conjugate under
$`\# : R^\# \simeq_{+*} R`, it gives the $`R^\#`-module structure on $`\operatorname{Hom}_R(M, R)`
used by Dasgupta and Kakde to form transposed presentations.

Precomposition turns an $`R`-linear map $`f` from $`M` to $`N` contravariantly into an $`S`-linear
map {forward (full := TauCeti.ContragredientDual.map)}`ContragredientDual.map` $`\sigma` $`f`
from $`\operatorname{ContragredientDual}(\sigma, N)` to
$`\operatorname{ContragredientDual}(\sigma, M)`. Because $`\sigma` is a ring isomorphism,
{forward (full := TauCeti.ContragredientDual.toDualLinearEquiv)}`toDualLinearEquiv` is a
$`\sigma`-semilinear equivalence onto {name}`Module.Dual` $`R` $`M`: a finite $`R`-basis of $`M`
yields an $`S`-basis of $`\operatorname{ContragredientDual}(\sigma, M)`
({forward (full := Module.Basis.contragredientDual)}`Basis.contragredientDual`), freeness is
preserved for finite free modules, and finite generation and projectivity are preserved for finite
projective modules.

## Main definitions

* {forward}`TauCeti.ContragredientDual` $`\sigma` $`M`: {name}`Module.Dual` $`R` $`M` with scalars
  restricted along $`\sigma : S \simeq_{+*} R`.
* {forward}`TauCeti.ContragredientDual.toDual`, {forward}`TauCeti.ContragredientDual.ofDual`: the
  underlying $`R`-linear functional and the constructor from one, packaged semilinearly as
  {forward}`TauCeti.ContragredientDual.toDualLinearEquiv`.
* {forward}`TauCeti.ContragredientDual.map` $`\sigma` $`f`: the contragredient transpose the
  $`S`-linear map from $`\operatorname{ContragredientDual}(\sigma, N)` to
  $`\operatorname{ContragredientDual}(\sigma, M)` of $`f` from $`M` to $`N`.
* {forward}`Module.Basis.contragredientDual` $`b` $`\sigma`: the dual $`S`-basis of
  $`\operatorname{ContragredientDual}(\sigma, M)` attached to a finite $`R`-basis $`b` of $`M`.

## Main results

* {forward}`TauCeti.ContragredientDual.smul_apply`,
  {forward}`TauCeti.ContragredientDual.toDual_smul`: the contragredient action law
  $`(s \cdot \varphi)(x) = \varphi(\sigma(s) \cdot x)` and semilinearity of
  {forward (full := TauCeti.ContragredientDual.toDual)}`toDual`.
* {forward}`TauCeti.ContragredientDual.toMatrix_map`: in dual bases, the matrix of
  {forward (full := TauCeti.ContragredientDual.map)}`ContragredientDual.map` $`\sigma` $`f` is
  the entrywise $`\sigma^{-1}`-image of the transpose of the matrix of $`f`.
* {forward}`TauCeti.ContragredientDual.free`, {forward}`TauCeti.ContragredientDual.finite`,
  {forward}`TauCeti.ContragredientDual.projective`: preservation of freeness for finite free
  modules, and of finite generation and projectivity for finite projective modules.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023),
  §6.1, equation (80).
-/

public section

noncomputable section

open scoped Matrix

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti

/-- *The contragredient dual* of an {lean}`R`-module {lean}`M` along a ring isomorphism
{lean}`σ : S ≃+* R`: $`\operatorname{Hom}_R(M, R)` equipped with the {lean}`S`-module action
$`(s \cdot \varphi)(x) = \varphi(\sigma(s) \cdot x)`. -/
structure ContragredientDual {S R : Type*} [CommSemiring S] [CommSemiring R] (σ : S ≃+* R)
    (M : Type*) [AddCommMonoid M] [Module R M] where
  /-- Construct an element of the contragredient dual from an {lean}`R`-linear functional. -/
  ofDual ::
  /-- The underlying {lean}`R`-linear functional in {lean}`Module.Dual R M`. -/
  toDual : Module.Dual R M

namespace ContragredientDual

section CommSemiring

variable {S R M N P : Type*} [CommSemiring S] [CommSemiring R] {σ : S ≃+* R}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

theorem toDual_injective : Function.Injective (toDual (σ := σ) (M := M))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance : FunLike (ContragredientDual σ M) M R where
  coe φ := φ.toDual
  coe_injective _ _ h := toDual_injective (DFunLike.coe_injective h)

instance : AddMonoidHomClass (ContragredientDual σ M) M R where
  map_add φ := map_add φ.toDual
  map_zero φ := map_zero φ.toDual

@[simp]
theorem coe_toDual (φ : ContragredientDual σ M) : (φ.toDual : M → R) = φ :=
  (rfl)

@[simp]
theorem toDual_apply (φ : ContragredientDual σ M) (x : M) : φ.toDual x = φ x :=
  (rfl)

@[simp]
theorem ofDual_apply (φ : Module.Dual R M) (x : M) : ofDual (σ := σ) φ x = φ x :=
  (rfl)

@[simp]
theorem toDual_ofDual (φ : Module.Dual R M) : (ofDual (σ := σ) φ).toDual = φ :=
  (rfl)

@[simp]
theorem ofDual_toDual (φ : ContragredientDual σ M) : ofDual (σ := σ) φ.toDual = φ :=
  (rfl)

/-- Two elements of the contragredient dual are equal iff they agree on every element of {lean}`M`.
-/
@[ext]
theorem ext {φ ψ : ContragredientDual σ M} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem map_smul_eq_mul (φ : ContragredientDual σ M) (r : R) (x : M) :
    φ (r • x) = r * φ x :=
  (φ.toDual.map_smul r x).trans (smul_eq_mul r (φ x))

instance : Zero (ContragredientDual σ M) := ⟨ofDual 0⟩

instance : Add (ContragredientDual σ M) := ⟨fun φ ψ ↦ ofDual (φ.toDual + ψ.toDual)⟩

instance : SMul ℕ (ContragredientDual σ M) := ⟨fun n φ ↦ ofDual (n • φ.toDual)⟩

instance : AddCommMonoid (ContragredientDual σ M) :=
  toDual_injective.addCommMonoid toDual rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : SMul S (ContragredientDual σ M) := ⟨fun s φ ↦ ofDual (σ s • φ.toDual)⟩

@[simp]
theorem zero_apply (x : M) : (0 : ContragredientDual σ M) x = 0 :=
  (rfl)

@[simp]
theorem add_apply (φ ψ : ContragredientDual σ M) (x : M) : (φ + ψ) x = φ x + ψ x :=
  (rfl)

@[simp]
theorem toDual_zero : (0 : ContragredientDual σ M).toDual = 0 :=
  (rfl)

@[simp]
theorem ofDual_zero : ofDual (σ := σ) (0 : Module.Dual R M) = 0 :=
  (rfl)

@[simp]
theorem toDual_add (φ ψ : ContragredientDual σ M) : (φ + ψ).toDual = φ.toDual + ψ.toDual :=
  (rfl)

@[simp]
theorem ofDual_add (φ ψ : Module.Dual R M) :
    ofDual (σ := σ) (φ + ψ) = ofDual φ + ofDual ψ :=
  (rfl)

/-- {name}`toDual` intertwines the contragredient {lean}`S`-action with the {lean}`R`-action on
{lean}`Module.Dual R M` along {lean}`σ`. -/
@[simp]
theorem toDual_smul (s : S) (φ : ContragredientDual σ M) :
    (s • φ).toDual = σ s • φ.toDual :=
  (rfl)

theorem ofDual_smul (s : S) (φ : Module.Dual R M) :
    ofDual (σ := σ) (σ s • φ) = s • ofDual φ :=
  (rfl)

@[simp]
theorem ofDual_smul' (r : R) (φ : Module.Dual R M) :
    ofDual (σ := σ) (r • φ) = σ.symm r • ofDual φ := by
  rw [← ofDual_smul, σ.apply_symm_apply]

instance : Module S (ContragredientDual σ M) :=
  letI : Module S (Module.Dual R M) := Module.compHom (Module.Dual R M) (σ : S →+* R)
  toDual_injective.module S ⟨⟨toDual, toDual_zero⟩, toDual_add⟩ fun _ _ ↦ rfl

theorem smul_apply_eq_mul (s : S) (φ : ContragredientDual σ M) (x : M) :
    (s • φ) x = σ s * φ x := by
  rw [← toDual_apply, toDual_smul, LinearMap.smul_apply, smul_eq_mul, toDual_apply]

/-- *The contragredient scalar action*: {lean}`(s • φ) x = φ (σ s • x)`. -/
@[simp]
theorem smul_apply (s : S) (φ : ContragredientDual σ M) (x : M) :
    (s • φ) x = φ (σ s • x) := by
  rw [smul_apply_eq_mul, map_smul_eq_mul]

/-- {name}`toDual` and {name}`ofDual` form a {lean}`σ`-semilinear equivalence between
{lean}`ContragredientDual σ M` and {lean}`Module.Dual R M`. -/
def toDualLinearEquiv (σ : S ≃+* R) (M : Type*) [AddCommMonoid M] [Module R M] :
    ContragredientDual σ M ≃ₛₗ[(σ : S →+* R)] Module.Dual R M where
  toFun := toDual
  invFun := ofDual
  map_add' := toDual_add
  map_smul' := toDual_smul
  left_inv := ofDual_toDual
  right_inv := toDual_ofDual

@[simp]
theorem toDualLinearEquiv_apply (φ : ContragredientDual σ M) :
    toDualLinearEquiv σ M φ = φ.toDual :=
  (rfl)

@[simp]
theorem toDualLinearEquiv_symm_apply (φ : Module.Dual R M) :
    (toDualLinearEquiv σ M).symm φ = ofDual φ :=
  (rfl)

/-- Precomposition with {lean}`f : M →ₗ[R] N` as an {lean}`S`-linear map between contragredient
duals. -/
def map (σ : S ≃+* R) (f : M →ₗ[R] N) : ContragredientDual σ N →ₗ[S] ContragredientDual σ M where
  toFun φ := ofDual (φ.toDual.comp f)
  map_add' φ ψ := by ext x; simp
  map_smul' s φ := by ext x; simp [smul_apply]

@[simp]
theorem map_apply (f : M →ₗ[R] N) (φ : ContragredientDual σ N) (x : M) :
    map σ f φ x = φ (f x) :=
  (rfl)

@[simp]
theorem toDual_map (f : M →ₗ[R] N) (φ : ContragredientDual σ N) :
    (map σ f φ).toDual = φ.toDual.comp f :=
  (rfl)

@[simp]
theorem map_ofDual (f : M →ₗ[R] N) (φ : Module.Dual R N) :
    map σ f (ofDual φ) = ofDual (φ.comp f) :=
  (rfl)

@[simp]
theorem map_id : map σ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext φ x
  simp

theorem map_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    map σ (g.comp f) = (map σ f).comp (map σ g) := by
  ext φ x
  simp

@[simp]
protected theorem map_zero : map σ (0 : M →ₗ[R] N) = 0 := by
  ext φ x
  simp

protected theorem map_add (f g : M →ₗ[R] N) : map σ (f + g) = map σ f + map σ g := by
  ext φ x
  simp

/-- {name}`toDualLinearEquiv` intertwines {name}`ContragredientDual.map` with
{name}`LinearMap.dualMap`. -/
theorem toDualLinearEquiv_comp_map (f : M →ₗ[R] N) :
    (toDualLinearEquiv σ M).toLinearMap.comp (map σ f) =
      f.dualMap.comp (toDualLinearEquiv σ N).toLinearMap := by
  ext φ x
  simp

/-- {name}`toDualLinearEquiv` transports the range of {lean}`ContragredientDual.map σ f` to the
range of {lean}`f.dualMap`. -/
theorem map_toDualLinearEquiv_range_map (f : M →ₗ[R] N) :
    (LinearMap.range (map σ f)).map (toDualLinearEquiv σ M).toLinearMap =
      LinearMap.range f.dualMap := by
  rw [← LinearMap.range_comp, toDualLinearEquiv_comp_map, LinearEquiv.range_comp]

/-- The evaluation equivalence $`\varphi \mapsto \sigma^{-1}(\varphi 1)` maps the range of
{lean}`ContragredientDual.map σ (LinearMap.mulLeft R a)` onto {lean}`Ideal.span {σ.symm a}`. -/
theorem map_range_map_mulLeft (σ : S ≃+* R) (a : R) :
    (LinearMap.range (map σ (LinearMap.mulLeft R a))).map
        ((toDualLinearEquiv σ R).trans
          ((LinearMap.ringLmapEquivSelf R R R).trans σ.toSemilinearEquiv.symm)).toLinearMap =
      Ideal.span {σ.symm a} := by
  have hdual := map_toDualLinearEquiv_range_map (σ := σ) (LinearMap.mulLeft R a)
  have hspan : (LinearMap.range (LinearMap.mulLeft R a).dualMap).map
      ((LinearMap.ringLmapEquivSelf R R R).trans σ.toSemilinearEquiv.symm).toLinearMap =
      Ideal.span {σ.symm a} := by
    rw [LinearMap.range_dualMap_dual_eq_span_singleton, Submodule.map_span]
    simp [Ideal.submodule_span_eq]
  rw [← hspan, ← hdual, ← Submodule.map_comp, ← LinearEquiv.coe_trans]

/-- An {lean}`R`-linear equivalence {lean}`M ≃ₗ[R] N` induces an {lean}`S`-linear equivalence of
contragredient duals in the contravariant direction. -/
def congr (σ : S ≃+* R) (e : M ≃ₗ[R] N) :
    ContragredientDual σ N ≃ₗ[S] ContragredientDual σ M :=
  (toDualLinearEquiv σ N).trans (e.dualMap.trans (toDualLinearEquiv σ M).symm)

@[simp]
theorem congr_apply (e : M ≃ₗ[R] N) (φ : ContragredientDual σ N) (x : M) :
    congr σ e φ x = φ (e x) :=
  (rfl)

@[simp]
theorem congr_symm (e : M ≃ₗ[R] N) : (congr σ e).symm = congr σ e.symm := by
  refine LinearEquiv.ext fun φ ↦ ?_
  rw [LinearEquiv.symm_apply_eq]
  ext x
  simp

end CommSemiring

section CommRing

variable {S R M N : Type*} [CommRing S] [CommRing R] {σ : S ≃+* R}
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

instance : Neg (ContragredientDual σ M) := ⟨fun φ ↦ ofDual (-φ.toDual)⟩

instance : Sub (ContragredientDual σ M) := ⟨fun φ ψ ↦ ofDual (φ.toDual - ψ.toDual)⟩

instance : SMul ℤ (ContragredientDual σ M) := ⟨fun z φ ↦ ofDual (z • φ.toDual)⟩

instance : AddCommGroup (ContragredientDual σ M) :=
  toDual_injective.addCommGroup toDual
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[simp]
theorem neg_apply (φ : ContragredientDual σ M) (x : M) : (-φ) x = -φ x :=
  (rfl)

@[simp]
theorem sub_apply (φ ψ : ContragredientDual σ M) (x : M) : (φ - ψ) x = φ x - ψ x :=
  (rfl)

@[simp]
theorem toDual_neg (φ : ContragredientDual σ M) : (-φ).toDual = -φ.toDual :=
  (rfl)

@[simp]
theorem ofDual_neg (φ : Module.Dual R M) : ofDual (σ := σ) (-φ) = -ofDual φ :=
  (rfl)

@[simp]
theorem toDual_sub (φ ψ : ContragredientDual σ M) : (φ - ψ).toDual = φ.toDual - ψ.toDual :=
  (rfl)

@[simp]
theorem ofDual_sub (φ ψ : Module.Dual R M) :
    ofDual (σ := σ) (φ - ψ) = ofDual φ - ofDual ψ :=
  (rfl)

protected theorem map_neg (f : M →ₗ[R] N) : map σ (-f) = -map σ f := by
  ext φ x
  simp

protected theorem map_sub (f g : M →ₗ[R] N) : map σ (f - g) = map σ f - map σ g := by
  ext φ x
  simp

end CommRing

end ContragredientDual

end TauCeti

namespace Module.Basis

open TauCeti

variable {ι S R M : Type*} [Finite ι] [CommSemiring S] [CommSemiring R]
  [AddCommMonoid M] [Module R M]

/-- *Dual basis of the contragredient dual.* A finite {lean}`R`-basis {lean}`b` of {lean}`M` yields
an {lean}`S`-basis of {lean}`ContragredientDual σ M` whose $`i`-th basis vector is
{name (full := TauCeti.ContragredientDual.ofDual)}`ContragredientDual.ofDual` applied to
{name}`Module.Basis.coord` $`b` $`i` and whose $`i`-th coordinate of $`\varphi` is
$`\sigma^{-1}(\varphi(b(i)))`. -/
def contragredientDual (b : Module.Basis ι R M) (σ : S ≃+* R) :
    Module.Basis ι S (ContragredientDual σ M) :=
  letI := Classical.decEq ι
  b.dualBasis.mapₛₗ (ContragredientDual.toDualLinearEquiv σ M).symm

@[simp]
theorem contragredientDual_apply (b : Module.Basis ι R M) (σ : S ≃+* R) (i : ι) :
    b.contragredientDual σ i = ContragredientDual.ofDual (σ := σ) (b.coord i) := by
  classical
  simp [contragredientDual, Module.Basis.mapₛₗ_apply]

@[simp]
theorem contragredientDual_repr_apply (b : Module.Basis ι R M) (σ : S ≃+* R)
    (φ : ContragredientDual σ M) (i : ι) :
    (b.contragredientDual σ).repr φ i = σ.symm (φ (b i)) := by
  simp [contragredientDual, Module.Basis.mapₛₗ_repr, Module.Basis.dualBasis_repr]

theorem contragredientDual_equivFun_apply (b : Module.Basis ι R M) (σ : S ≃+* R)
    (φ : ContragredientDual σ M) (i : ι) :
    (b.contragredientDual σ).equivFun φ i = σ.symm (φ (b i)) := by
  rw [Module.Basis.equivFun_apply, contragredientDual_repr_apply]

theorem contragredientDual_apply_self (b : Module.Basis ι R M) (σ : S ≃+* R) [DecidableEq ι]
    (i j : ι) : b.contragredientDual σ i (b j) = if j = i then 1 else 0 := by
  rw [contragredientDual_apply, ContragredientDual.ofDual_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end Module.Basis

namespace TauCeti.ContragredientDual

section MatrixAndProjective

variable {S R M N : Type*} [CommSemiring S] [CommSemiring R] {σ : S ≃+* R}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- In the contragredient dual bases attached to finite bases {lean}`b₁` of {lean}`M` and {lean}`b₀`
of {lean}`N`, the matrix of {lean}`ContragredientDual.map σ f` is the transpose of the matrix of
{lean}`f` with $`\sigma^{-1}` applied entrywise. -/
theorem toMatrix_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (σ : S ≃+* R) (b₁ : Module.Basis ι R M) (b₀ : Module.Basis κ R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix (b₀.contragredientDual σ) (b₁.contragredientDual σ) (map σ f) =
      (LinearMap.toMatrix b₁ b₀ f)ᵀ.map σ.symm := by
  ext i j
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- For a matrix {lean}`A`, the matrix of {lean}`ContragredientDual.map σ (Matrix.toLin' A)` in the
contragredient duals of the standard bases is {lean}`Aᵀ.map σ.symm`. -/
theorem toMatrix_map_toLin' {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (σ : S ≃+* R) (A : Matrix ι κ R) :
    LinearMap.toMatrix ((Pi.basisFun R ι).contragredientDual σ)
        ((Pi.basisFun R κ).contragredientDual σ) (map σ (Matrix.toLin' A)) =
      Aᵀ.map σ.symm := by
  rw [toMatrix_map, ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]

instance free [Module.Finite R M] [Module.Free R M] :
    Module.Free S (ContragredientDual σ M) :=
  .of_basis ((Module.Free.chooseBasis R M).contragredientDual σ)

instance projective [Module.Finite R M] [Module.Projective R M] :
    Module.Projective S (ContragredientDual σ M) :=
  Module.Projective.of_equiv (toDualLinearEquiv σ M).symm

instance finite [Module.Finite R M] [Module.Projective R M] :
    Module.Finite S (ContragredientDual σ M) :=
  Module.Finite.of_surjective (toDualLinearEquiv σ M).symm.toLinearMap
    (toDualLinearEquiv σ M).symm.surjective

end MatrixAndProjective

section Examples

-- Under the coordinate swap `σ = RingEquiv.prodComm` on `R × R`, the contragredient action of
-- `(1, 0)` on `id` evaluates at `1` to `(0, 1)`.
example {R : Type*} [CommRing R] :
    (((1, 0) : R × R) • ofDual (σ := (RingEquiv.prodComm : R × R ≃+* R × R)) LinearMap.id) 1 =
      (0, 1) := by
  simp

-- For `σ = id`, the contragredient dual recovers the ordinary dual action `(s • φ) x = s * φ x`.
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : R) (φ : ContragredientDual (RingEquiv.refl R) M) (x : M) :
    (s • φ) x = s * φ x :=
  smul_apply_eq_mul s φ x

-- When `R` is nontrivial, the contragredient action `((1, 0) • id) 1 = (0, 1)` along
-- `RingEquiv.prodComm` differs from the ordinary dual value `((1, 0) • id) 1 = (1, 0)`.
example {R : Type*} [CommRing R] [Nontrivial R] :
    (((1, 0) : R × R) • ofDual (σ := (RingEquiv.prodComm : R × R ≃+* R × R)) LinearMap.id) 1 ≠
      (((1, 0) : R × R) • (LinearMap.id : Module.Dual (R × R) (R × R))) 1 := by
  intro h
  have hfst := congrArg Prod.fst h
  simp at hfst

end Examples

end TauCeti.ContragredientDual
