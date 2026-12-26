/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The representation of a homomorphism into $`\operatorname{GL}_n(A)`

A homomorphism $`\rho : \Gamma \to \operatorname{GL}_n(A)`, where $`\operatorname{GL}_n(A)` is
{name}`Matrix.GeneralLinearGroup` for $`n` and $`A`, defines the linear representation
{forward}`Representation.ofGL` ρ of $`\Gamma` on $`n \to A`, in which $`g` acts by the matrix
$`\rho g`.

## Main definitions

* {forward}`Representation.ofGL` ρ: the linear representation on $`n \to A` of a homomorphism
  $`\rho : \Gamma \to \operatorname{GL}_n(A)`.
* {forward}`Representation.ofGL_toHomUnits`: for a group, the representation of a homomorphism into
  matrices, made invertible by {name}`MonoidHom.toHomUnits`, is the homomorphism read through
  {name}`Matrix.toLinAlgEquiv'`.
* {forward}`Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on $`n \to A` to
  invertible matrices and back recovers the action.
* {forward}`Representation.coeHom_comp_toLin_eq_ofGL`: viewing
  $`r : \Gamma \to \operatorname{GL}_n(R)` as a representation via
  {name}`Matrix.GeneralLinearGroup.toLin` agrees with {forward}`Representation.ofGL` r.
* {forward}`Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff`: a matrix $`T` induces an
  intertwining map between $`\operatorname{ofGL}(\rho) \circ f` and
  $`\operatorname{ofGL}(\sigma) \circ k` if and only if $`T \cdot \rho(f(g)) = \sigma(k(g)) \cdot T`
  for every $`g`.
* {forward}`TauCeti.leftMulRepresentation` u: the representation on $`\prod_x M_n(A)` by left
  multiplication by $`(u_x(g))_x`, for a family of homomorphisms
  $`u_x : \Gamma \to \operatorname{GL}_n(A)`.
* {forward}`Representation.ofGL_comp`: {forward}`Representation.ofGL` commutes with precomposition.
* {forward}`Representation.Equiv.exists_conj_ofGL`: an equivalence between
  {forward}`Representation.ofGL` ρ₀ and {forward}`Representation.ofGL` ρ₁ yields a conjugating
  matrix $`Q : \operatorname{GL}(n, A)`.
* {forward}`TauCeti.adRepresentation` ρ: the adjoint representation
  $`g \mapsto (X \mapsto \rho(g) X \rho(g)^{-1})` of a homomorphism
  $`\rho : \Gamma \to \operatorname{GL}_n(A)` on $`n \times n` matrices, which preserves traces
  ({forward}`TauCeti.trace_adRepresentation`). A matrix is fixed by $`g` exactly when it commutes
  with $`\rho(g)` ({forward}`TauCeti.adRepresentation_apply_eq_self_iff`), and elements mapped into
  the centre of $`\operatorname{GL}_n(A)` act trivially
  ({forward}`TauCeti.adRepresentation_eq_one_of_mem_center`,
  {forward}`TauCeti.adZeroRepresentation_eq_one_of_mem_center`).
* {forward}`TauCeti.adZeroSubrepresentation` ρ and {forward}`TauCeti.adZeroRepresentation` ρ: the
  trace-zero matrices, the subspace underlying the Lie algebra
  {name (scope := "Mathlib.Algebra.Lie.Classical")}`LieAlgebra.SpecialLinear.sl` of
  $`n \times n` matrices over $`A`, as a
  subrepresentation of the adjoint representation, and the representation $`ad^0 \rho` of $`G` on
  them.
-/

public section

noncomputable section

open Matrix

namespace Representation

variable {Γ A : Type*} [Monoid Γ] [CommSemiring A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear representation on $`n \to A` of a homomorphism $`\Gamma \to \operatorname{GL}_n(A)`,
by matrix multiplication. -/
def ofGL (ρ : Γ →* GL n A) : Representation A Γ (n → A) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom (Matrix n n A))).comp ρ

@[simp]
theorem ofGL_apply (ρ : Γ →* GL n A) (g : Γ) : ofGL ρ g = Matrix.toLin' (ρ g : Matrix n n A) :=
  (rfl)

/-- Precomposing with a homomorphism {lean}`f` commutes with {name}`Representation.ofGL`. -/
theorem ofGL_comp {Γ' : Type*} [Monoid Γ'] (ρ : Γ →* GL n A) (f : Γ' →* Γ) :
    ofGL (ρ.comp f) = (ofGL ρ).comp f :=
  -- both sides send `g` to `Matrix.toLin' (ρ (f g))`
  MonoidHom.ext fun _ ↦ (rfl)

/-- For a group {lean}`G`, the representation of a homomorphism {lean}`f : G →* Matrix n n A`, whose
values are invertible, is {lean}`f` read through {name}`Matrix.toLinAlgEquiv'`. -/
theorem ofGL_toHomUnits {G : Type*} [Group G] (f : G →* Matrix n n A) :
    ofGL f.toHomUnits = Matrix.toLinAlgEquiv'.toMonoidHom.comp f :=
  MonoidHom.ext fun _ ↦ (rfl)

/-- Passing a representation on a finite function space to invertible matrices and back recovers
its original action. The inverse of the matrix-to-linear units equivalence is written in simp
normal form. -/
@[simp]
theorem ofGL_mapEquiv_toMatrix_asGroupHom {G : Type*} [Group G]
    (ρ : Representation A G (n → A)) :
    ofGL ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := A) (n := n)).toMulEquiv : _ →* _).comp
      ρ.asGroupHom) = ρ := by
  apply MonoidHom.ext
  intro g
  exact congrArg Units.val
    ((Units.mapEquiv (Matrix.toLinAlgEquiv' (R := A) (n := n)).toMulEquiv).apply_symm_apply
      (ρ.asGroupHom g))

/-- Viewing a homomorphism $`r : \Gamma \to \operatorname{GL}_n(R)` as a linear representation via
{name}`Matrix.GeneralLinearGroup.toLin` agrees with {lean}`Representation.ofGL r`. -/
theorem coeHom_comp_toLin_eq_ofGL {R : Type*} [CommRing R] (r : Γ →* GL n R) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
      Representation R Γ (n → R)) = ofGL r := by
  ext g v i
  simp [Matrix.toLin'_apply']

/-- A matrix {lean}`T` defines an intertwining map between {lean}`(ofGL ρ).comp f` and
{lean}`(ofGL σ).comp k` if and only if $`T \cdot \rho(f(g)) = \sigma(k(g)) \cdot T` for every $`g`.
-/
theorem isIntertwiningMap_ofGL_comp_mulVecLin_iff {G H K m : Type*} [Monoid G] [Monoid H]
    [Monoid K] [Fintype m] [DecidableEq m]
    (ρ : H →* GL n A) (σ : K →* GL m A) (f : G →* H) (k : G →* K) (T : Matrix m n A) :
    IsIntertwiningMap ((ofGL ρ).comp f) ((ofGL σ).comp k) T.mulVecLin ↔
      ∀ g : G, T * (ρ (f g) : Matrix n n A) = (σ (k g) : Matrix m m A) * T := by
  constructor
  · intro h g
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v ↦ ?_
    simpa [ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h.isIntertwining g v
  · intro h
    refine ⟨fun g v ↦ ?_⟩
    simpa [ofGL_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congrArg (· *ᵥ v) (h g)

/-- An equivalence between two {name}`Representation.ofGL` representations over a commutative ring
yields a conjugating matrix $`Q : \operatorname{GL}(n, R)` with
$`\rho_0(g) = Q \cdot \rho_1(g) \cdot Q^{-1}` for all $`g`. -/
theorem Equiv.exists_conj_ofGL {R : Type*} [CommRing R] {ρ₀ ρ₁ : Γ →* GL n R}
    (e : Representation.Equiv (ofGL ρ₀) (ofGL ρ₁)) :
    ∃ Q : GL n R, ∀ g : Γ, ρ₀ g = Q * ρ₁ g * Q⁻¹ := by
  -- the linear equivalence `e`, read as a matrix, conjugates `ρ₀` into `ρ₁`
  obtain ⟨P, hP⟩ : ∃ P : GL n R, ∀ g : Γ, ρ₁ g = P * ρ₀ g * P⁻¹ := by
    refine ⟨Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv), fun g ↦ ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Matrix.GeneralLinearGroup.toLin.injective
    refine Units.ext (LinearMap.ext fun v ↦ ?_)
    simpa using
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v).symm
  exact ⟨P⁻¹, fun g ↦ by simp [hP g, mul_assoc]⟩

end Representation

namespace TauCeti

section LeftMulRepresentation

variable {G X A n : Type*} [Monoid G] [CommSemiring A] [Fintype n] [DecidableEq n]

/-- The representation of {lean}`G` on $`\prod_x M_n(A)` by left multiplication by $`(u_x(g))_x`,
for a family of homomorphisms $`u_x : G \to \operatorname{GL}_n(A)`. -/
def leftMulRepresentation (u : X → G →* GL n A) : Representation A G (X → Matrix n n A) :=
  (Algebra.lmul A (X → Matrix n n A)).toMonoidHom.comp
    (MonoidHom.pi fun x ↦ (Units.coeHom (Matrix n n A)).comp (u x))

/-- {lean}`g` acts on $`\prod_x M_n(A)` by $`v \mapsto (u_x(g) v_x)_x`. -/
@[simp]
theorem leftMulRepresentation_apply (u : X → G →* GL n A) (g : G) (v : X → Matrix n n A)
    (x : X) : leftMulRepresentation u g v x = (u x g : Matrix n n A) * v x :=
  (rfl)

end LeftMulRepresentation

section LeftMulRepresentationRing

variable {G X A n : Type*} [Monoid G] [CommRing A] [Fintype n] [DecidableEq n]

/-- The family $`g \mapsto (u_x(g) - 1)_x` is a cocycle for left multiplication by $`(u_x(g))_x`. -/
theorem sub_one_mul_eq_add_leftMulRepresentation (u : X → G →* GL n A) (g h : G) :
    (fun x ↦ (u x (g * h) : Matrix n n A) - 1) =
      (fun x ↦ (u x g : Matrix n n A) - 1) +
        leftMulRepresentation u g (fun x ↦ (u x h : Matrix n n A) - 1) := by
  funext x
  simp [mul_sub]

end LeftMulRepresentationRing

section adRepresentation

variable {A G G' n : Type*} [CommRing A] [Monoid G] [Monoid G'] [Fintype n] [DecidableEq n]

/-- The adjoint representation of {lean}`G` on $`n \times n` matrices attached to
{lean}`ρ : G →* GL n A`: the element $`g` acts by $`X \mapsto \rho(g) X \rho(g)^{-1}`. -/
def adRepresentation (ρ : G →* GL n A) : Representation A G (Matrix n n A) :=
  (AlgEquiv.toLinearMapHom A (Matrix n n A)).comp (GeneralLinearGroup.innerAut.comp ρ)

@[simp]
theorem adRepresentation_apply (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    adRepresentation ρ g X = (ρ g : Matrix n n A) * X * ((ρ g)⁻¹ : GL n A) :=
  GeneralLinearGroup.innerAut_apply (ρ g) X

theorem adRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adRepresentation (ρ.comp f) = (adRepresentation ρ).comp f :=
  (rfl)

theorem trace_adRepresentation (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    trace (adRepresentation ρ g X) = trace X := by
  rw [adRepresentation_apply, trace_mul_cycle, Units.inv_mul, one_mul]

/-- A matrix is fixed by {lean}`g` in the adjoint representation exactly when it commutes with
{lean}`ρ g`. -/
theorem adRepresentation_apply_eq_self_iff (ρ : G →* GL n A) (g : G) (X : Matrix n n A) :
    adRepresentation ρ g X = X ↔ Commute (ρ g : Matrix n n A) X := by
  rw [adRepresentation_apply, Units.commute_iff_mul_inv_cancel]

/-- An element that {lean}`ρ` maps into the centre of $`\operatorname{GL}(n, A)` acts trivially on
the adjoint representation $`ad \rho`. -/
theorem adRepresentation_eq_one_of_mem_center (ρ : G →* GL n A) {g : G}
    (hg : ρ g ∈ Subgroup.center (GL n A)) : adRepresentation ρ g = 1 := by
  ext X : 1
  rw [adRepresentation_apply, ← GeneralLinearGroup.innerAut_apply,
    (GeneralLinearGroup.innerAut_eq_one_iff (ρ g)).2 hg, AlgEquiv.one_apply,
    one_apply_eq_self]

/-- The trace-zero matrices form a subrepresentation of the adjoint representation, since
conjugation preserves traces. -/
def adZeroSubrepresentation (ρ : G →* GL n A) : Subrepresentation (adRepresentation ρ) where
  toSubmodule := LinearMap.ker (traceLinearMap n A A)
  apply_mem_toSubmodule g X hX := by
    rw [LinearMap.mem_ker, traceLinearMap_apply] at hX ⊢
    rwa [trace_adRepresentation]

@[simp]
theorem mem_adZeroSubrepresentation_iff (ρ : G →* GL n A) {X : Matrix n n A} :
    X ∈ adZeroSubrepresentation ρ ↔ trace X = 0 :=
  LinearMap.mem_ker

/-- The trace-zero adjoint representation $`ad^0 \rho` of {lean}`G` attached to
{lean}`ρ : G →* GL n A`: the element $`g` acts on trace-zero $`n \times n` matrices by
$`X \mapsto \rho(g) X \rho(g)^{-1}`. -/
def adZeroRepresentation (ρ : G →* GL n A) :
    Representation A G (LinearMap.ker (traceLinearMap n A A)) :=
  (adZeroSubrepresentation ρ).toRepresentation

@[simp]
theorem coe_adZeroRepresentation_apply (ρ : G →* GL n A) (g : G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    (adZeroRepresentation ρ g X : Matrix n n A) = adRepresentation ρ g X :=
  (rfl)

theorem adZeroRepresentation_comp (ρ : G →* GL n A) (f : G' →* G) :
    adZeroRepresentation (ρ.comp f) = (adZeroRepresentation ρ).comp f :=
  (rfl)

/-- A trace-zero matrix is fixed by {lean}`g` in $`ad^0 \rho` exactly when it commutes with
{lean}`ρ g`. -/
theorem adZeroRepresentation_apply_eq_self_iff (ρ : G →* GL n A) (g : G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    adZeroRepresentation ρ g X = X ↔ Commute (ρ g : Matrix n n A) X := by
  rw [← Subtype.coe_inj, coe_adZeroRepresentation_apply, adRepresentation_apply_eq_self_iff]

/-- An element that {lean}`ρ` maps into the centre of $`\operatorname{GL}(n, A)` acts trivially on
the trace-zero adjoint representation $`ad^0 \rho`. -/
theorem adZeroRepresentation_eq_one_of_mem_center (ρ : G →* GL n A) {g : G}
    (hg : ρ g ∈ Subgroup.center (GL n A)) : adZeroRepresentation ρ g = 1 := by
  ext X : 1
  apply Subtype.ext
  rw [coe_adZeroRepresentation_apply, adRepresentation_eq_one_of_mem_center ρ hg,
    one_apply_eq_self, one_apply_eq_self]

end adRepresentation

end TauCeti
