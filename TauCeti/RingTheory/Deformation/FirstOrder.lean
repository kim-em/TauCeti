/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation

import TauCeti.Algebra.Lie.GeneralLinear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# First-order deformations of a matrix representation and $`H^1(G, ad \rho)`

Let $`A` be a commutative ring, $`G` a group and $`\rho \colon G \to \operatorname{GL}_n(A)` a
representation. A _lift_ of $`\rho` to the dual numbers $`A[\varepsilon] = A[X]/(X^2)` is a
homomorphism $`G \to \operatorname{GL}_n(A[\varepsilon])` reducing to $`\rho` modulo $`\varepsilon`.
Two lifts are _equivalent_ when they are conjugate by a matrix congruent to the identity modulo
$`\varepsilon`, that is, by an element of the kernel of the reduction. A _first-order deformation_
of $`\rho` is an equivalence class of lifts.

Every invertible matrix over $`A[\varepsilon]` reducing to $`P` is $`(1 + \varepsilon Q) P` for a
unique matrix $`Q` over $`A`. Writing a lift as $`g \mapsto (1 + \varepsilon X(g)) \rho(g)`, the
lift is multiplicative exactly when $`X(gh) = \rho(g) X(h) \rho(g)^{-1} + X(g)`, that is, when $`X`
is a $`1`-cocycle of the adjoint representation $`ad \rho`, that is {name}`TauCeti.adRepresentation`
applied to ρ, of $`G` on $`n \times n` matrices. Conjugating by $`1 + \varepsilon Y` changes $`X` by
the coboundary of $`-Y`. So the first-order deformations are in bijection with $`H^1(G, ad \rho)`,
and this bijection is compatible with restriction along group homomorphisms.

The determinant of $`(1 + \varepsilon Q) P` is $`\det P + \varepsilon tr(Q) \det P`. Hence a lift
has constant determinant (the determinant of $`\rho`, viewed over $`A[\varepsilon]`) exactly when
its cocycle takes values in trace-zero matrices, that is, in the trace-zero adjoint representation
$`ad^0 \rho`, that is {name}`TauCeti.adZeroRepresentation` applied to ρ. So the classes of
constant-determinant deformations in $`H^1(G, ad \rho)` are the image of $`H^1(G, ad^0 \rho)`. When
the rank is a unit in $`A`, for instance over an Artinian $`\mathbb{C}`-algebra, every matrix is a
trace-zero matrix plus a scalar one, and scalars have zero coboundary. Then
$`H^1(G, ad^0 \rho) \to H^1(G, ad \rho)` is injective and the constant-determinant deformations are
in bijection with $`H^1(G, ad^0 \rho)`, again compatibly with restriction.

For a normal subgroup $`N` of $`G`, the restriction to $`N` of a class in $`H^1(G, ad^0 \rho)` is
invariant under $`G / N`. So if $`H^1(N, ad^0 \rho)` has no nonzero $`G / N`-invariants, every
constant-determinant deformation of $`\rho` restricts on $`N` to the constant deformation, and a
constant-determinant lift restricts on $`N` to a conjugate of the constant lift by
$`1 + \varepsilon Y` with $`Y` of trace zero.

## Main definitions

* {forward}`TauCeti.DualNumberLift` ρ: the lifts of $`\rho` to the dual numbers, with the
  conjugation action of the kernel {forward}`TauCeti.glDualNumberKernel` n A of the reduction modulo
  $`\varepsilon`.
* {forward}`TauCeti.DualNumberDeformation` ρ: the first-order deformations of $`\rho`, the orbits of
  that action.
* {forward}`TauCeti.DualNumberLift.cocycleEquiv` ρ: lifts are the same as $`1`-cocycles of
  $`ad \rho`.
* {forward}`TauCeti.DualNumberDeformation.equivH1` ρ: first-order deformations are classes in
  $`H^1(G, ad \rho)`.
* {forward}`TauCeti.DualNumberLift.HasConstDet` and
  {forward}`TauCeti.DualNumberDeformation.HasConstDet`: lifts and deformations with constant
  determinant.
* {forward}`TauCeti.DualNumberLift.const` ρ: the constant lift $`g \mapsto \rho(g)`.
* {forward}`TauCeti.DualNumberDeformation.constDetEquivH1` ρ hn: when the rank is a unit, the
  constant-determinant deformations are classes in $`H^1(G, ad^0 \rho)`.

## Main results

* {forward}`TauCeti.DualNumberLift.cocycleFun_firstOrderMatrix_smul`: conjugating by
  $`1 + \varepsilon Y` subtracts the coboundary of $`Y`.
* {forward}`TauCeti.DualNumberDeformation.equivH1_restrict`: the bijection commutes with restriction
  along a group homomorphism and the induced map on $`H^1`.
* {forward}`TauCeti.DualNumberLift.hasConstDet_iff_exists_trace_eq_zero`: a lift has constant
  determinant exactly when its class in $`H^1(G, ad \rho)` is represented by a trace-zero cocycle.
* {forward}`TauCeti.DualNumberDeformation.hasConstDet_iff_equivH1_mem_range`: a deformation has
  constant determinant exactly when its class in $`H^1(G, ad \rho)` comes from $`H^1(G, ad^0 \rho)`.
* {forward}`TauCeti.map_adZeroInclusion_injective`: $`H^1(G, ad^0 \rho) \to H^1(G, ad \rho)` is
  injective when the rank is a unit.
* {forward}`TauCeti.DualNumberDeformation.constDetEquivH1_restrict`: the bijection with
  $`H^1(G, ad^0 \rho)` is natural in the group.
* {forward}`TauCeti.DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const` and
  {forward}`TauCeti.DualNumberDeformation.restrict_subtype_eq_mk_const`: if $`H^1(N, ad^0 \rho)` has
  no nonzero $`G / N`-invariants, constant-determinant lifts and deformations restrict on $`N` to
  the constant one, up to conjugation by $`1 + \varepsilon Y` with $`Y` of trace zero.

## References

* B. Mazur, _Deforming Galois representations_, in _Galois groups over ℚ_, MSRI Publications 16
  (1989), §1.2.
* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Lemmas 3.1.1 and 3.1.2.
-/

public section

open Matrix TrivSqZeroExt groupCohomology CategoryTheory
open scoped DualNumber

namespace TauCeti

universe u

variable {A G G' n : Type u} [CommRing A] [Group G] [Group G'] [Fintype n] [DecidableEq n]

/-- The identification of the restriction of $`ad \rho` along {lean}`f : G' →* G` with
$`ad (\rho \circ f)`. -/
noncomputable def adRepresentationResHom (ρ : G →* GL n A) (f : G' →* G) :
    Rep.res f (Rep.of (adRepresentation ρ)) ⟶ Rep.of (adRepresentation (ρ.comp f)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ by
    simp only [adRepresentation_comp, LinearMap.id_comp, LinearMap.comp_id]⟩

@[simp]
theorem adRepresentationResHom_hom_apply (ρ : G →* GL n A) (f : G' →* G) (X : Matrix n n A) :
    (adRepresentationResHom ρ f).hom X = X :=
  (rfl)

/-! ### The trace-zero adjoint representation on $`H^1` -/

/-- The inclusion $`ad^0 \rho \longrightarrow ad \rho` of the trace-zero matrices into all matrices.
-/
noncomputable def adZeroInclusion (ρ : G →* GL n A) :
    Rep.of (adZeroRepresentation ρ) ⟶ Rep.of (adRepresentation ρ) :=
  Rep.ofHom ⟨(LinearMap.ker (traceLinearMap n A A)).subtype, fun _ ↦ LinearMap.ext fun _ ↦ by
    simp⟩

@[simp]
theorem adZeroInclusion_hom_apply (ρ : G →* GL n A) (X : LinearMap.ker (traceLinearMap n A A)) :
    (adZeroInclusion ρ).hom X = X :=
  (rfl)

/-- The identification of the restriction of $`ad^0 \rho` along {lean}`f : G' →* G` with
$`ad^0 (\rho \circ f)`. -/
noncomputable def adZeroRepresentationResHom (ρ : G →* GL n A) (f : G' →* G) :
    Rep.res f (Rep.of (adZeroRepresentation ρ)) ⟶ Rep.of (adZeroRepresentation (ρ.comp f)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp⟩

@[simp]
theorem adZeroRepresentationResHom_hom_apply (ρ : G →* GL n A) (f : G' →* G)
    (X : LinearMap.ker (traceLinearMap n A A)) :
    (adZeroRepresentationResHom ρ f).hom X = X :=
  (rfl)

/-- Restriction along {lean}`f : G' →* G` commutes with the maps $`H^1(ad^0) \to H^1(ad)` induced by
the inclusions of the trace-zero matrices. -/
theorem map_adRepresentationResHom_map_adZeroInclusion (ρ : G →* GL n A) (f : G' →* G)
    (c : H1 (Rep.of (adZeroRepresentation ρ))) :
    groupCohomology.map f (adRepresentationResHom ρ f) 1
        (groupCohomology.map (MonoidHom.id G) (adZeroInclusion ρ) 1 c) =
      groupCohomology.map (MonoidHom.id G') (adZeroInclusion (ρ.comp f)) 1
        (groupCohomology.map f (adZeroRepresentationResHom ρ f) 1 c) := by
  induction c using H1_induction_on with
  | h X =>
    simp only [H1π_comp_map_apply]
    exact congr_arg _ (cocycles₁_ext fun _ ↦ rfl)

/-- The map $`H^1(G, ad^0 \rho) \to H^1(G, ad \rho)` induced by the inclusion of the trace-zero
matrices is injective when the rank is a unit in {lean}`A` (or zero). -/
theorem map_adZeroInclusion_injective (ρ : G →* GL n A)
    (hn : Nonempty n → IsUnit (Fintype.card n : A)) :
    Function.Injective
      (groupCohomology.map (A := Rep.of (adZeroRepresentation ρ)) (MonoidHom.id G)
        (adZeroInclusion ρ) 1) := by
  refine (injective_iff_map_eq_zero
    (groupCohomology.map (A := Rep.of (adZeroRepresentation ρ)) (MonoidHom.id G)
      (adZeroInclusion ρ) 1).hom).2
    fun c hc ↦ ?_
  induction c using H1_induction_on with | h X => ?_
  rw [H1π_comp_map_apply, H1π_eq_zero_iff] at hc
  obtain ⟨Y, hY⟩ := hc
  obtain ⟨Y₀, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq hn Y
  have hY₀ : (Y₀ : Matrix n n A) ∈ LinearMap.ker (traceLinearMap n A A) :=
    LinearMap.mem_ker.2 (LieAlgebra.SpecialLinear.mem_sl_iff.mp Y₀.property)
  refine (H1π_eq_zero_iff X).2 ⟨⟨Y₀, hY₀⟩, funext fun g ↦ Subtype.ext ?_⟩
  have hscalar : adRepresentation ρ g (r • 1) = r • 1 := by simp
  have := congr_fun hY g
  rw [d₀₁_hom_apply, Rep.of_ρ, map_add, hscalar, add_sub_add_right_eq_sub] at this
  rw [d₀₁_hom_apply, Submodule.coe_sub, Rep.of_ρ, coe_adZeroRepresentation_apply, this,
    groupCohomology.mapCocycles₁_apply, MonoidHom.id_apply, adZeroInclusion_hom_apply]

/-- The lifts of {lean}`ρ` to the dual numbers: the homomorphisms {lean}`G →* GL n A[ε]` reducing to
{lean}`ρ` modulo $`\varepsilon`. -/
structure DualNumberLift (ρ : G →* GL n A) : Type u where
  /-- The underlying homomorphism {lean}`G →* GL n A[ε]` of a lift. -/
  toHom : G →* GL n (DualNumber A)
  /-- A lift reduces to {lean}`ρ` modulo $`\varepsilon`. -/
  glDualNumberReduction_comp_toHom : (glDualNumberReduction n A).comp toHom = ρ

namespace DualNumberLift

variable {ρ : G →* GL n A}

@[simp]
theorem glDualNumberReduction_toHom (σ : DualNumberLift ρ) (g : G) :
    glDualNumberReduction n A (σ.toHom g) = ρ g :=
  DFunLike.congr_fun σ.glDualNumberReduction_comp_toHom g

theorem toHom_injective : Function.Injective (toHom (ρ := ρ)) := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ (rfl : σ = τ)
  rfl

@[ext]
theorem ext {σ τ : DualNumberLift ρ} (h : σ.toHom = τ.toHom) : σ = τ :=
  toHom_injective h

/-- The conjugate $`\beta \sigma \beta^{-1}` of a lift by an element of the kernel of the reduction.
-/
instance instSMul : SMul (glDualNumberKernel n A) (DualNumberLift ρ) where
  smul β σ := ⟨(MulAut.conj (β : GL n (DualNumber A))).toMonoidHom.comp σ.toHom, by
    ext1 g
    simp [MonoidHom.mem_ker.1 β.property]⟩

@[simp]
theorem toHom_smul (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) (g : G) :
    (β • σ).toHom g = β * σ.toHom g * (β : GL n (DualNumber A))⁻¹ :=
  (rfl)

/-- Conjugation by the kernel of the reduction modulo $`\varepsilon` acts on lifts. -/
instance instMulAction : MulAction (glDualNumberKernel n A) (DualNumberLift ρ) where
  one_smul σ := by
    ext1; ext1 g
    simp
  mul_smul β γ σ := by
    ext1; ext1 g
    simp [mul_assoc]

variable (ρ) in
/-- The lift $`g \mapsto (1 + \varepsilon X(g)) \rho(g)` of {lean}`ρ` attached to a $`1`-cocycle
{lean}`X` of the adjoint representation. -/
def ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) : DualNumberLift ρ :=
  ⟨{ toFun g := firstOrderMatrix (ρ g) (X g)
     map_one' := by simp
     map_mul' g h := by
       rw [firstOrderMatrix_mul, map_mul, (mem_cocycles₁_iff X).1 X.property g h, add_comm,
         Rep.of_ρ, adRepresentation_apply] }, by ext1 g; simp⟩

@[simp]
theorem toHom_ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) (g : G) :
    (ofCocycle ρ X).toHom g = firstOrderMatrix (ρ g) (X g) :=
  (rfl)

/-- The cocycle $`X` of a lift $`g \mapsto (1 + \varepsilon X(g)) \rho(g)`. -/
def cocycleFun (σ : DualNumberLift ρ) (g : G) : Matrix n n A :=
  (dualNumberEquiv (σ.toHom g : Matrix n n (DualNumber A))).snd * ((ρ g)⁻¹ : GL n A)

theorem toHom_eq_firstOrderMatrix (σ : DualNumberLift ρ) (g : G) :
    σ.toHom g = firstOrderMatrix (ρ g) (σ.cocycleFun g) := by
  conv_lhs => rw [eq_firstOrderMatrix (σ.toHom g)]
  simp only [glDualNumberReduction_toHom, cocycleFun]

theorem cocycleFun_mem_cocycles₁ (σ : DualNumberLift ρ) :
    σ.cocycleFun ∈ cocycles₁ (Rep.of (adRepresentation ρ)) := by
  refine (mem_cocycles₁_iff _).2 fun g h ↦ firstOrderMatrix_injective (ρ (g * h)) ?_
  have := σ.toHom.map_mul g h
  rw [toHom_eq_firstOrderMatrix, toHom_eq_firstOrderMatrix, toHom_eq_firstOrderMatrix,
    firstOrderMatrix_mul, ← map_mul] at this
  rw [this, add_comm, Rep.of_ρ, adRepresentation_apply]

variable (ρ) in
/-- Lifts of {lean}`ρ` to the dual numbers are the same as $`1`-cocycles of $`ad \rho`. -/
def cocycleEquiv : cocycles₁ (Rep.of (adRepresentation ρ)) ≃ DualNumberLift ρ where
  toFun := ofCocycle ρ
  invFun σ := ⟨σ.cocycleFun, σ.cocycleFun_mem_cocycles₁⟩
  left_inv X := cocycles₁_ext fun g ↦
    firstOrderMatrix_injective (ρ g) ((ofCocycle ρ X).toHom_eq_firstOrderMatrix g).symm
  right_inv σ := by
    ext1; ext1 g
    exact (σ.toHom_eq_firstOrderMatrix g).symm

@[simp]
theorem cocycleEquiv_apply (X : cocycles₁ (Rep.of (adRepresentation ρ))) :
    cocycleEquiv ρ X = ofCocycle ρ X :=
  (rfl)

@[simp]
theorem cocycleEquiv_symm_apply (σ : DualNumberLift ρ) (g : G) :
    (cocycleEquiv ρ).symm σ g = σ.cocycleFun g :=
  (rfl)

@[simp]
theorem cocycleFun_ofCocycle (X : cocycles₁ (Rep.of (adRepresentation ρ))) :
    (ofCocycle ρ X).cocycleFun = X :=
  funext fun g ↦ congr_arg (· g) ((cocycleEquiv ρ).symm_apply_apply X)

/-- Conjugating a lift by $`1 + \varepsilon Y` subtracts the coboundary of {lean}`Y` from its
cocycle. -/
theorem cocycleFun_firstOrderMatrix_smul (σ : DualNumberLift ρ) (Y : Matrix n n A) :
    ((⟨firstOrderMatrix 1 Y, firstOrderMatrix_one_mem_glDualNumberKernel Y⟩ :
        glDualNumberKernel n A) • σ).cocycleFun =
      σ.cocycleFun - (d₀₁ (Rep.of (adRepresentation ρ))).hom Y := by
  funext g
  apply firstOrderMatrix_injective (ρ g)
  rw [← toHom_eq_firstOrderMatrix, toHom_smul, toHom_eq_firstOrderMatrix, firstOrderMatrix_one_inv,
    firstOrderMatrix_mul, firstOrderMatrix_mul]
  simp only [one_mul, mul_one, Units.val_one, inv_one, Pi.sub_apply]
  congr 1
  rw [d₀₁_hom_apply, Rep.of_ρ, adRepresentation_apply]
  simp only [mul_neg, neg_mul]
  abel

/-- Two lifts are equivalent exactly when their cocycles differ by a coboundary. -/
theorem orbitRel_iff (σ τ : DualNumberLift ρ) :
    MulAction.orbitRel (glDualNumberKernel n A) (DualNumberLift ρ) σ τ ↔
      σ.cocycleFun - τ.cocycleFun ∈ coboundaries₁ (Rep.of (adRepresentation ρ)) := by
  constructor
  · rintro ⟨⟨β, hβ⟩, rfl⟩
    obtain ⟨Y, rfl⟩ := (mem_glDualNumberKernel_iff β).1 hβ
    rw [cocycleFun_firstOrderMatrix_smul, sub_sub_cancel_left]
    exact ⟨-Y, by simp⟩
  · rintro ⟨Y, hY⟩
    refine ⟨⟨firstOrderMatrix 1 (-Y), firstOrderMatrix_one_mem_glDualNumberKernel _⟩,
      (cocycleEquiv ρ).symm.injective (cocycles₁_ext fun g ↦ ?_)⟩
    have := congr_fun hY g
    rw [cocycleEquiv_symm_apply, cocycleEquiv_symm_apply, cocycleFun_firstOrderMatrix_smul,
      map_neg]
    simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢
    rw [this]
    abel

/-- The restriction $`\sigma \circ f` of a lift along a group homomorphism {lean}`f : G' →* G`. -/
def restrict (f : G' →* G) (σ : DualNumberLift ρ) : DualNumberLift (ρ.comp f) :=
  ⟨σ.toHom.comp f, by
    rw [← MonoidHom.comp_assoc]
    exact congr_arg (·.comp f) σ.glDualNumberReduction_comp_toHom⟩

@[simp]
theorem toHom_restrict (f : G' →* G) (σ : DualNumberLift ρ) (g : G') :
    (restrict f σ).toHom g = σ.toHom (f g) :=
  (rfl)

theorem restrict_smul (f : G' →* G) (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) :
    restrict f (β • σ) = β • restrict f σ := by
  ext1; ext1 g
  simp

@[simp]
theorem cocycleFun_restrict (f : G' →* G) (σ : DualNumberLift ρ) :
    (restrict f σ).cocycleFun = σ.cocycleFun ∘ f :=
  (rfl)

/-- A lift {lean}`σ` of {lean}`ρ` has _constant determinant_ when $`\det \sigma(g) = \det \rho(g)`
for every $`g`, the determinant of $`\rho(g)` being viewed over the dual numbers. -/
def HasConstDet (σ : DualNumberLift ρ) : Prop :=
  ∀ g, det (σ.toHom g : Matrix n n (DualNumber A)) = inl (det (ρ g : Matrix n n A))

theorem hasConstDet_iff (σ : DualNumberLift ρ) :
    σ.HasConstDet ↔
      ∀ g, det (σ.toHom g : Matrix n n (DualNumber A)) = inl (det (ρ g : Matrix n n A)) :=
  Iff.rfl

/-- A lift has constant determinant exactly when its cocycle takes values in trace-zero
matrices. -/
theorem hasConstDet_iff_trace_cocycleFun_eq_zero (σ : DualNumberLift ρ) :
    σ.HasConstDet ↔ ∀ g, trace (σ.cocycleFun g) = 0 := by
  refine forall_congr' fun g ↦ ?_
  rw [toHom_eq_firstOrderMatrix, det_firstOrderMatrix, add_eq_left,
    (inr_injective (R := A)).eq_iff' (inr_zero A)]
  exact (isUnits_det_units (ρ g)).mul_left_eq_zero

/-- A lift has constant determinant exactly when its class in $`H^1(G, ad \rho)` is represented by a
cocycle with values in trace-zero matrices. -/
theorem hasConstDet_iff_exists_trace_eq_zero (σ : DualNumberLift ρ) :
    σ.HasConstDet ↔
      ∃ X : cocycles₁ (Rep.of (adRepresentation ρ)), (∀ g, trace (X g) = 0) ∧
        H1π _ X = H1π _ ((cocycleEquiv ρ).symm σ) := by
  rw [hasConstDet_iff_trace_cocycleFun_eq_zero]
  refine ⟨fun h ↦ ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨X, hX, hXσ⟩ g
  obtain ⟨Y, hY⟩ := (H1π_eq_iff _ _).1 hXσ
  have h := congr_fun hY g
  rw [d₀₁_hom_apply, Pi.sub_apply, cocycleEquiv_symm_apply] at h
  have h₂ : σ.cocycleFun g = X g - ((Rep.of (adRepresentation ρ)).ρ g Y - Y) := by
    rw [h]
    exact (sub_sub_cancel _ _).symm
  simp only [h₂, trace_sub, hX, trace_adRepresentation, sub_self]

/-- Conjugation by the kernel of the reduction preserves the determinant. -/
@[simp]
theorem hasConstDet_smul (β : glDualNumberKernel n A) (σ : DualNumberLift ρ) :
    (β • σ).HasConstDet ↔ σ.HasConstDet := by
  simp only [hasConstDet_iff, toHom_smul, Units.val_mul, det_units_conj]

theorem HasConstDet.restrict {σ : DualNumberLift ρ} (hσ : σ.HasConstDet) (f : G' →* G) :
    (σ.restrict f).HasConstDet :=
  fun g ↦ hσ (f g)

variable (ρ) in
/-- The constant lift $`g \mapsto \rho(g)` of {lean}`ρ`, with the matrices $`\rho(g)` viewed over
the dual numbers: the lift of the zero cocycle. -/
noncomputable def const : DualNumberLift ρ :=
  ofCocycle ρ 0

@[simp]
theorem toHom_const (g : G) : (const ρ).toHom g = firstOrderMatrix (ρ g) 0 :=
  (rfl)

@[simp]
theorem cocycleFun_const : (const ρ).cocycleFun = 0 :=
  cocycleFun_ofCocycle 0

theorem hasConstDet_const : (const ρ).HasConstDet :=
  (hasConstDet_iff_trace_cocycleFun_eq_zero _).2 fun g ↦ by simp

variable (ρ) in
/-- The constant lift corresponds to the zero cocycle. -/
@[simp]
theorem cocycleEquiv_symm_const : (cocycleEquiv ρ).symm (const ρ) = 0 :=
  (cocycleEquiv ρ).symm_apply_apply 0

/-- The cocycle of a lift with constant determinant, as a $`1`-cocycle of the trace-zero adjoint
representation $`ad^0 \rho`. -/
noncomputable def adZeroCocycle (σ : DualNumberLift ρ) (hσ : σ.HasConstDet) :
    cocycles₁ (Rep.of (adZeroRepresentation ρ)) :=
  ⟨fun g ↦ ⟨σ.cocycleFun g,
      LinearMap.mem_ker.2 ((hasConstDet_iff_trace_cocycleFun_eq_zero σ).1 hσ g)⟩,
    (mem_cocycles₁_iff _).2 fun g h ↦ Subtype.ext <| by
      rw [Submodule.coe_add, Rep.of_ρ, coe_adZeroRepresentation_apply]
      exact (mem_cocycles₁_iff _).1 σ.cocycleFun_mem_cocycles₁ g h⟩

@[simp]
theorem coe_adZeroCocycle_apply (σ : DualNumberLift ρ) (hσ : σ.HasConstDet) (g : G) :
    (σ.adZeroCocycle hσ g : Matrix n n A) = σ.cocycleFun g :=
  (rfl)

/-- The cocycle of a lift with constant determinant, viewed in $`ad \rho` again, is the cocycle of
the lift. -/
@[simp]
theorem mapCocycles₁_adZeroInclusion_adZeroCocycle (σ : DualNumberLift ρ) (hσ : σ.HasConstDet) :
    mapCocycles₁ (MonoidHom.id G) (adZeroInclusion ρ) (σ.adZeroCocycle hσ) =
      (cocycleEquiv ρ).symm σ :=
  cocycles₁_ext fun _ ↦ rfl

end DualNumberLift

/-- The first-order deformations of {lean}`ρ`: lifts of {lean}`ρ` to the dual numbers up to
conjugation by matrices congruent to the identity modulo $`\varepsilon`. -/
abbrev DualNumberDeformation (ρ : G →* GL n A) : Type u :=
  MulAction.orbitRel.Quotient (glDualNumberKernel n A) (DualNumberLift ρ)

namespace DualNumberDeformation

open DualNumberLift

variable (ρ : G →* GL n A)

/-- The class in $`H^1(G, ad \rho)` of a first-order deformation. -/
private noncomputable def toH1 : DualNumberDeformation ρ → H1 (Rep.of (adRepresentation ρ)) :=
  Quotient.lift (fun σ ↦ H1π _ ((cocycleEquiv ρ).symm σ)) fun σ τ h ↦
    (H1π_eq_iff _ _).2 ((orbitRel_iff σ τ).1 h)

private theorem toH1_bijective : Function.Bijective (toH1 ρ) := by
  refine ⟨fun x y h ↦ ?_, fun c ↦ ?_⟩
  · induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((orbitRel_iff _ _).2 ((H1π_eq_iff _ _).1 h))
  · induction c using H1_induction_on with
    | h X => exact ⟨Quotient.mk'' (cocycleEquiv ρ X),
        congr_arg (H1π _) ((cocycleEquiv ρ).symm_apply_apply X)⟩

/-- *First-order deformations and $`H^1`.* The first-order deformations of {lean}`ρ : G →* GL n A`
are in bijection with $`H^1(G, ad \rho)`, the class of $`g \mapsto (1 + \varepsilon X(g)) \rho(g)`
going to the class of $`X`. -/
noncomputable def equivH1 : DualNumberDeformation ρ ≃ H1 (Rep.of (adRepresentation ρ)) :=
  Equiv.ofBijective _ (toH1_bijective ρ)

@[simp]
theorem equivH1_mk (σ : DualNumberLift ρ) :
    equivH1 ρ (Quotient.mk'' σ) = H1π _ ((cocycleEquiv ρ).symm σ) :=
  (rfl)

@[simp]
theorem equivH1_symm_H1π (X : cocycles₁ (Rep.of (adRepresentation ρ))) :
    (equivH1 ρ).symm (H1π _ X) = Quotient.mk'' (ofCocycle ρ X) :=
  (equivH1 ρ).symm_apply_eq.2 (by rw [equivH1_mk, ← cocycleEquiv_apply, Equiv.symm_apply_apply])

variable {ρ} in
/-- The restriction of first-order deformations along a group homomorphism {lean}`f : G' →* G`. -/
def restrict (f : G' →* G) : DualNumberDeformation ρ → DualNumberDeformation (ρ.comp f) :=
  Quotient.map' (DualNumberLift.restrict f) fun _ _ ⟨β, h⟩ ↦
    ⟨β, by rw [← h]; exact (DualNumberLift.restrict_smul f β _).symm⟩

variable {ρ} in
@[simp]
theorem restrict_mk (f : G' →* G) (σ : DualNumberLift ρ) :
    restrict f (Quotient.mk'' σ) = Quotient.mk'' (DualNumberLift.restrict f σ) :=
  (rfl)

/-- The bijection with $`H^1` is natural in the group: restriction of deformations along
{lean}`f : G' →* G` corresponds to the map $`H^1(G, ad \rho) \to H^1(G', ad (\rho \circ f))` induced
by {lean}`f`. -/
theorem equivH1_restrict (f : G' →* G) (x : DualNumberDeformation ρ) :
    equivH1 (ρ.comp f) (DualNumberDeformation.restrict f x) =
      map f (adRepresentationResHom ρ f) 1 (equivH1 ρ x) := by
  induction x using Quotient.inductionOn
  rw [← Quotient.mk''_eq_mk, restrict_mk, equivH1_mk, equivH1_mk, H1π_comp_map_apply]
  exact congr_arg (H1π _) (cocycles₁_ext fun g ↦ by
    rw [coe_mapCocycles₁]
    simpa using (adRepresentationResHom_hom_apply ρ f _).symm)

/-! ### Constant determinant and $`H^1(G, ad^0 \rho)` -/

/-- The constant deformation corresponds to the zero class in $`H^1(G, ad \rho)`. -/
theorem equivH1_mk_const : equivH1 ρ (Quotient.mk'' (const ρ)) = 0 := by
  rw [equivH1_mk, cocycleEquiv_symm_const, map_zero]

variable {ρ} in
/-- A first-order deformation has _constant determinant_ when the lifts representing it do;
conjugation by the kernel of the reduction does not change determinants. -/
def HasConstDet (x : DualNumberDeformation ρ) : Prop :=
  Quotient.liftOn' x DualNumberLift.HasConstDet fun _ _ ⟨β, h⟩ ↦ propext <| by
    rw [← h, DualNumberLift.hasConstDet_smul]

variable {ρ} in
@[simp]
theorem hasConstDet_mk (σ : DualNumberLift ρ) :
    HasConstDet (Quotient.mk'' σ : DualNumberDeformation ρ) ↔ σ.HasConstDet :=
  Iff.rfl

theorem hasConstDet_mk_const : HasConstDet (Quotient.mk'' (const ρ) : DualNumberDeformation ρ) :=
  hasConstDet_const

variable {ρ} in
theorem HasConstDet.restrict {x : DualNumberDeformation ρ} (hx : x.HasConstDet) (f : G' →* G) :
    (DualNumberDeformation.restrict f x).HasConstDet := by
  induction x using Quotient.inductionOn with | h σ => ?_
  rw [← Quotient.mk''_eq_mk, restrict_mk, hasConstDet_mk]
  exact DualNumberLift.HasConstDet.restrict hx f

/-- A first-order deformation has constant determinant exactly when its class in $`H^1(G, ad \rho)`
comes from $`H^1(G, ad^0 \rho)`. -/
theorem hasConstDet_iff_equivH1_mem_range (x : DualNumberDeformation ρ) :
    x.HasConstDet ↔ equivH1 ρ x ∈ LinearMap.range
      (groupCohomology.map (A := Rep.of (adZeroRepresentation ρ)) (MonoidHom.id G)
        (adZeroInclusion ρ) 1).hom := by
  induction x using Quotient.inductionOn with | h σ => ?_
  rw [← Quotient.mk''_eq_mk, hasConstDet_mk, equivH1_mk]
  refine ⟨fun hσ ↦ ⟨H1π _ (σ.adZeroCocycle hσ), ?_⟩, ?_⟩
  · rw [H1π_comp_map_apply, mapCocycles₁_adZeroInclusion_adZeroCocycle]
  · rintro ⟨c, hc⟩
    induction c using H1_induction_on with | h X => ?_
    rw [H1π_comp_map_apply] at hc
    refine (DualNumberLift.hasConstDet_iff_exists_trace_eq_zero σ).2 ⟨_, fun g ↦ ?_, hc⟩
    rw [groupCohomology.mapCocycles₁_apply, adZeroInclusion_hom_apply]
    exact LinearMap.mem_ker.1 (X (MonoidHom.id G g)).property

/-- *Constant-determinant first-order deformations and $`H^1(G, ad^0 \rho)`.* When the rank is a
unit in {lean}`A`, the first-order deformations of {lean}`ρ` with constant determinant are in
bijection with $`H^1(G, ad^0 \rho)`; the class of $`g \mapsto (1 + \varepsilon X(g)) \rho(g)`
corresponds to the class of the trace-zero cocycle $`X`. -/
noncomputable def constDetEquivH1 (hn : Nonempty n → IsUnit (Fintype.card n : A)) :
    {x : DualNumberDeformation ρ // x.HasConstDet} ≃ H1 (Rep.of (adZeroRepresentation ρ)) :=
  ((equivH1 ρ).subtypeEquiv fun x ↦
      (hasConstDet_iff_equivH1_mem_range ρ x).trans LinearMap.mem_range).trans
    (Equiv.ofInjective _ (map_adZeroInclusion_injective ρ hn)).symm

/-- The bijection {name}`constDetEquivH1` is compatible with {name}`equivH1` through the map
$`H^1(G, ad^0 \rho) \to H^1(G, ad \rho)`. -/
@[simp]
theorem map_adZeroInclusion_constDetEquivH1 (hn : Nonempty n → IsUnit (Fintype.card n : A))
    (x : {x : DualNumberDeformation ρ // x.HasConstDet}) :
    groupCohomology.map (MonoidHom.id G) (adZeroInclusion ρ) 1 (constDetEquivH1 ρ hn x) =
      equivH1 ρ x :=
  Equiv.apply_ofInjective_symm (map_adZeroInclusion_injective ρ hn) _

variable {ρ} in
@[simp]
theorem constDetEquivH1_mk (hn : Nonempty n → IsUnit (Fintype.card n : A))
    (σ : DualNumberLift ρ) (hσ : σ.HasConstDet) :
    constDetEquivH1 ρ hn ⟨Quotient.mk'' σ, (hasConstDet_mk σ).2 hσ⟩ =
      H1π _ (σ.adZeroCocycle hσ) := by
  apply map_adZeroInclusion_injective ρ hn
  rw [map_adZeroInclusion_constDetEquivH1, H1π_comp_map_apply, equivH1_mk,
    mapCocycles₁_adZeroInclusion_adZeroCocycle]

/-- The constant deformation corresponds to the zero class in $`H^1(G, ad^0 \rho)`. -/
@[simp]
theorem constDetEquivH1_mk_const (hn : Nonempty n → IsUnit (Fintype.card n : A)) :
    constDetEquivH1 ρ hn ⟨Quotient.mk'' (const ρ), hasConstDet_mk_const ρ⟩ = 0 :=
  map_adZeroInclusion_injective ρ hn <| by
    rw [map_adZeroInclusion_constDetEquivH1, map_zero, equivH1_mk_const]

/-- A constant-determinant deformation has zero class in $`H^1(G, ad^0 \rho)` exactly when it is the
constant deformation. -/
theorem constDetEquivH1_eq_zero_iff (hn : Nonempty n → IsUnit (Fintype.card n : A))
    (x : {x : DualNumberDeformation ρ // x.HasConstDet}) :
    constDetEquivH1 ρ hn x = 0 ↔ (x : DualNumberDeformation ρ) = Quotient.mk'' (const ρ) := by
  rw [← constDetEquivH1_mk_const ρ hn, (constDetEquivH1 ρ hn).injective.eq_iff, Subtype.ext_iff]

/-- The inverse of {name}`constDetEquivH1` sends the class of a trace-zero cocycle {lean}`X` to the
class of the lift $`g \mapsto (1 + \varepsilon X(g)) \rho(g)`. -/
theorem coe_constDetEquivH1_symm_H1π (hn : Nonempty n → IsUnit (Fintype.card n : A))
    (X : cocycles₁ (Rep.of (adZeroRepresentation ρ))) :
    ((constDetEquivH1 ρ hn).symm (H1π _ X) : DualNumberDeformation ρ) =
      Quotient.mk'' (ofCocycle ρ (mapCocycles₁ (MonoidHom.id G) (adZeroInclusion ρ) X)) := by
  rw [← equivH1_symm_H1π, Equiv.eq_symm_apply, ← map_adZeroInclusion_constDetEquivH1 ρ hn,
    Equiv.apply_symm_apply, H1π_comp_map_apply]

/-- The bijection {name}`constDetEquivH1` is natural in the group: restriction of
constant-determinant deformations along {lean}`f : G' →* G` corresponds to the map
$`H^1(G, ad^0 \rho) \to H^1(G', ad^0 (\rho \circ f))` induced by {lean}`f`. -/
theorem constDetEquivH1_restrict (hn : Nonempty n → IsUnit (Fintype.card n : A)) (f : G' →* G)
    (x : {x : DualNumberDeformation ρ // x.HasConstDet}) :
    constDetEquivH1 (ρ.comp f) hn ⟨DualNumberDeformation.restrict f x, x.property.restrict f⟩ =
      groupCohomology.map f (adZeroRepresentationResHom ρ f) 1 (constDetEquivH1 ρ hn x) := by
  apply map_adZeroInclusion_injective (ρ.comp f) hn
  rw [map_adZeroInclusion_constDetEquivH1, equivH1_restrict,
    ← map_adZeroInclusion_constDetEquivH1 ρ hn x, map_adRepresentationResHom_map_adZeroInclusion]

end DualNumberDeformation

/-! ### Restriction to a normal subgroup -/

section Normal

open TauCeti.groupCohomology

variable {ρ : G →* GL n A} (N : Subgroup G) [N.Normal]

/-- *Constant-determinant lifts restricted to a normal subgroup* (Landesman–Litt, Lemma 3.1.2). Let
{lean}`N` be a normal subgroup of {lean}`G` such that $`H^1(N, ad^0 \rho)` has no nonzero invariants
under $`G / N`. Then the restriction to {lean}`N` of a lift of {lean}`ρ` with constant determinant
is the conjugate of the constant lift by $`1 + \varepsilon Y` for a trace-zero matrix $`Y`. -/
theorem DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const
    (hN : (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation ρ)) 1).invariants = ⊥)
    {σ : DualNumberLift ρ} (hσ : σ.HasConstDet) :
    ∃ Y : Matrix n n A, trace Y = 0 ∧
      σ.restrict N.subtype =
        (⟨firstOrderMatrix 1 Y, firstOrderMatrix_one_mem_glDualNumberKernel Y⟩ :
          glDualNumberKernel n A) • const (ρ.comp N.subtype) := by
  -- The class of `σ` in `H¹(G, ad⁰ ρ)` restricts to a `G ⧸ N`-invariant class on `N`, so to `0`.
  have hres : groupCohomology.map N.subtype (𝟙 _) 1 (H1π _ (σ.adZeroCocycle hσ)) = 0 := by
    have hmem : groupCohomology.map N.subtype (𝟙 _) 1 (H1π _ (σ.adZeroCocycle hσ)) ∈
        (conjNormalRepresentation N (Rep.of (adZeroRepresentation ρ)) 1).invariants := fun g ↦ by
      rw [conjNormalRepresentation_apply, ← ConcreteCategory.comp_apply,
        map_subtype_comp_conjNormalMap]
    rw [invariants_quotientConjNormalRepresentation] at hN
    rwa [hN, Submodule.mem_bot] at hmem
  rw [H1π_comp_map_apply, H1π_eq_zero_iff] at hres
  obtain ⟨Y, hY⟩ := hres
  refine ⟨-(Y : Matrix n n A), ?_, (cocycleEquiv _).symm.injective (cocycles₁_ext fun m ↦ ?_)⟩
  · rw [trace_neg, neg_eq_zero]
    exact LinearMap.mem_ker.1 Y.property
  have hm : adRepresentation ρ m (Y : Matrix n n A) - Y = σ.cocycleFun m := by
    have := congr_arg Subtype.val (congr_fun hY m)
    rw [d₀₁_hom_apply, groupCohomology.mapCocycles₁_apply] at this
    simpa using this
  rw [cocycleEquiv_symm_apply, cocycleEquiv_symm_apply, cocycleFun_firstOrderMatrix_smul,
    Pi.sub_apply, d₀₁_hom_apply]
  simp [← hm, neg_add_eq_sub]

/-- *Constant-determinant deformations restricted to a normal subgroup* (Landesman–Litt, Lemma
3.1.2). Let {lean}`N` be a normal subgroup of {lean}`G` such that $`H^1(N, ad^0 \rho)` has no
nonzero invariants under $`G / N`. Then every first-order deformation of {lean}`ρ` with constant
determinant restricts on {lean}`N` to the constant deformation. -/
theorem DualNumberDeformation.restrict_subtype_eq_mk_const
    (hN : (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation ρ)) 1).invariants = ⊥)
    {x : DualNumberDeformation ρ} (hx : x.HasConstDet) :
    DualNumberDeformation.restrict N.subtype x =
      Quotient.mk'' (DualNumberLift.const (ρ.comp N.subtype)) := by
  induction x using Quotient.inductionOn with | h σ => ?_
  rw [← Quotient.mk''_eq_mk] at hx ⊢
  obtain ⟨Y, -, hY⟩ := DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const N hN
    ((DualNumberDeformation.hasConstDet_mk σ).1 hx)
  rw [DualNumberDeformation.restrict_mk, hY]
  exact Quotient.sound (MulAction.mem_orbit _ _)

end Normal

end TauCeti
