/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent
public import TauCeti.Analysis.Normed.Algebra.Unitization.Continuity
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitization
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_1` of a nonunital algebra through the unitization

For a nonunital normed algebra $`A` over a nontrivially normed field $`\mathbb{k}`, the scalar part
$`A^+ = \operatorname{Unitization}(\mathbb{k}, A) \to \mathbb{k}` induces a homomorphism
$`\pi_0\operatorname{GL}_{\infty}(A^+) \to \pi_0\operatorname{GL}_{\infty}(\mathbb{k})` of stable
component groups ({name}`TauCeti.StableComponentGroup`). Its kernel is $`K_1(A)`
({forward}`TauCeti.UnitizationKOne`), the analogue for $`K_1` of
{name (scope := "TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic")}`TauCeti.UnitizationKZero`.

$`K_1(A)` is classically described by stable homotopy classes of invertible matrices over $`A^+`
whose scalar part is the identity, that is of elements of {name}`TauCeti.unitizationGLFstOne`. This
file proves this invertible-matrix description for the kernel:

* every class of the kernel is the class of an invertible matrix with scalar part $`1`
  ({forward}`TauCeti.UnitizationKOne.exists_mk_eq`);
* two invertible matrices with scalar part $`1` have the same class exactly when, after a common
  stabilization, they differ by an element of the identity component of the group of invertible
  matrices with scalar part $`1` ({forward}`TauCeti.UnitizationKOne.mk_eq_mk_iff`), so homotopies
  can be chosen with the same scalar condition.

The corresponding description by unitaries of $`A^+` is in
{module -checked}`TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unitary`.

Both rest on the retraction $`g \mapsto g \cdot s(g)^{-1}` of $`\operatorname{GL}_n(A^+)` onto the
matrices with scalar part $`1` ({name}`TauCeti.unitizationGLRetract`), where $`s(g)` is the scalar
part of $`g` viewed in $`\operatorname{GL}_n(A^+)`. It is continuous
({forward}`TauCeti.continuous_unitizationGLRetract`), fixes those matrices, and so maps the identity
component of $`\operatorname{GL}_n(A^+)` to a connected set containing $`1`
({forward}`TauCeti.mem_connectedComponentIn_unitizationGLFstOne`).

When $`K_1(\mathbb{k}) = 0`, as for $`\mathbb{k} = \mathbb{C}` since every
$`\operatorname{GL}_n(\mathbb{C})` is connected, the kernel condition is vacuous: $`K_1(A)` is all
of $`\pi_0\operatorname{GL}_{\infty}(A^+)` ({forward}`TauCeti.UnitizationKOne.eq_top`,
{forward}`TauCeti.UnitizationKOne.equivStableComponentGroup`). For C⋆-algebras $`K_1(A)` is
functorial for star homomorphisms through {name}`Unitization.starMap`
({forward}`TauCeti.UnitizationKOne.map`, {forward (full := TauCeti.UnitizationKOne.map_id)}`map_id`,
{forward (full := TauCeti.UnitizationKOne.map_comp)}`map_comp`). This functoriality is homotopy
invariant: a point-norm continuous path $`t \mapsto \varphi_t` of star homomorphisms $`A \to B`,
$`t \in [0, 1]`, induces the same map $`K_1(A) \to K_1(B)` at both ends
({forward}`TauCeti.UnitizationKOne.map_eq_of_continuous`), since for an invertible matrix $`u` over
$`A^+` the invertible matrices obtained by applying $`\varphi_t^+` to the entries form a path in
$`\operatorname{GL}_n(B^+)`. The zero star homomorphism induces the trivial map
({forward}`TauCeti.UnitizationKOne.map_zero_eq_one`), since its unitization sends every invertible
matrix to its scalar part, whose class comes from $`\pi_0\operatorname{GL}_{\infty}(\mathbb{C})`,
which is trivial.

## Main definitions

* {forward}`TauCeti.UnitizationKOne`:
  $`K_1(A) = \ker(\pi_0\operatorname{GL}_{\infty}(A^+) \to \pi_0\operatorname{GL}_{\infty}(\mathbb{k}))`.
* {forward}`TauCeti.UnitizationKOne.map`: functoriality for star homomorphisms of C⋆-algebras.

## Main results

* {forward}`TauCeti.continuous_unitizationGLFst`, {forward}`TauCeti.continuous_unitizationGLInl`,
  {forward}`TauCeti.continuous_unitizationGLRetract`: continuity of the scalar part, of the
  inclusion of scalar matrices and of the retraction onto {name}`TauCeti.unitizationGLFstOne`.
* {forward}`TauCeti.UnitizationKOne.mk_unitizationGLRetract`: the retraction onto the matrices with
  scalar part $`1` preserves classes of $`K_1(A)`.
* {forward}`TauCeti.UnitizationKOne.exists_mk_eq`, {forward}`TauCeti.UnitizationKOne.mk_eq_mk_iff`:
  representatives of $`K_1(A)` with scalar part $`1`, and homotopies within the scalar condition.
* {forward}`TauCeti.UnitizationKOne.map_id`, {forward}`TauCeti.UnitizationKOne.map_comp`:
  functoriality.
* {forward}`TauCeti.UnitizationKOne.map_eq_of_continuous`: homotopy invariance of $`K_1`.
* {forward}`TauCeti.UnitizationKOne.map_zero_eq_one`: the zero star homomorphism induces the trivial
  map.
* {forward}`TauCeti.UnitizationKOne.eq_top`,
  {forward}`TauCeti.UnitizationKOne.equivStableComponentGroup`: $`K_1(A) \cong K_1(A^+)` when
  $`K_1(\mathbb{k}) = 0`, for instance for $`\mathbb{k} = \mathbb{C}`.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5 and Corollary 8.3.7.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

section General

variable (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- The scalar part (a monoid homomorphism from $`\operatorname{GL}_n(A^+)` to
$`\operatorname{GL}_n(\mathbb{k})`) is continuous. -/
theorem continuous_unitizationGLFst (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (unitizationGLFst 𝕜 A n) := by
  rw [unitizationGLFst_def]
  exact Units.continuous_map (continuous_id.matrix_map Unitization.continuous_fst)

/-- The inclusion (a monoid homomorphism from $`\operatorname{GL}_n(\mathbb{k})` to
$`\operatorname{GL}_n(A^+)`) of invertible scalar matrices is continuous. -/
theorem continuous_unitizationGLInl (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (unitizationGLInl 𝕜 A n) := by
  rw [unitizationGLInl_def]
  exact Units.continuous_map (continuous_id.matrix_map Unitization.continuous_inl)

variable [RegularNormedAlgebra 𝕜 A]

/-- The retraction of $`\operatorname{GL}_n(A^+)` onto {name}`unitizationGLFstOne` is continuous. -/
theorem continuous_unitizationGLRetract (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (unitizationGLRetract 𝕜 A n) :=
  (continuous_id.mul ((continuous_unitizationGLInl 𝕜 A n).comp
    (continuous_unitizationGLFst 𝕜 A n)).inv).congr fun g ↦ (unitizationGLRetract_def g).symm

variable {𝕜 A} in
/-- An invertible matrix with identity scalar part in the identity component of
$`\operatorname{GL}_n(A^+)` lies in the identity component of the group {name}`unitizationGLFstOne`
of invertible matrices with identity scalar part. -/
theorem mem_connectedComponentIn_unitizationGLFstOne {n : Type*} [Fintype n] [DecidableEq n]
    {g : GL n (Unitization 𝕜 A)} (hg : g ∈ unitizationGLFstOne 𝕜 A n)
    (hg₀ : g ∈ connectedComponent 1) :
    g ∈ connectedComponentIn (unitizationGLFstOne 𝕜 A n : Set _) 1 := by
  have hconn : IsPreconnected (unitizationGLRetract 𝕜 A n '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image _
      (continuous_unitizationGLRetract 𝕜 A n).continuousOn
  have h1 : (1 : GL n (Unitization 𝕜 A)) ∈ unitizationGLRetract 𝕜 A n '' connectedComponent 1 :=
    ⟨1, mem_connectedComponent, unitizationGLRetract_of_mem (one_mem _)⟩
  refine hconn.subset_connectedComponentIn h1 ?_ ⟨g, hg₀, unitizationGLRetract_of_mem hg⟩
  rintro _ ⟨u, -, rfl⟩
  exact unitizationGLRetract_mem_unitizationGLFstOne u

/-- *$`K_1` of a nonunital algebra*: the kernel of the homomorphism
$`\pi_0\operatorname{GL}_{\infty}(A^+) \to \pi_0\operatorname{GL}_{\infty}(\mathbb{k})` of stable
component groups induced by the scalar part of the unitization $`A^+ =` {lean}`Unitization 𝕜 A`. -/
def UnitizationKOne : Subgroup (StableComponentGroup (Unitization 𝕜 A)) :=
  (StableComponentGroup.map (Unitization.fstHom 𝕜 A : Unitization 𝕜 A →+* 𝕜)
    (Unitization.continuous_fstHom 𝕜 A)).ker

namespace UnitizationKOne

variable {𝕜 A}

/-- Membership in $`K_1(A)`: the class maps to $`1` in
$`\pi_0\operatorname{GL}_{\infty}(\mathbb{k})`. -/
theorem mem_iff {x : StableComponentGroup (Unitization 𝕜 A)} :
    x ∈ UnitizationKOne 𝕜 A ↔
      StableComponentGroup.map (Unitization.fstHom 𝕜 A : Unitization 𝕜 A →+* 𝕜)
        (Unitization.continuous_fstHom 𝕜 A) x = 1 :=
  MonoidHom.mem_ker

/-- The class in $`\pi_0\operatorname{GL}_{\infty}(\mathbb{k})` of the scalar part of an invertible
matrix is the image of its class. -/
theorem map_mk (n : ℕ) (u : GL (Fin n) (Unitization 𝕜 A)) :
    StableComponentGroup.map (Unitization.fstHom 𝕜 A : Unitization 𝕜 A →+* 𝕜)
        (Unitization.continuous_fstHom 𝕜 A) (StableComponentGroup.mk _ n u) =
      StableComponentGroup.mk 𝕜 n (unitizationGLFst 𝕜 A (Fin n) u) := by
  rw [unitizationGLFst_def]
  exact StableComponentGroup.map_mk ..

/-- The class in $`\pi_0\operatorname{GL}_{\infty}(A^+)` of an included scalar matrix is the image
of its class. -/
theorem map_inlRingHom_mk (n : ℕ) (g : GL (Fin n) 𝕜) :
    StableComponentGroup.map (Unitization.inlRingHom 𝕜 A) Unitization.continuous_inl
        (StableComponentGroup.mk 𝕜 n g) =
      StableComponentGroup.mk _ n (unitizationGLInl 𝕜 A (Fin n) g) := by
  rw [unitizationGLInl_def]
  exact StableComponentGroup.map_mk ..

/-- The class of an invertible matrix with scalar part $`1` lies in $`K_1(A)`. -/
theorem mk_mem {n : ℕ} {u : GL (Fin n) (Unitization 𝕜 A)}
    (hu : u ∈ unitizationGLFstOne 𝕜 A (Fin n)) :
    StableComponentGroup.mk _ n u ∈ UnitizationKOne 𝕜 A := by
  rw [mem_iff, map_mk, mem_unitizationGLFstOne_iff_unitizationGLFst.1 hu, map_one]

/-- The retraction $`g \mapsto g \cdot s(g)^{-1}` onto the matrices with scalar part $`1` does not
change the class of an invertible matrix whose class lies in $`K_1(A)`. -/
theorem mk_unitizationGLRetract {n : ℕ} {g : GL (Fin n) (Unitization 𝕜 A)}
    (hg : StableComponentGroup.mk _ n g ∈ UnitizationKOne 𝕜 A) :
    StableComponentGroup.mk _ n (unitizationGLRetract 𝕜 A (Fin n) g) =
      StableComponentGroup.mk _ n g := by
  have h₁ : StableComponentGroup.mk 𝕜 n (unitizationGLFst 𝕜 A (Fin n) g) = 1 := by
    rw [← map_mk]
    exact mem_iff.1 hg
  have h₂ : StableComponentGroup.mk _ n
      (unitizationGLInl 𝕜 A (Fin n) (unitizationGLFst 𝕜 A (Fin n) g)) = 1 := by
    rw [← map_inlRingHom_mk, h₁, map_one]
  rw [unitizationGLRetract_def, map_mul, map_inv, h₂, inv_one, mul_one]

/-- *Representatives of $`K_1(A)`.* Every class of $`K_1(A)` is the class of an invertible matrix
over $`A^+` whose scalar part is the identity. -/
theorem exists_mk_eq {x : StableComponentGroup (Unitization 𝕜 A)}
    (hx : x ∈ UnitizationKOne 𝕜 A) :
    ∃ n, ∃ u ∈ unitizationGLFstOne 𝕜 A (Fin n), StableComponentGroup.mk _ n u = x := by
  obtain ⟨n, g, rfl⟩ := StableComponentGroup.exists_mk x
  exact ⟨n, unitizationGLRetract 𝕜 A (Fin n) g, unitizationGLRetract_mem_unitizationGLFstOne g,
    mk_unitizationGLRetract hx⟩

/-- *Homotopies within the scalar condition.* Two invertible matrices over $`A^+` with scalar
part $`1` have the same class exactly when, after a common stabilization, they differ by an
element of the identity component of the group of invertible matrices with scalar part $`1`. -/
theorem mk_eq_mk_iff {n : ℕ} {u v : GL (Fin n) (Unitization 𝕜 A)}
    (hu : u ∈ unitizationGLFstOne 𝕜 A (Fin n)) (hv : v ∈ unitizationGLFstOne 𝕜 A (Fin n)) :
    StableComponentGroup.mk _ n u = StableComponentGroup.mk _ n v ↔
      ∃ k, ∃ h : n ≤ k, stabilizeGL _ h (u⁻¹ * v) ∈
        connectedComponentIn (unitizationGLFstOne 𝕜 A (Fin k) : Set _) 1 := by
  rw [StableComponentGroup.mk_eq_mk_iff]
  refine exists_congr fun k ↦ exists_congr fun h ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact mem_connectedComponentIn_unitizationGLFstOne
      (stabilizeGL_mem_unitizationGLFstOne h (mul_mem (inv_mem hu) hv)) hc
  · rw [Subgroup.mem_connectedComponentOfOne_iff, ← connectedComponentIn_univ]
    exact connectedComponentIn_mono _ (Set.subset_univ _) hc

/-- *$`K_1(A) = K_1(A^+)` when $`K_1(\mathbb{k}) = 0`*, for instance for $`\mathbb{k} = \mathbb{C}`:
the kernel condition is vacuous. -/
theorem eq_top [Subsingleton (StableComponentGroup 𝕜)] : UnitizationKOne 𝕜 A = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_iff.2 (Subsingleton.elim _ _)

/-- The isomorphism $`K_1(A) \simeq_{*} \pi_0\operatorname{GL}_{\infty}(A^+)` when
$`K_1(\mathbb{k}) = 0`, for instance for $`\mathbb{k} = \mathbb{C}`. -/
def equivStableComponentGroup [Subsingleton (StableComponentGroup 𝕜)] :
    UnitizationKOne 𝕜 A ≃* StableComponentGroup (Unitization 𝕜 A) :=
  (MulEquiv.subgroupCongr eq_top).trans Subgroup.topEquiv

/-- The isomorphism $`K_1(A) \simeq_{*} \pi_0\operatorname{GL}_{\infty}(A^+)` is the inclusion. -/
@[simp]
theorem equivStableComponentGroup_apply [Subsingleton (StableComponentGroup 𝕜)]
    (x : UnitizationKOne 𝕜 A) : equivStableComponentGroup x = x :=
  (rfl)

/-- The inverse of the isomorphism $`K_1(A) \simeq_{*} \pi_0\operatorname{GL}_{\infty}(A^+)` does
not change the class. -/
@[simp]
theorem coe_equivStableComponentGroup_symm_apply [Subsingleton (StableComponentGroup 𝕜)]
    (x : StableComponentGroup (Unitization 𝕜 A)) :
    ((equivStableComponentGroup.symm x : UnitizationKOne 𝕜 A) :
      StableComponentGroup (Unitization 𝕜 A)) = x :=
  (rfl)

end UnitizationKOne

end General

/-! ## C⋆-algebras -/

namespace UnitizationKOne

open scoped CStarAlgebra

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The unitization of a star homomorphism of C⋆-algebras is continuous, stated for the bundled ring
homomorphism so that it matches the continuity argument of {name}`TauCeti.StableComponentGroup.map`.
-/
theorem _root_.Unitization.continuous_starMap (φ : A →⋆ₙₐ[ℂ] B) :
    Continuous (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B) :=
  map_continuous (Unitization.starMap φ)

/-- For a point-norm continuous family $`x \mapsto \varphi_x` of star homomorphisms, applying
$`\varphi_x^+` to the entries of an invertible matrix over $`A^+` gives a continuous family in
$`\operatorname{GL}_n(B^+)`. -/
theorem _root_.Unitization.continuous_units_map_starMap {X : Type*} [TopologicalSpace X]
    {φ : X → A →⋆ₙₐ[ℂ] B} (hφ : ∀ a, Continuous fun x ↦ φ x a) {n : Type*} [Fintype n]
    [DecidableEq n] (u : GL n (Unitization ℂ A)) :
    Continuous fun x ↦ Units.map ((Unitization.starMap (φ x) :
      Unitization ℂ A →+* Unitization ℂ B).mapMatrix (m := n)).toMonoidHom u := by
  have hentry (v : Matrix n n (Unitization ℂ A)) :
      Continuous fun x ↦ (v.map (Unitization.starMap (φ x)) : Matrix n n (Unitization ℂ B)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Unitization.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [Matrix.map_apply, Unitization.fst_starMap]
      exact continuous_const
    · simp only [Matrix.map_apply, Unitization.snd_starMap]
      exact hφ _
  refine Units.continuous_iff.2 ⟨hentry (u : Matrix n n (Unitization ℂ A)), ?_⟩
  simp only [← map_inv]
  exact hentry ((u⁻¹ : GL n (Unitization ℂ A)) : Matrix n n (Unitization ℂ A))

/-- The map of stable component groups induced by the unitization of a star homomorphism of
C⋆-algebras sends $`K_1(A)` into $`K_1(B)`, since it preserves the scalar part. -/
theorem map_starMap_mem (φ : A →⋆ₙₐ[ℂ] B) {x : StableComponentGroup (Unitization ℂ A)}
    (hx : x ∈ UnitizationKOne ℂ A) :
    StableComponentGroup.map (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B)
      (Unitization.continuous_starMap φ) x ∈ UnitizationKOne ℂ B := by
  have h : (Unitization.fstHom ℂ B : Unitization ℂ B →+* ℂ).comp
      (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B) =
        (Unitization.fstHom ℂ A : Unitization ℂ A →+* ℂ) :=
    RingHom.ext fun x ↦ by simp
  rw [mem_iff, StableComponentGroup.map_map]
  simp_rw [h]
  exact mem_iff.1 hx

/-- *Functoriality of $`K_1`* for star homomorphisms of C⋆-algebras, through the unitization. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : UnitizationKOne ℂ A →* UnitizationKOne ℂ B :=
  ((StableComponentGroup.map (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B)
    (Unitization.continuous_starMap φ)).comp (UnitizationKOne ℂ A).subtype).codRestrict
    (UnitizationKOne ℂ B) fun x ↦ map_starMap_mem φ x.property

/-- The underlying class of the image of a class under {lean}`map φ`. -/
@[simp]
theorem coe_map (φ : A →⋆ₙₐ[ℂ] B) (x : UnitizationKOne ℂ A) :
    (map φ x : StableComponentGroup (Unitization ℂ B)) =
      StableComponentGroup.map (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B)
        (Unitization.continuous_starMap φ) x :=
  (rfl)

/-- If a class of $`K_1(A)` is represented by an invertible matrix {lean}`u` over $`A^+`, then its
image under {lean}`map φ` is represented by the matrix obtained by applying $`\varphi^+` to the
entries of {lean}`u`. -/
theorem coe_map_of_mk_eq (φ : A →⋆ₙₐ[ℂ] B) {x : UnitizationKOne ℂ A} {n : ℕ}
    {u : GL (Fin n) (Unitization ℂ A)} (hx : StableComponentGroup.mk _ n u = x) :
    (map φ x : StableComponentGroup (Unitization ℂ B)) =
      StableComponentGroup.mk _ n (Units.map ((Unitization.starMap φ :
        Unitization ℂ A →+* Unitization ℂ B).mapMatrix (m := Fin n)).toMonoidHom u) := by
  rw [coe_map, ← hx, StableComponentGroup.map_mk]

/-- The identity star homomorphism induces the identity on $`K_1`. -/
@[simp]
theorem map_id : map (NonUnitalStarAlgHom.id ℂ A) = MonoidHom.id (UnitizationKOne ℂ A) := by
  ext x
  have h : (Unitization.starMap (NonUnitalStarAlgHom.id ℂ A) :
      Unitization ℂ A →+* Unitization ℂ A) = RingHom.id _ :=
    RingHom.ext fun x ↦ by simp [Unitization.starMap_id]
  simp_rw [coe_map, h, StableComponentGroup.map_id]
  simp

/-- $`K_1` is functorial for star homomorphisms of C⋆-algebras. -/
theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x
  rw [coe_map, MonoidHom.comp_apply, coe_map, coe_map, StableComponentGroup.map_map]
  have h : (Unitization.starMap (ψ.comp φ) : Unitization ℂ A →+* Unitization ℂ C) =
      (Unitization.starMap ψ : Unitization ℂ B →+* Unitization ℂ C).comp
        (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B) :=
    RingHom.ext fun x ↦ by simp [Unitization.starMap_comp]
  simp_rw [h]

/-- *Homotopy invariance of $`K_1`.* A point-norm continuous path $`t \mapsto \varphi_t`,
$`t \in [0, 1]`, of star homomorphisms $`A \to B` induces the same map $`K_1(A) \to K_1(B)` at
$`t = 0` and $`t = 1`. -/
theorem map_eq_of_continuous {φ : unitInterval → A →⋆ₙₐ[ℂ] B}
    (hφ : ∀ a, Continuous fun t ↦ φ t a) : map (φ 0) = map (φ 1) := by
  ext x
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  rw [coe_map, coe_map, ← hu, StableComponentGroup.map_mk, StableComponentGroup.map_mk,
    StableComponentGroup.mk_eq_mk_iff]
  refine ⟨n, le_rfl, ?_⟩
  rw [stabilizeGL_refl, MonoidHom.id_apply]
  have hpath : Joined
      (Units.map ((Unitization.starMap (φ 0) :
        Unitization ℂ A →+* Unitization ℂ B).mapMatrix (m := Fin n)).toMonoidHom u)
      (Units.map ((Unitization.starMap (φ 1) :
        Unitization ℂ A →+* Unitization ℂ B).mapMatrix (m := Fin n)).toMonoidHom u) :=
    ⟨⟨⟨_, Unitization.continuous_units_map_starMap hφ u⟩, rfl, rfl⟩⟩
  exact hpath.inv_mul_mem_connectedComponentOfOne

/-- *Zero maps on $`K_1`.* The zero star homomorphism induces the trivial map on $`K_1`. -/
@[simp]
theorem map_zero_eq_one : map (0 : A →⋆ₙₐ[ℂ] B) = 1 := by
  ext x
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  rw [coe_map, ← hu, StableComponentGroup.map_mk, MonoidHom.one_apply, OneMemClass.coe_one]
  have h : Units.map ((Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B) :
      Unitization ℂ A →+* Unitization ℂ B).mapMatrix (m := Fin n)).toMonoidHom u =
        unitizationGLInl ℂ B (Fin n) (unitizationGLFst ℂ A (Fin n) u) := by
    refine Units.ext (Matrix.ext fun i j ↦ Unitization.ext ?_ ?_) <;> simp
  rw [h, ← map_inlRingHom_mk, Subsingleton.elim (StableComponentGroup.mk ℂ n _) 1, map_one]

end UnitizationKOne

end TauCeti
