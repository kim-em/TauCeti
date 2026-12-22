/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The defects of a map of modules

Let $`A` be an algebra over a commutative ring $`k`. For $`A`-linear maps $`\varphi : M_1 \to M_2`
and $`\psi : M_2 \to M_3`, the *contravariant defect* of $`\psi` at $`X` and the *covariant defect*
of $`\varphi` at $`Y` are the cokernels

* $`\delta^*(X) = \operatorname{coker}(\operatorname{Hom}_A(X, \psi) : \operatorname{Hom}_A(X, M_2) \to \operatorname{Hom}_A(X, M_3))`,
* $`\delta_*(Y) = \operatorname{coker}(\operatorname{Hom}_A(\varphi, Y) : \operatorname{Hom}_A(M_2, Y) \to \operatorname{Hom}_A(M_1, Y))`,

as $`k`-modules. They are functorial in commutative squares and in the test modules $`X` and $`Y`.
For an exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0` they are related by Auslander's defect
formula ({module -checked}`TauCeti.Algebra.Module.AuslanderReiten.Defect.Formula`).

## Main definitions

* {forward}`LinearMap.contravariantDefect` and {forward}`LinearMap.covariantDefect`: the two
  defects.
* {forward}`LinearMap.contravariantDefectMap` and {forward}`LinearMap.covariantDefectMap`: the maps
  of defects induced by a commutative square, functorial in it
  ({forward}`LinearMap.contravariantDefectMap_id`, {forward}`LinearMap.contravariantDefectMap_comp`,
  {forward}`LinearMap.covariantDefectMap_id` and {forward}`LinearMap.covariantDefectMap_comp`).
* {forward}`LinearMap.contravariantDefectComap`: the map of contravariant defects induced by a map
  of test modules.

## References

* M. Auslander, _Functors and morphisms determined by objects_, in: Representation Theory of
  Algebras (Philadelphia, 1976), Marcel Dekker (1978), 1–244.
-/

public section

namespace LinearMap

section Defects

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
  [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]

/-- The *contravariant defect* $`\delta^*(X)` of $`\psi : M_2 \to M_3` at {lean}`X`: the cokernel of
$`\operatorname{Hom}_A(X, \psi) : \operatorname{Hom}_A(X, M_2) \to \operatorname{Hom}_A(X, M_3)`. -/
abbrev contravariantDefect (ψ : M₂ →ₗ[A] M₃) (X : Type*) [AddCommGroup X] [Module A X] :
    Type _ :=
  (X →ₗ[A] M₃) ⧸ range (ψ.compRight k : (X →ₗ[A] M₂) →ₗ[k] (X →ₗ[A] M₃))

/-- The *covariant defect* $`\delta_*(Y)` of $`\varphi : M_1 \to M_2` at {lean}`Y`: the cokernel of
$`\operatorname{Hom}_A(\varphi, Y) : \operatorname{Hom}_A(M_2, Y) \to \operatorname{Hom}_A(M_1, Y)`.
-/
abbrev covariantDefect (φ : M₁ →ₗ[A] M₂) (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y]
    [IsScalarTower k A Y] : Type _ :=
  (M₁ →ₗ[A] Y) ⧸ range (φ.lcomp k Y)

/-- The contravariant defect of a split epimorphism vanishes: every $`g : X \to M_3` factors as
$`\psi \circ (s \circ g)` through a section {lean}`s` of {lean}`ψ`. -/
theorem subsingleton_contravariantDefect_of_comp_eq_id {ψ : M₂ →ₗ[A] M₃} (s : M₃ →ₗ[A] M₂)
    (h : ψ ∘ₗ s = id) (X : Type*) [AddCommGroup X] [Module A X] :
    Subsingleton (contravariantDefect k ψ X) :=
  Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun g _ ↦
    ⟨s ∘ₗ g, by rw [compRight_apply, ← comp_assoc, h, id_comp]⟩

omit [Module k M₁] [IsScalarTower k A M₁] [Module k M₂] [IsScalarTower k A M₂] in
/-- The covariant defect of a split monomorphism vanishes: every $`g : M_1 \to Y` factors as
$`(g \circ r) \circ \varphi` through a retraction {lean}`r` of {lean}`φ`. -/
theorem subsingleton_covariantDefect_of_comp_eq_id {φ : M₁ →ₗ[A] M₂} (r : M₂ →ₗ[A] M₁)
    (h : r ∘ₗ φ = id) (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y]
    [IsScalarTower k A Y] : Subsingleton (covariantDefect k φ Y) :=
  Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun g _ ↦
    ⟨g ∘ₗ r, by rw [lcomp_apply', comp_assoc, h, comp_id]⟩

end Defects

section DefectMaps

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {M₁ M₂ M₃ M₁' M₂' M₃' : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃] [AddCommGroup M₁'] [Module A M₁'] [AddCommGroup M₂']
  [Module A M₂'] [AddCommGroup M₃'] [Module A M₃']

section Contravariant

variable [Module k M₂] [IsScalarTower k A M₂] [Module k M₃] [IsScalarTower k A M₃]
  [Module k M₂'] [IsScalarTower k A M₂'] [Module k M₃'] [IsScalarTower k A M₃']

/-- The map $`\delta^*(X) \to \delta'^*(X)` of contravariant defects induced by a commutative square
$`a_3 \circ \psi = \psi' \circ a_2`: postcomposition with {lean}`a₃`. -/
noncomputable def contravariantDefectMap {ψ : M₂ →ₗ[A] M₃} {ψ' : M₂' →ₗ[A] M₃'}
    {a₂ : M₂ →ₗ[A] M₂'} {a₃ : M₃ →ₗ[A] M₃'} (h : a₃ ∘ₗ ψ = ψ' ∘ₗ a₂)
    (X : Type*) [AddCommGroup X] [Module A X] :
    contravariantDefect k ψ X →ₗ[k] contravariantDefect k ψ' X :=
  Submodule.mapQ _ _ (a₃.compRight k) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨a₂ ∘ₗ g, LinearMap.ext fun x ↦ by simpa using (LinearMap.congr_fun h (g x)).symm⟩)

@[simp]
theorem contravariantDefectMap_mk {ψ : M₂ →ₗ[A] M₃} {ψ' : M₂' →ₗ[A] M₃'}
    {a₂ : M₂ →ₗ[A] M₂'} {a₃ : M₃ →ₗ[A] M₃'} (h : a₃ ∘ₗ ψ = ψ' ∘ₗ a₂)
    {X : Type*} [AddCommGroup X] [Module A X] (g : X →ₗ[A] M₃) :
    contravariantDefectMap k h X (Submodule.Quotient.mk g) = Submodule.Quotient.mk (a₃ ∘ₗ g) := by
  simp [contravariantDefectMap]

@[simp]
theorem contravariantDefectMap_id {ψ : M₂ →ₗ[A] M₃} (h : LinearMap.id ∘ₗ ψ = ψ ∘ₗ LinearMap.id)
    (X : Type*) [AddCommGroup X] [Module A X] :
    contravariantDefectMap k h X = LinearMap.id := by
  ext g
  simp

variable {M₂'' M₃'' : Type*} [AddCommGroup M₂''] [Module A M₂''] [Module k M₂'']
  [IsScalarTower k A M₂''] [AddCommGroup M₃''] [Module A M₃''] [Module k M₃'']
  [IsScalarTower k A M₃''] in
/-- The maps of contravariant defects compose along composed squares. -/
theorem contravariantDefectMap_comp {ψ : M₂ →ₗ[A] M₃} {ψ' : M₂' →ₗ[A] M₃'}
    {ψ'' : M₂'' →ₗ[A] M₃''} {a₂ : M₂ →ₗ[A] M₂'} {a₃ : M₃ →ₗ[A] M₃'} {b₂ : M₂' →ₗ[A] M₂''}
    {b₃ : M₃' →ₗ[A] M₃''} (h : a₃ ∘ₗ ψ = ψ' ∘ₗ a₂) (h' : b₃ ∘ₗ ψ' = ψ'' ∘ₗ b₂)
    (h'' : (b₃ ∘ₗ a₃) ∘ₗ ψ = ψ'' ∘ₗ (b₂ ∘ₗ a₂)) (X : Type*) [AddCommGroup X] [Module A X] :
    contravariantDefectMap k h'' X =
      contravariantDefectMap k h' X ∘ₗ contravariantDefectMap k h X := by
  ext g
  simp [LinearMap.comp_assoc]

end Contravariant

/-- The map $`\delta'_*(Y) \to \delta_*(Y)` of covariant defects induced by a commutative square
$`a_2 \circ \varphi = \varphi' \circ a_1`: precomposition with {lean}`a₁`. -/
noncomputable def covariantDefectMap {φ : M₁ →ₗ[A] M₂} {φ' : M₁' →ₗ[A] M₂'}
    {a₁ : M₁ →ₗ[A] M₁'} {a₂ : M₂ →ₗ[A] M₂'} (h : a₂ ∘ₗ φ = φ' ∘ₗ a₁)
    (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y] :
    covariantDefect k φ' Y →ₗ[k] covariantDefect k φ Y :=
  Submodule.mapQ _ _ (a₁.lcomp k Y) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨g ∘ₗ a₂, LinearMap.ext fun x ↦ by simpa using congrArg g (LinearMap.congr_fun h x)⟩)

@[simp]
theorem covariantDefectMap_mk {φ : M₁ →ₗ[A] M₂} {φ' : M₁' →ₗ[A] M₂'}
    {a₁ : M₁ →ₗ[A] M₁'} {a₂ : M₂ →ₗ[A] M₂'} (h : a₂ ∘ₗ φ = φ' ∘ₗ a₁)
    {Y : Type*} [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y]
    (u : M₁' →ₗ[A] Y) :
    covariantDefectMap k h Y (Submodule.Quotient.mk u) = Submodule.Quotient.mk (u ∘ₗ a₁) := by
  simp [covariantDefectMap, lcomp_apply']

@[simp]
theorem covariantDefectMap_id {φ : M₁ →ₗ[A] M₂} (h : LinearMap.id ∘ₗ φ = φ ∘ₗ LinearMap.id)
    (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y] :
    covariantDefectMap k h Y = LinearMap.id := by
  ext u
  simp

variable {M₁'' M₂'' : Type*} [AddCommGroup M₁''] [Module A M₁''] [AddCommGroup M₂'']
  [Module A M₂''] in
/-- The maps of covariant defects compose, in the reverse order, along composed squares. -/
theorem covariantDefectMap_comp {φ : M₁ →ₗ[A] M₂} {φ' : M₁' →ₗ[A] M₂'} {φ'' : M₁'' →ₗ[A] M₂''}
    {a₁ : M₁ →ₗ[A] M₁'} {a₂ : M₂ →ₗ[A] M₂'} {b₁ : M₁' →ₗ[A] M₁''} {b₂ : M₂' →ₗ[A] M₂''}
    (h : a₂ ∘ₗ φ = φ' ∘ₗ a₁) (h' : b₂ ∘ₗ φ' = φ'' ∘ₗ b₁)
    (h'' : (b₂ ∘ₗ a₂) ∘ₗ φ = φ'' ∘ₗ (b₁ ∘ₗ a₁))
    (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y] :
    covariantDefectMap k h'' Y = covariantDefectMap k h Y ∘ₗ covariantDefectMap k h' Y := by
  ext u
  simp [LinearMap.comp_assoc]

end DefectMaps

section PresentationMaps

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The map $`\delta^*(X') \to \delta^*(X)` of contravariant defects induced by $`t : X \to X'`:
precomposition with {lean}`t`. -/
noncomputable def contravariantDefectComap {M₂ M₃ X X' : Type*} [AddCommGroup M₂] [Module A M₂]
    [Module k M₂] [IsScalarTower k A M₂] [AddCommGroup M₃] [Module A M₃] [Module k M₃]
    [IsScalarTower k A M₃] [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A X']
    (ψ : M₂ →ₗ[A] M₃) (t : X →ₗ[A] X') :
    contravariantDefect k ψ X' →ₗ[k] contravariantDefect k ψ X :=
  Submodule.mapQ _ _ (t.lcomp k M₃) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨g ∘ₗ t, rfl⟩)

@[simp]
theorem contravariantDefectComap_mk {M₂ M₃ X X' : Type*} [AddCommGroup M₂] [Module A M₂]
    [Module k M₂] [IsScalarTower k A M₂] [AddCommGroup M₃] [Module A M₃] [Module k M₃]
    [IsScalarTower k A M₃] [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A X']
    (ψ : M₂ →ₗ[A] M₃) (t : X →ₗ[A] X') (g : X' →ₗ[A] M₃) :
    contravariantDefectComap k ψ t (Submodule.Quotient.mk g) = Submodule.Quotient.mk (g ∘ₗ t) := by
  simp [contravariantDefectComap, lcomp_apply']

@[simp]
theorem contravariantDefectComap_id {M₂ M₃ X : Type*} [AddCommGroup M₂] [Module A M₂]
    [Module k M₂] [IsScalarTower k A M₂] [AddCommGroup M₃] [Module A M₃] [Module k M₃]
    [IsScalarTower k A M₃] [AddCommGroup X] [Module A X] (ψ : M₂ →ₗ[A] M₃) :
    contravariantDefectComap k ψ (LinearMap.id : X →ₗ[A] X) = LinearMap.id := by
  ext g
  simp

/-- The maps of contravariant defects compose, in the reverse order, along composed maps. -/
theorem contravariantDefectComap_comp {M₂ M₃ X X' X'' : Type*} [AddCommGroup M₂] [Module A M₂]
    [Module k M₂] [IsScalarTower k A M₂] [AddCommGroup M₃] [Module A M₃] [Module k M₃]
    [IsScalarTower k A M₃] [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A X']
    [AddCommGroup X''] [Module A X''] (ψ : M₂ →ₗ[A] M₃) (t : X →ₗ[A] X') (t' : X' →ₗ[A] X'') :
    contravariantDefectComap k ψ (t' ∘ₗ t) =
      contravariantDefectComap k ψ t ∘ₗ contravariantDefectComap k ψ t' := by
  ext g
  simp [LinearMap.comp_assoc]

end PresentationMaps

end LinearMap
