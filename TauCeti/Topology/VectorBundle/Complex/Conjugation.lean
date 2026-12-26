/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.RealStructure
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import scripts.DocRoles

set_option doc.verso true

/-!
# Clutching numbers of complex vector bundles with a conjugation

A complex vector bundle $`E` over $`X` with finite-dimensional model fibre $`F` and a *conjugation*,
a family of conjugate-linear automorphisms $`c x : E x \simeq E x` continuous on the total space,
has vanishing clutching numbers on $`\pi_2(X, x)`
({name}`TauCeti.clutchingNumberHom_eq_zero_of_conjugateLinear`, in
{module}`TauCeti.Topology.VectorBundle.Complex.RealStructure`): its first Chern number vanishes on
every sphere. This file applies that vanishing to complex structures on real vector bundles.

The motivating instance is a real vector bundle $`V` with a continuous complex structure $`J` and a
continuous automorphism $`c` anticommuting with $`J`, $`c \circ J = -J \circ c`: then $`c` is a
conjugation of the complex vector bundle {name}`TauCeti.Bundle.ContinuousComplexStructure.Fiber` of
$`J`, whose clutching numbers therefore vanish
({forward}`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumberHom_eq_zero_of_anticommute`).
For the tangent bundle of a symplectic manifold with a tame almost complex structure $`J` and a
Lagrangian distribution $`L`, such as the vertical distribution of a cotangent bundle, the
reflection of $`TM = L \oplus J L` in $`L` is such an automorphism. This is how the first Chern
number of a cotangent bundle vanishes on spheres: along the zero section its tangent bundle is the
complexification of the tangent bundle of the base.

The same reading compares a complex structure $`J` with the opposite structure $`-J`: multiplication
by $`i` for $`-J` is multiplication by $`-i` for $`J`, so the identity of the fibres is a
conjugate-linear isomorphism from {name}`TauCeti.Bundle.ContinuousComplexStructure.Fiber` of $`-J`
to {name}`TauCeti.Bundle.ContinuousComplexStructure.Fiber` of $`J`
({forward}`TauCeti.Bundle.ContinuousComplexStructure.negFiberEquiv`), continuous on total spaces.
The complex vector bundle of $`-J` is the conjugate of that of $`J`, and its clutching numbers, on
spheres and on tori, are the negatives of those of $`J`
({forward}`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumberHom_fiber_neg`,
{forward}`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_neg`): $`c_1` of the
conjugate bundle is $`-c_1`.

## Main results

* {forward}`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumberHom_eq_zero_of_anticommute`: a
  complex structure on a real vector bundle with an anticommuting continuous automorphism has
  vanishing clutching numbers.
* {forward}`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumber_fiber_neg`,
  {forward}`TauCeti.Bundle.ContinuousComplexStructure.clutchingNumberHom_fiber_neg`,
  {forward}`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_neg`: the opposite
  complex structure has the opposite clutching numbers.

## References

* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the Chern classes of the conjugate bundle) and §15 (the complexification
  of a real vector bundle is isomorphic to its conjugate).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of the Floer
  homology of a cotangent bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Topology.Homotopy

namespace TauCeti

/-! ### Complex structures with an anticommuting automorphism -/

section ComplexStructure

variable {X : Type*} [TopologicalSpace X]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F₀ V)] [FiberBundle F₀ V] [VectorBundle ℝ F₀ V]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [Fact (finrank ℝ F₀ = 2 * finrank ℂ F)]

namespace Bundle.ContinuousComplexStructure

variable (J : Bundle.ContinuousComplexStructure F₀ V)

/-- An automorphism {lean}`c` of {lean}`V b` anticommuting with {lean}`J b` is conjugate-linear on
{lean}`J.Fiber b`. -/
private def conjOfAnticommute (c : ∀ x, V x ≃L[ℝ] V x)
    (hc : ∀ x v, c x (J x v) = -J x (c x v)) (b : X) : J.Fiber b ≃SL[starRingEnd ℂ] J.Fiber b where
  toFun v := (J.fiberEquiv b).symm (c b (J.fiberEquiv b v))
  invFun v := (J.fiberEquiv b).symm ((c b).symm (J.fiberEquiv b v))
  map_add' v w := by simp only [map_add]
  map_smul' z v := by
    -- `z • v = re z • v + im z • J v`, and `c` commutes with `re z` and anticommutes with `J`.
    apply (J.fiberEquiv b).injective
    simp [fiberEquiv_smul, hc]
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := (J.fiberEquiv b).symm.continuous.comp
    ((c b).continuous.comp (J.fiberEquiv b).continuous)
  continuous_invFun := (J.fiberEquiv b).symm.continuous.comp
    ((c b).symm.continuous.comp (J.fiberEquiv b).continuous)

/-- *A complex structure with an anticommuting automorphism has vanishing clutching numbers.* If a
continuous family of automorphisms {lean}`c x` of the real vector bundle {lean}`V`, continuous on
the total space, anticommutes with the complex structure {lean}`J`, $`c \circ J = -J \circ c`, then
the complex vector bundle {lean}`J.Fiber` has vanishing clutching numbers: {lean}`c` is a
conjugation of it. -/
theorem clutchingNumberHom_eq_zero_of_anticommute (c : ∀ x, V x ≃L[ℝ] V x)
    (hc : ∀ x v, c x (J x v) = -J x (c x v))
    (hcont : Continuous fun v : TotalSpace F₀ V ↦ TotalSpace.mk' F₀ v.proj (c v.proj v.snd))
    (x : X) : clutchingNumberHom F J.Fiber x = 0 := by
  refine clutchingNumberHom_eq_zero_of_conjugateLinear (F := F) (E := J.Fiber)
    (J.conjOfAnticommute c hc)
    ((((J.totalSpaceHomeomorph F).symm.continuous.comp hcont).comp
      (J.totalSpaceHomeomorph F).continuous).congr fun v ↦ ?_) x
  simp [conjOfAnticommute]

/-! ### The opposite complex structure -/

/-- The identity of {lean}`V b`, as a conjugate-linear isomorphism from the fibre of the opposite
complex structure $`-J` to the fibre of {lean}`J`: multiplication by $`i` for $`-J` is
multiplication by $`-i` for {lean}`J`. -/
def negFiberEquiv (b : X) : (-J).Fiber b ≃SL[starRingEnd ℂ] J.Fiber b where
  toFun v := (J.fiberEquiv b).symm ((-J).fiberEquiv b v)
  invFun v := ((-J).fiberEquiv b).symm (J.fiberEquiv b v)
  map_add' v w := by simp only [map_add]
  map_smul' z v := by
    apply (J.fiberEquiv b).injective
    simp [fiberEquiv_smul]
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := (J.fiberEquiv b).symm.continuous.comp ((-J).fiberEquiv b).continuous
  continuous_invFun := ((-J).fiberEquiv b).symm.continuous.comp (J.fiberEquiv b).continuous

omit [FiniteDimensional ℝ F₀] in
/-- {name}`TauCeti.Bundle.ContinuousComplexStructure.negFiberEquiv` is the identity of {lean}`V b`.
-/
@[simp]
theorem fiberEquiv_negFiberEquiv (b : X) (v : (-J).Fiber b) :
    J.fiberEquiv b (J.negFiberEquiv b v) = (-J).fiberEquiv b v := by
  simp [negFiberEquiv]

omit [FiniteDimensional ℝ F₀] in
/-- The inverse of {name}`TauCeti.Bundle.ContinuousComplexStructure.negFiberEquiv` is the identity
of {lean}`V b`. -/
@[simp]
theorem fiberEquiv_negFiberEquiv_symm (b : X) (v : J.Fiber b) :
    (-J).fiberEquiv b ((J.negFiberEquiv b).symm v) = J.fiberEquiv b v :=
  ((-J).fiberEquiv b).apply_symm_apply _

variable (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [Fact (finrank ℝ F₀ = 2 * finrank ℂ F')]

/-- The conjugate-linear isomorphisms {lean}`J.negFiberEquiv` are continuous on total spaces, for
any complex model fibres {lean}`F'` of {lean}`(-J).Fiber` and {lean}`F` of {lean}`J.Fiber`. -/
theorem continuous_negFiberEquiv :
    Continuous fun v : TotalSpace F' (-J).Fiber ↦
      TotalSpace.mk' F v.proj (J.negFiberEquiv v.proj v.snd) :=
  ((J.totalSpaceHomeomorph F).symm.continuous.comp
    ((-J).totalSpaceHomeomorph F').continuous).congr fun v ↦ by simp [negFiberEquiv]

/-- *The opposite complex structure has the opposite clutching numbers.* On every sphere, the
clutching number of the complex vector bundle of $`-J` is the negative of that of {lean}`J`, for any
complex model fibres {lean}`F'` and {lean}`F`. -/
theorem clutchingNumber_fiber_neg {x : X} (p : Ω^ (Fin 2) X x) :
    clutchingNumber F' (-J).Fiber p = -clutchingNumber F J.Fiber p := by
  have h := clutchingNumber_map_of_conjugateLinear (F := F') (F' := F) (ContinuousMap.id X)
    J.negFiberEquiv (J.continuous_negFiberEquiv F F') rfl p
  rw [GenLoop.map_id] at h
  -- The base point of `h` is `ContinuousMap.id X x`, which is `x` by definition.
  have h' : clutchingNumber F J.Fiber p = -clutchingNumber F' (-J).Fiber p := h
  omega

/-- *The opposite complex structure has the opposite clutching number homomorphism.* The clutching
number homomorphism $`\pi_2(X, x) \to \mathbb{Z}` of the complex vector bundle of $`-J` is the
negative of that of {lean}`J`, for any complex model fibres {lean}`F'` and {lean}`F`. -/
theorem clutchingNumberHom_fiber_neg (x : X) :
    clutchingNumberHom F' (-J).Fiber x = -clutchingNumberHom F J.Fiber x :=
  AddMonoidHom.ext fun a ↦ by
    have h := clutchingNumberHom_map_of_conjugateLinear (F := F') (F' := F) (ContinuousMap.id X)
      J.negFiberEquiv (J.continuous_negFiberEquiv F F') rfl a.toMul
    rw [HomotopyGroup.map_id_apply] at h
    -- The base point of `h` is `ContinuousMap.id X x`, which is `x` by definition.
    exact neg_eq_iff_eq_neg.1 h.symm

/-- *The opposite complex structure has the opposite torus clutching numbers.* On every map
{lean}`u` of the torus, read as a map of the square agreeing on opposite edges, the torus clutching
number of the complex vector bundle of $`-J` is the negative of that of {lean}`J`, for any complex
model fibres {lean}`F'` and {lean}`F`. -/
theorem torusClutchingNumber_fiber_neg (u : C(Fin 2 → unitInterval, X))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber F' (-J).Fiber u = -torusClutchingNumber F J.Fiber u := by
  have h := torusClutchingNumber_map_of_conjugateLinear (F := F') (F' := F) (ContinuousMap.id X)
    J.negFiberEquiv (J.continuous_negFiberEquiv F F') u hR hT
  rw [ContinuousMap.id_comp] at h
  omega

end Bundle.ContinuousComplexStructure

end ComplexStructure

end TauCeti
