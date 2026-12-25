/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite elements in the sense of Ciarlet

A finite element in the sense of Ciarlet is a triple $`(K, P, \Sigma)`: a cell $`K`, a space
{forward (full := TauCeti.CiarletElement.P)}`P` of shape functions on it, and a family
$`\Sigma = (\sigma_i)_{i \in \iota}` of linear functionals, the degrees of freedom. To define the
local interpolation operator the degrees of freedom are linear functionals on a larger space
$`D \supseteq P` of functions; for the Lagrange elements they are point evaluations, defined on
every function.

Here a finite element is the linear-algebraic part of this triple: {forward}`TauCeti.CiarletElement`
𝕜 F ι (over the scalars $`\Bbbk`, with ambient space $`F` and index type $`\iota`) consists of two
subspaces $`P \le D` of a vector space $`F` of functions and of degrees of freedom
{forward (full := TauCeti.CiarletElement.dof)}`dof`, $`\Bbbk`-linear maps $`\sigma_i : D \to \Bbbk`.
The cell is not a separate field: no statement about the element uses it on its own, and it
enters through the choice of $`F` and of the degrees of freedom, for instance as the nodes at which
point evaluations are taken. Taking $`F` to be an arbitrary vector space also covers
vector-valued shape functions.

## Main definitions

* {forward}`TauCeti.CiarletElement` 𝕜 F ι: a space of shape functions inside a domain of degrees of
  freedom, and the degrees of freedom.
* {forward}`TauCeti.CiarletElement.evalDof`: a shape function $`q \mapsto (\sigma_i(q))_i`, its
  vector of degrees of freedom.
* {forward}`TauCeti.CiarletElement.IsUnisolvent`:
  {forward (full := TauCeti.CiarletElement.evalDof)}`evalDof` is bijective, that is, a shape
  function is determined by its degrees of freedom and every vector of values is attained.
* {forward}`TauCeti.CiarletElement.dofEquiv`: for a unisolvent element, a $`\Bbbk`-linear
  equivalence between $`P` and $`\iota \to \Bbbk`.
* {forward}`TauCeti.CiarletElement.shapeFunction`: for a unisolvent element with finitely many
  degrees of freedom, the nodal basis $`(\theta_i)` of
  {forward (full := TauCeti.CiarletElement.P)}`P`, with $`\sigma_j(\theta_i) = \delta_{ij}`.
* {forward}`TauCeti.CiarletElement.localInterpolant`: the local interpolation operator
  $`I : D \to P`, $`I(v) = \sum_i \sigma_i(v) \theta_i`, the unique shape function with the same
  degrees of freedom as $`v`.

## Main results

* {forward}`TauCeti.CiarletElement.isUnisolvent_iff`: for finitely many degrees of freedom,
  unisolvence is $`\operatorname{card} \iota = \dim P` together with injectivity of
  {forward (full := TauCeti.CiarletElement.evalDof)}`evalDof`; no finite-dimensionality of
  {forward (full := TauCeti.CiarletElement.P)}`P` is assumed.
  {forward}`TauCeti.CiarletElement.isUnisolvent_iff_surjective` is the variant with surjectivity,
  for finite-dimensional {forward (full := TauCeti.CiarletElement.P)}`P`.
* {forward}`TauCeti.CiarletElement.dof_shapeFunction`: the duality
  $`\sigma_j(\theta_i) = \delta_{ij}`, and
  {forward}`TauCeti.CiarletElement.sum_dof_smul_shapeFunction`: $`q = \sum_i \sigma_i(q) \theta_i`
  for $`q \in P`.
* {forward}`TauCeti.CiarletElement.localInterpolant_inclusion`: the local interpolant is the
  identity on {forward (full := TauCeti.CiarletElement.P)}`P`, and
  {forward}`TauCeti.CiarletElement.localInterpolant_eq_sum` is its expansion in the nodal basis.

## References

* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021: Chapter 5, in particular Definition 5.2, Remark 5.3 and Proposition 5.5.
* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer, 2008: Sections 3.1 and 3.3.
* P. G. Ciarlet, _The Finite Element Method for Elliptic Problems_, North-Holland, 1978,
  Chapter 2.
-/

public section

noncomputable section

open Function Module

namespace TauCeti

/-- A finite element in the sense of Ciarlet: a space
{forward (full := TauCeti.CiarletElement.P)}`P` of shape functions inside a space
{forward (full := TauCeti.CiarletElement.D)}`D` of functions, both subspaces of {lean}`F`, and
degrees of freedom $`\operatorname{dof}(i)`, linear functionals on
{forward (full := TauCeti.CiarletElement.D)}`D`.

Unisolvence ({forward}`TauCeti.CiarletElement.IsUnisolvent`) is a separate predicate, so that an
element can be constructed before its unisolvence is proved. -/
@[ext]
structure CiarletElement (𝕜 F ι : Type*) [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F] where
  /-- The space of shape functions. -/
  P : Submodule 𝕜 F
  /-- The space on which the degrees of freedom are defined. -/
  D : Submodule 𝕜 F
  /-- Shape functions lie in the domain of the degrees of freedom. -/
  P_le_D : P ≤ D
  /-- The degrees of freedom. -/
  dof : ι → D →ₗ[𝕜] 𝕜

namespace CiarletElement

section Semiring

variable {𝕜 F ι : Type*} [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
  (Φ : CiarletElement 𝕜 F ι)

/-- The vector $`(\sigma_i(q))_i` of degrees of freedom of a shape function $`q`. -/
def evalDof : Φ.P →ₗ[𝕜] ι → 𝕜 :=
  LinearMap.pi fun i ↦ (Φ.dof i).comp (Submodule.inclusion Φ.P_le_D)

@[simp]
theorem evalDof_apply (q : Φ.P) (i : ι) :
    Φ.evalDof q i = Φ.dof i (Submodule.inclusion Φ.P_le_D q) :=
  (rfl)

/-- A finite element is unisolvent if a shape function is determined by its degrees of freedom
and every vector of values is the vector of degrees of freedom of a shape function. -/
def IsUnisolvent : Prop :=
  Bijective Φ.evalDof

/-- Unisolvence is bijectivity of {name}`evalDof`. -/
theorem isUnisolvent_iff_bijective : Φ.IsUnisolvent ↔ Bijective Φ.evalDof :=
  Iff.rfl

variable {Φ}

/-- A unisolvent element identifies its shape functions with their vectors of degrees of
freedom. -/
def dofEquiv (h : Φ.IsUnisolvent) : Φ.P ≃ₗ[𝕜] (ι → 𝕜) :=
  LinearEquiv.ofBijective Φ.evalDof h

@[simp]
theorem coe_dofEquiv (h : Φ.IsUnisolvent) : ⇑(Φ.dofEquiv h) = Φ.evalDof :=
  (rfl)

@[simp]
theorem evalDof_dofEquiv_symm_apply (h : Φ.IsUnisolvent) (c : ι → 𝕜) :
    Φ.evalDof ((Φ.dofEquiv h).symm c) = c :=
  (Φ.dofEquiv h).apply_symm_apply c

/-- The nodal basis of a unisolvent element: the shape functions $`\theta_i`, characterized by
$`\sigma_j(\theta_i) = \delta_{ij}` ({forward}`TauCeti.CiarletElement.dof_shapeFunction`). -/
def shapeFunction [Finite ι] (h : Φ.IsUnisolvent) : Basis ι 𝕜 Φ.P :=
  Basis.ofEquivFun (Φ.dofEquiv h)

/-- The coordinates of a shape function in the nodal basis are its degrees of freedom. -/
@[simp]
theorem shapeFunction_repr_apply [Finite ι] (h : Φ.IsUnisolvent) (q : Φ.P) (i : ι) :
    (Φ.shapeFunction h).repr q i = Φ.dof i (Submodule.inclusion Φ.P_le_D q) :=
  Basis.ofEquivFun_repr_apply _ q i

@[simp]
theorem evalDof_shapeFunction [Finite ι] [DecidableEq ι] (h : Φ.IsUnisolvent) (i : ι) :
    Φ.evalDof (Φ.shapeFunction h i) = Pi.single i 1 := by
  rw [shapeFunction, Basis.coe_ofEquivFun, ← coe_dofEquiv h, LinearEquiv.apply_symm_apply]

/-- *Duality* of shape functions and degrees of freedom: $`\sigma_j(\theta_i) = \delta_{ij}`. -/
@[simp]
theorem dof_shapeFunction [Finite ι] [DecidableEq ι] (h : Φ.IsUnisolvent) (i j : ι) :
    Φ.dof j (Submodule.inclusion Φ.P_le_D (Φ.shapeFunction h i)) =
      (Pi.single i (1 : 𝕜) : ι → 𝕜) j := by
  rw [← evalDof_apply, evalDof_shapeFunction]

/-- The shape function $`\theta_i` is the only shape function {lean}`q` with
$`\sigma_j(q) = \delta_{ij}` for all $`j`. -/
theorem shapeFunction_eq_iff [Finite ι] [DecidableEq ι] (h : Φ.IsUnisolvent) (i : ι)
    (q : Φ.P) :
    Φ.shapeFunction h i = q ↔
      ∀ j, Φ.dof j (Submodule.inclusion Φ.P_le_D q) = (Pi.single i (1 : 𝕜) : ι → 𝕜) j := by
  rw [← h.1.eq_iff, evalDof_shapeFunction, eq_comm, funext_iff]
  simp

/-- Every shape function is the combination $`q = \sum_i \sigma_i(q) \theta_i` of the nodal basis.
-/
theorem sum_dof_smul_shapeFunction [Fintype ι] (h : Φ.IsUnisolvent) (q : Φ.P) :
    ∑ i, Φ.dof i (Submodule.inclusion Φ.P_le_D q) • Φ.shapeFunction h i = q := by
  simpa using (Φ.shapeFunction h).sum_repr q

/-- The local interpolation operator of a unisolvent element: $`I(v)` is the shape function with
the same degrees of freedom as $`v` ({forward}`TauCeti.CiarletElement.localInterpolant_eq_iff`). -/
def localInterpolant (h : Φ.IsUnisolvent) : Φ.D →ₗ[𝕜] Φ.P :=
  (Φ.dofEquiv h).symm.toLinearMap ∘ₗ LinearMap.pi Φ.dof

@[simp]
theorem evalDof_localInterpolant (h : Φ.IsUnisolvent) (v : Φ.D) :
    Φ.evalDof (Φ.localInterpolant h v) = fun i ↦ Φ.dof i v :=
  evalDof_dofEquiv_symm_apply h _

/-- The local interpolant has the same degrees of freedom as the function it interpolates. -/
@[simp]
theorem dof_localInterpolant (h : Φ.IsUnisolvent) (v : Φ.D) (i : ι) :
    Φ.dof i (Submodule.inclusion Φ.P_le_D (Φ.localInterpolant h v)) = Φ.dof i v := by
  rw [← evalDof_apply, evalDof_localInterpolant]

/-- The local interpolant of {lean}`v` is the only shape function with the degrees of freedom of
{lean}`v`. -/
theorem localInterpolant_eq_iff (h : Φ.IsUnisolvent) (v : Φ.D) (q : Φ.P) :
    Φ.localInterpolant h v = q ↔ ∀ i, Φ.dof i (Submodule.inclusion Φ.P_le_D q) = Φ.dof i v := by
  rw [← h.1.eq_iff, evalDof_localInterpolant, eq_comm, funext_iff]
  simp

/-- *Projection property*: the local interpolant is the identity on shape functions. -/
@[simp]
theorem localInterpolant_inclusion (h : Φ.IsUnisolvent) (q : Φ.P) :
    Φ.localInterpolant h (Submodule.inclusion Φ.P_le_D q) = q :=
  (localInterpolant_eq_iff h _ q).2 fun _ ↦ rfl

/-- Every shape function is a local interpolant, namely of itself. -/
theorem localInterpolant_surjective (h : Φ.IsUnisolvent) : Surjective (Φ.localInterpolant h) :=
  fun q ↦ ⟨_, localInterpolant_inclusion h q⟩

/-- The local interpolant in the nodal basis: $`I(v) = \sum_i \sigma_i(v) \theta_i`. -/
theorem localInterpolant_eq_sum [Fintype ι] (h : Φ.IsUnisolvent) (v : Φ.D) :
    Φ.localInterpolant h v = ∑ i, Φ.dof i v • Φ.shapeFunction h i := by
  conv_lhs => rw [← sum_dof_smul_shapeFunction h (Φ.localInterpolant h v)]
  simp

end Semiring

section Ring

variable {𝕜 F ι : Type*} [Ring 𝕜] [AddCommGroup F] [Module 𝕜 F] (Φ : CiarletElement 𝕜 F ι)

/-- {name}`evalDof` is injective iff the only shape function whose degrees of freedom all vanish is
zero. -/
theorem injective_evalDof_iff :
    Injective Φ.evalDof ↔
      ∀ q : Φ.P, (∀ i, Φ.dof i (Submodule.inclusion Φ.P_le_D q) = 0) → q = 0 := by
  simp [injective_iff_map_eq_zero, funext_iff]

end Ring

section DivisionRing

variable {𝕜 F ι : Type*} [DivisionRing 𝕜] [AddCommGroup F] [Module 𝕜 F] [Fintype ι]
  (Φ : CiarletElement 𝕜 F ι)

/-- *Unisolvence by counting*: with finitely many degrees of freedom, an element is unisolvent
iff there are as many degrees of freedom as the dimension of {name}`P` and a shape function is
determined by its degrees of freedom. The space {name}`P` is not assumed finite-dimensional: an
injective {name}`evalDof` forces it. -/
theorem isUnisolvent_iff :
    Φ.IsUnisolvent ↔ Fintype.card ι = finrank 𝕜 Φ.P ∧ Injective Φ.evalDof := by
  refine ⟨fun h ↦ ⟨?_, h.1⟩, fun ⟨hcard, hinj⟩ ↦ ⟨hinj, ?_⟩⟩
  · rw [(Φ.dofEquiv h).finrank_eq, finrank_fintype_fun_eq_card]
  · have : FiniteDimensional 𝕜 Φ.P := Module.Finite.of_injective Φ.evalDof hinj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_fintype_fun_eq_card, hcard])).1 hinj

/-- *Unisolvence by counting*, surjective form: for a finite-dimensional space of shape
functions, an element is unisolvent iff there are as many degrees of freedom as the dimension of
{name}`P` and every vector of values is attained. -/
theorem isUnisolvent_iff_surjective [FiniteDimensional 𝕜 Φ.P] :
    Φ.IsUnisolvent ↔ Fintype.card ι = finrank 𝕜 Φ.P ∧ Surjective Φ.evalDof := by
  rw [isUnisolvent_iff, and_congr_right_iff]
  intro hcard
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fintype_fun_eq_card, hcard])

end DivisionRing

end CiarletElement

end TauCeti
